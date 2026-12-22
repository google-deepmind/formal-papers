module

public import PaperLib.NumericalAnalysis.NeuralNetwork.RectifiedPowerSpline
public import PaperLib.Analysis.Sobolev.BoxL2Interpolation

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic

/-!
# Sobolev-Ball Approximation on Boxes by Sparse Rectified-Power Neural Networks

Proves multivariate $W^{m,\infty}$ approximation on Euclidean boxes $\prod_{i=1}^d [a_i, b_i]$ by
`NeuralNetwork.maskedReluPowEuclidClass` ($p \ge m + 1$) with uniform $W^{m,\infty}$ Sobolev
regularity under standard Lean axioms, via affine shrink + mollification, local degree-$(m-1)$
Taylor--$B$-spline quasi-interpolation, and sparse $\sigma_p$-MLP realization.

## Main declarations

* `NeuralNetwork.exists_contDiff_approx_memSobolevBall`, `NeuralNetwork.taylorMultiPoly`,
  `NeuralNetwork.taylorMultiPoly_def`, `NeuralNetwork.taylorMultiPoly_apply`,
  `NeuralNetwork.taylorMultiPoly_eq_sum_iteratedFDeriv`,
  `NeuralNetwork.euclidMultiIndexDeriv_taylorMultiPoly`,
  `NeuralNetwork.abs_euclidMultiIndexDeriv_sub_taylorMultiPoly_le`
* `NeuralNetwork.bsplineTaylorSieveBound`, `NeuralNetwork.bsplineTaylorSieveBound_def`,
  `NeuralNetwork.bsplineTaylorSieveBound_apply`, `NeuralNetwork.bsplineTaylorSieveBound_nonneg`,
  `NeuralNetwork.bsplineTaylorApproxErrorBound`,
  `NeuralNetwork.bsplineTaylorApproxErrorBound_def`,
  `NeuralNetwork.bsplineTaylorApproxErrorBound_apply`,
  `NeuralNetwork.bsplineTaylorApproxErrorBound_pos`
* `NeuralNetwork.exists_maskedReluPowEuclid_memSobolevBall_approx`,
  `NeuralNetwork.exists_maskedReluPowEuclid_memSobolevBall_approx_of_continuousOn`,
  `NeuralNetwork.exists_maskedReluPowEuclid_memSobolevBall_approx_unit`

## References

* Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu, Ming Zheng, et al., *Neural Frailty Machine:
  Beyond proportional hazard assumption in neural survival regressions*, arXiv:2303.10358 (2023)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace NeuralNetwork

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Convolution NeuralNetwork NNReal Topology
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Multi-Index Partial Calculus and Leibniz Helpers -/

section MultiIndexHelpers
private lemma eq_zero_of_sum_eq_zero {d : ℕ} {β : Fin d → ℕ} (hβ : ∑ i, β i = 0) : β = 0 :=
  funext fun j ↦ Nat.le_zero.mp
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hβ.le)

private lemma sum_update_eq {d : ℕ} (β : Fin d → ℕ) (j : Fin d) (c : ℕ) :
    ∑ l, Function.update β j c l + β j = ∑ l, β l + c := by
  have h1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update β j c) (Finset.mem_univ j)
  rw [Function.update_self, Finset.sum_congr rfl fun _ hl ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _] at h2; omega

private lemma exists_eq_succ_of_sum_eq_succ {d k : ℕ} {β : Fin d → ℕ} (hβ : ∑ i, β i = k + 1) :
    ∃ (j : Fin d) (b : ℕ), β j = b + 1 ∧ ∑ l, Function.update β j b l = k := by
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by_contra fun h ↦ by
    push Not at h; simp [Finset.sum_eq_zero fun j _ ↦ h j] at hβ
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact ⟨j, b, hb, by have := sum_update_eq β j b; omega⟩

private lemma euclidMultiIndexDeriv_piSingle {d : ℕ} (i : Fin d) {φ : E d → ℝ}
    (hφ : ContDiff ℝ 1 φ) : euclidMultiIndexDeriv (Pi.single i 1) φ = euclidCoordDeriv i φ := by
  rw [euclidMultiIndexDeriv_peel_outer i (Pi.single_eq_same i 1) (by simpa using hφ),
    show Function.update (Pi.single i 1 : Fin d → ℕ) i 0 = 0 from funext fun j ↦ by
      by_cases hj : j = i <;> simp [hj, Pi.single_eq_of_ne], euclidMultiIndexDeriv_zero]

private lemma euclidCoordDeriv_multiIndexDeriv {d : ℕ} (j : Fin d) (β : Fin d → ℕ)
    {w : E d → ℝ} (hw : ContDiff ℝ (∑ i, β i + 1 : ℕ) w) :
    euclidCoordDeriv j (euclidMultiIndexDeriv β w) =
      euclidMultiIndexDeriv (Function.update β j (β j + 1)) w := by
  have := sum_update_eq β j (β j + 1)
  simpa [Function.update_idem, Function.update_eq_self] using (euclidMultiIndexDeriv_peel_outer j
    (Function.update_self j (β j + 1) β)
    (by rwa [show ∑ i, Function.update β j (β j + 1) i = ∑ i, β i + 1 by omega])).symm

private lemma euclidMultiIndexDeriv_add_index {d : ℕ} : ∀ (k : ℕ) (α γ : Fin d → ℕ),
    ∑ i, α i = k → ∀ {φ : E d → ℝ}, ContDiff ℝ (∑ i, (α i + γ i) : ℕ) φ →
      euclidMultiIndexDeriv (fun i ↦ α i + γ i) φ =
        euclidMultiIndexDeriv α (euclidMultiIndexDeriv γ φ)
  | 0, α, _, hα, _, _ => by rcases eq_zero_of_sum_eq_zero hα with rfl; simp
  | k + 1, α, γ, hα, φ, hφ => by
    obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hα
    have hsum_add : ∑ i, (Function.update α j b i + γ i) ≤ ∑ i, (α i + γ i) := by
      simp_rw [Finset.sum_add_distrib]; have := sum_update_eq α j b; omega
    rw [euclidMultiIndexDeriv_peel_outer j (by simp [hb]; omega :
        (fun i ↦ α i + γ i) j = (Function.update α j b j + γ j) + 1) hφ,
      show Function.update (fun i ↦ α i + γ i) j (Function.update α j b j + γ j) = fun i ↦
        Function.update α j b i + γ i from funext fun i ↦ by by_cases hi : i = j <;> simp [hi],
      euclidMultiIndexDeriv_peel_outer j hb (contDiff_euclidMultiIndexDeriv γ
        (hφ.of_le (by norm_cast; rw [Finset.sum_add_distrib]))),
      euclidMultiIndexDeriv_add_index k _ γ hupd (hφ.of_le (by exact_mod_cast hsum_add))]

private lemma euclidMultiIndexDeriv_congr_of_eqOn {d : ℕ} (α : Fin d → ℕ)
    {V : Set (E d)} (hV : IsOpen V) {f g : E d → ℝ} (hfg : EqOn f g V) :
    EqOn (euclidMultiIndexDeriv α f) (euclidMultiIndexDeriv α g) V := by
  let rec hstep (i : Fin d) {x : E d} : ∀ (r : ℕ) {a₁ a₂ : E d → ℝ}, a₁ =ᶠ[𝓝 x] a₂ →
      (euclidCoordDeriv i)^[r] a₁ =ᶠ[𝓝 x] (euclidCoordDeriv i)^[r] a₂
    | 0, _, _, ha => ha
    | r + 1, _, _, ha => by
      simp only [Function.iterate_succ_apply']
      exact (hstep i r ha).eventually_nhds.mono fun _ hy ↦ congrArg
        (fun L : E d →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (EventuallyEq.fderiv_eq hy)
  let rec hf (x : E d) : ∀ (m : ℕ) (g : Fin m → ℕ) (e' : Fin m → Fin d) {χ₁ χ₂ : E d → ℝ},
      χ₁ =ᶠ[𝓝 x] χ₂ → Fin.foldr m (fun l acc ↦ (euclidCoordDeriv (e' l))^[g l] ∘ acc) id χ₁
        =ᶠ[𝓝 x] Fin.foldr m (fun l acc ↦ (euclidCoordDeriv (e' l))^[g l] ∘ acc) id χ₂
    | 0, _, _, _, _, hχ => hχ
    | m + 1, g, e', _, _, hχ => by
      simp only [Fin.foldr_succ, Function.comp_apply]; exact hstep (e' 0) (g 0) (hf x m _ _ hχ)
  exact fun x hx ↦ (hf x d α id (Filter.eventuallyEq_of_mem (hV.mem_nhds hx) hfg)).self_of_nhds

private def diagAffineCLM {d : ℕ} (s : Fin d → ℝ) : E d →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ s i * v.ofLp i,
      map_add' := fun _ _ ↦ by ext i; simp [mul_add],
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] }

private lemma prod_pow_update_succ {d : ℕ} (s : Fin d → ℝ) (β : Fin d → ℕ) (j : Fin d) :
    ∏ i, s i ^ Function.update β j (β j + 1) i = s j * ∏ i, s i ^ β i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ s i ^ β i) (Finset.mem_univ j),
    Function.update_self, pow_succ', mul_assoc]
  exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun _ hl ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]))

private lemma euclidMultiIndexDeriv_comp_diagAffine {d : ℕ} (s : Fin d → ℝ) (x₀ : E d) :
    ∀ (k : ℕ) (α : Fin d → ℕ), ∑ i, α i = k → ∀ {g : E d → ℝ}, ContDiff ℝ k g → ∀ u,
      euclidMultiIndexDeriv α (fun v ↦ g (x₀ + WithLp.toLp 2 fun i ↦ s i * v.ofLp i)) u =
        (∏ i : Fin d, s i ^ α i) *
          euclidMultiIndexDeriv α g (x₀ + WithLp.toLp 2 fun i ↦ s i * u.ofLp i)
  | 0, α, hα, _, _, u => by rcases eq_zero_of_sum_eq_zero hα with rfl; simp
  | k + 1, α, hα, g, hg, u => by
    obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hα
    let L := diagAffineCLM s; let A := fun v ↦ x₀ + L v
    have hA_cd : ContDiff ℝ (⊤ : ℕ∞) A := contDiff_const.add L.contDiff
    have hg' : ContDiff ℝ (∑ l, α l : ℕ) g := by rwa [hα]
    have hg1 : ContDiff ℝ ((k : ℕ) + 1 : ℕ∞) g := by exact_mod_cast hg
    have hcd1 : euclidCoordDeriv j (g ∘ A) = s j • (euclidCoordDeriv j g ∘ A) := by
      ext v; have hLe : L (EuclideanSpace.single j 1) = s j • EuclideanSpace.single j 1 := by
        ext i; by_cases hij : i = j <;>
          simp [L, diagAffineCLM, EuclideanSpace.single, PiLp.single_apply, hij]
      simp only [euclidCoordDeriv_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        ((hg.differentiable (by norm_cast) (A v)).hasFDerivAt.comp v ((hasFDerivAt_const x₀
          v).add (L.hasFDerivAt (x := v)))).fderiv, ContinuousLinearMap.comp_apply, zero_add,
        hLe, map_smul]
    have hprod := prod_pow_update_succ s (Function.update α j b) j
    rw [Function.update_self, ← hb, Function.update_idem, Function.update_eq_self] at hprod
    change euclidMultiIndexDeriv α (g ∘ A) u = _
    rw [euclidMultiIndexDeriv_peel j hb (hg'.comp (contDiff_infty.mp hA_cd _)), hcd1,
      euclidMultiIndexDeriv_const_smul (Function.update α j b) (s j)
        (hupd ▸ (contDiff_euclidCoordDeriv j hg1).comp (contDiff_infty.mp hA_cd _)),
      Pi.smul_apply, smul_eq_mul, show euclidCoordDeriv j g ∘ A = fun v ↦ euclidCoordDeriv j g
        (x₀ + WithLp.toLp 2 fun i ↦ s i * v.ofLp i) from rfl,
      euclidMultiIndexDeriv_comp_diagAffine s x₀ k _ hupd (contDiff_euclidCoordDeriv j hg1) u,
      euclidMultiIndexDeriv_peel j hb hg', hprod]; ring

private lemma euclidMultiIndexDeriv_comp_sub_left {d : ℕ} (x : E d) (k : ℕ) (α : Fin d → ℕ)
    (hα : ∑ i, α i = k) {φ : E d → ℝ} (hφ : ContDiff ℝ k φ) (y : E d) :
    euclidMultiIndexDeriv α (fun z ↦ φ (x - z)) y =
      (-1 : ℝ) ^ k * euclidMultiIndexDeriv α φ (x - y) := by
  rw [show (fun z ↦ φ (x - z)) = fun v ↦ φ (x + WithLp.toLp 2 fun i ↦ -1 * v.ofLp i) from
      funext fun v ↦ congrArg φ (by ext i; simp [sub_eq_add_neg]),
    euclidMultiIndexDeriv_comp_diagAffine (fun _ : Fin d ↦ (-1 : ℝ)) x k α hα hφ y,
    Finset.prod_pow_eq_pow_sum, hα, show x + WithLp.toLp 2 (fun i ↦ -1 * y.ofLp i) = x - y from
      by ext i; simp [sub_eq_add_neg]]

private lemma contDiff_euclidProd_set {d : ℕ} {n : ℕ∞} {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ n (φ i)) (s : Finset (Fin d)) :
    ContDiff ℝ n (fun t : E d ↦ ∏ i ∈ s, φ i (t.ofLp i)) :=
  Finset.induction_on s (by simp [contDiff_const]) fun a s ha ih ↦ by
    simpa [Finset.prod_insert ha] using ((hφ a).comp (EuclideanSpace.proj a).contDiff).mul ih

private lemma euclidCoordDeriv_prod_univ {d : ℕ} (j : Fin d) {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (t : E d) :
    euclidCoordDeriv j (fun y : E d ↦ ∏ i : Fin d, φ i (y.ofLp i)) t =
      deriv (φ j) (t.ofLp j) * ∏ i ∈ Finset.univ.erase j, φ i (t.ofLp i) := by
  let e := EuclideanSpace.single j (1 : ℝ)
  have hd0 : HasDerivAt (fun s : ℝ ↦ t + s • e) e 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add t
  have h1 := ((contDiff_euclidProd_set hφ Finset.univ).differentiable one_ne_zero
    (t + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd0
  simp only [zero_smul, add_zero] at h1
  have h2 := (((by simpa using ((hφ j).differentiable one_ne_zero (t.ofLp j)).hasDerivAt :
      HasDerivAt (φ j) (deriv (φ j) (t.ofLp j)) (t.ofLp j + 0)).comp (0 : ℝ)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (t.ofLp j))).mul_const
    (∏ i ∈ Finset.univ.erase j, φ i (t.ofLp i)))
  rw [mul_one] at h2; rw [euclidCoordDeriv_apply]
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun c ↦ ?_))
  dsimp only [Function.comp_apply]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.single,
    PiLp.single_apply, ite_true, mul_one]
  exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi])

private lemma euclidMultiIndexDeriv_prod_coord {d : ℕ} :
    ∀ (k : ℕ) (α : Fin d → ℕ), ∑ i, α i = k → ∀ (φ : Fin d → ℝ → ℝ), (∀ i, ContDiff ℝ k (φ i)) →
      ∀ t : E d, euclidMultiIndexDeriv α (fun y : E d ↦ ∏ i : Fin d, φ i (y.ofLp i)) t =
        ∏ i : Fin d, iteratedDeriv (α i) (φ i) (t.ofLp i)
  | 0, α, hα, _, _, _ => by rcases eq_zero_of_sum_eq_zero hα with rfl; simp
  | k + 1, α, hα, φ, hφ, t => by
    obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hα
    have hcoord : euclidCoordDeriv j (fun y : E d ↦ ∏ i : Fin d, φ i (y.ofLp i)) = fun y ↦
        ∏ i : Fin d, Function.update φ j (deriv (φ j)) i (y.ofLp i) := by
      ext y; rw [euclidCoordDeriv_prod_univ j (fun i ↦ (hφ i).of_le (by norm_cast; omega)) y,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun i hi ↦
        by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have hφ' : ∀ i, ContDiff ℝ k (Function.update φ j (deriv (φ j)) i) := fun i ↦ by
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact (contDiff_succ_iff_deriv.mp
          (by simpa using hφ i : ContDiff ℝ (k + 1 : ℕ) (φ i))).2.2
      · rw [Function.update_of_ne hi]; exact (hφ i).of_le (by exact_mod_cast Nat.le_succ k)
    rw [euclidMultiIndexDeriv_peel j hb (hα ▸ contDiff_euclidProd_set hφ Finset.univ), hcoord,
      euclidMultiIndexDeriv_prod_coord k _ hupd _ hφ' t, ← Finset.mul_prod_erase Finset.univ _
        (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ (fun i ↦
          iteratedDeriv (α i) (φ i) (t.ofLp i)) (Finset.mem_univ j), Function.update_self,
      Function.update_self, hb, iteratedDeriv_succ']
    exact congrArg _ (Finset.prod_congr rfl fun i hi ↦
      by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

private lemma iteratedDeriv_comp_const_mul_add {r : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (c s t : ℝ) :
    iteratedDeriv r (fun y ↦ f (c * y + s)) t = c ^ r * iteratedDeriv r f (c * t + s) := by
  have hg : ContDiff ℝ r (fun z ↦ f (z + s)) := hf.comp (contDiff_id.add contDiff_const)
  rw [show (fun y : ℝ ↦ f (c * y + s)) = fun y ↦ (fun z ↦ f (z + s)) (c * y) from rfl,
    iteratedDeriv_comp_const_mul hg c]
  exact congrArg (c ^ r * ·)
    (congrFun (iteratedDeriv_comp_add_const (n := r) (f := f) (s := s)) (c * t))

private lemma euclidCoordDeriv_mul {d : ℕ} (i : Fin d) {u v : E d → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    euclidCoordDeriv i (u * v) = euclidCoordDeriv i u * v + u * euclidCoordDeriv i v := by
  ext x; rw [euclidCoordDeriv_apply, ((hu x).hasFDerivAt.mul (hv x).hasFDerivAt).fderiv]
  simp [euclidCoordDeriv_apply]; ring

private lemma euclidCoordDeriv_sum {d : ℕ} (i : Fin d) {ι : Type*} (s : Finset ι)
    (f : ι → E d → ℝ) (hf : ∀ a ∈ s, Differentiable ℝ (f a)) :
    euclidCoordDeriv i (∑ a ∈ s, f a) = ∑ a ∈ s, euclidCoordDeriv i (f a) := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by ext x; simp [euclidCoordDeriv_apply])
    fun a s has ih hf ↦ ?_
  rw [Finset.sum_insert has, Finset.sum_insert has, euclidCoordDeriv_add i
    (hf a (Finset.mem_insert_self a s)) (fun x ↦ DifferentiableAt.sum fun b hb ↦
      hf b (Finset.mem_insert_of_mem hb) x), ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma fderiv_eq_sum_coordDeriv {d : ℕ} {F : E d → ℝ} (z v : E d) :
    fderiv ℝ F z v = ∑ j : Fin d, v.ofLp j * euclidCoordDeriv j F z := by
  conv_lhs => arg 2; rw [show v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) from by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]]
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, euclidCoordDeriv_apply]

private def boxBelow {d : ℕ} (α : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.range (α i + 1)

private lemma mem_boxBelow {d : ℕ} {α γ : Fin d → ℕ} : γ ∈ boxBelow α ↔ ∀ i, γ i ≤ α i := by
  simp [boxBelow, Fintype.mem_piFinset, Finset.mem_range]

private lemma choose_succ_split (b r : ℕ) : ((b + 1).choose r : ℝ) =
    (if 0 < r then (b.choose (r - 1) : ℝ) else 0) + (b.choose r : ℝ) := by
  cases r with | zero => simp | succ r => simp [Nat.choose_succ_succ]

private lemma euclidMultiIndexDeriv_mul_aux {d : ℕ} :
    ∀ (k : ℕ) (α : Fin d → ℕ), ∑ i, α i = k → ∀ {u v : E d → ℝ}, ContDiff ℝ k u → ContDiff ℝ k v →
      euclidMultiIndexDeriv α (u * v) = ∑ γ ∈ boxBelow α,
        (∏ i : Fin d, (Nat.choose (α i) (γ i) : ℝ)) •
          (euclidMultiIndexDeriv γ u * euclidMultiIndexDeriv (fun i ↦ α i - γ i) v)
  | 0, α, hα, _, _, _, _ => by
    rcases eq_zero_of_sum_eq_zero hα with rfl
    simp [show boxBelow (0 : Fin d → ℕ) = {0} from Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_boxBelow.mpr fun _ ↦ le_rfl, fun _ h ↦ funext fun i ↦ Nat.le_zero.mp
        (mem_boxBelow.mp h i)⟩, show (fun _ : Fin d ↦ (0 : ℕ)) = 0 from rfl]
  | k + 1, α, hα, u, v, hu, hv => by
    obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hα; let α' := Function.update α j b
    have hcd {w : E d → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w) {β} (hβ : ∑ i, β i ≤ k) :=
      (contDiff_euclidMultiIndexDeriv β (hw.of_le (by norm_cast; omega))).differentiable
        one_ne_zero
    have hγ_le {γ} (hγ : γ ∈ boxBelow α') : ∑ i, γ i ≤ k :=
      (Finset.sum_le_sum fun i _ ↦ mem_boxBelow.mp hγ i).trans_eq hupd
    have hαγ_le {γ} (_ : γ ∈ boxBelow α') : ∑ i, (α' i - γ i) ≤ k :=
      (Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _).trans_eq hupd
    let c (γ : Fin d → ℕ) : ℝ := ∏ i, ((α' i).choose (γ i) : ℝ)
    let T γ := euclidMultiIndexDeriv γ u * euclidMultiIndexDeriv (fun i ↦ α i - γ i) v
    rw [euclidMultiIndexDeriv_peel_outer j hb (by rw [hα]; exact hu.mul hv),
      euclidMultiIndexDeriv_mul_aux k α' hupd (hu.of_le (by exact_mod_cast Nat.le_succ k))
        (hv.of_le (by exact_mod_cast Nat.le_succ k)), euclidCoordDeriv_sum j (boxBelow α') _
        fun γ hγ ↦ ((hcd hu (hγ_le hγ)).mul (hcd hv (hαγ_le hγ))).const_smul _]
    have hstep : ∀ γ ∈ boxBelow α', euclidCoordDeriv j (c γ •
        (euclidMultiIndexDeriv γ u * euclidMultiIndexDeriv (fun i ↦ α' i - γ i) v)) =
        c γ • T (Function.update γ j (γ j + 1)) + c γ • T γ := fun γ hγ ↦ by
      have hγj : γ j ≤ b := by simpa [α', Function.update_self] using mem_boxBelow.mp hγ j
      have heq_v := euclidCoordDeriv_multiIndexDeriv j (fun i ↦ α' i - γ i)
        (hv.of_le (by have := hαγ_le hγ; norm_cast; omega))
      rw [show Function.update (fun i ↦ α' i - γ i) j ((α' j - γ j) + 1) = fun i ↦ α i - γ i
        from funext fun i ↦ by by_cases hi : i = j <;> simp [hi, α', hb]; omega] at heq_v
      let w1 := hcd hu (hγ_le hγ); let w2 := hcd hv (hαγ_le hγ)
      rw [euclidCoordDeriv_const_smul j _ (w1.mul w2), euclidCoordDeriv_mul j w1 w2, smul_add,
        euclidCoordDeriv_multiIndexDeriv j γ (hu.of_le (by have := hγ_le hγ; norm_cast; omega)),
        heq_v]
      simp only [T, show (fun i ↦ α i - Function.update γ j (γ j + 1) i) = fun i ↦ α' i - γ i
        from funext fun i ↦ by by_cases hi : i = j <;> simp [hi, α', hb]]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hrem (γ : Fin d → ℕ) (r : ℕ) : (b.choose r : ℝ) * ∏ i ∈ Finset.univ.erase j,
        ((α i).choose (γ i) : ℝ) = c (Function.update γ j r) := by
      dsimp only [c]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        show α' j = b from Function.update_self _ _ _, Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun _ hi ↦
        by simp [α', Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have hsplit : ∀ γ ∈ boxBelow α, (∏ i, ((α i).choose (γ i) : ℝ)) • T γ =
        (if 0 < γ j then c (Function.update γ j (γ j - 1)) • T γ else 0) + c γ • T γ := by
      intro γ _; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hb,
        choose_succ_split b (γ j), add_mul, hrem γ (γ j), Function.update_eq_self, add_smul]
      by_cases hp : 0 < γ j <;> simp [hp, hrem]
    have hs1 : ∑ γ ∈ boxBelow α', c γ • T (Function.update γ j (γ j + 1)) =
        ∑ γ ∈ (boxBelow α).filter (0 < · j), c (Function.update γ j (γ j - 1)) • T γ :=
      Finset.sum_nbij' (fun γ ↦ Function.update γ j (γ j + 1))
        (fun γ ↦ Function.update γ j (γ j - 1))
        (fun γ hγ ↦ Finset.mem_filter.mpr ⟨mem_boxBelow.mpr fun i ↦ by
          by_cases hi : i = j
          · simp [hi, hb]; simpa [α'] using mem_boxBelow.mp hγ j
          · simp [hi]; simpa [α', hi] using mem_boxBelow.mp hγ i, by simp⟩)
        (fun γ hγ ↦ mem_boxBelow.mpr fun i ↦ by
          have h1 := mem_boxBelow.mp (Finset.mem_filter.mp hγ).1 i
          have h2 := (Finset.mem_filter.mp hγ).2
          by_cases hi : i = j <;> simp [hi, α', hb] at h1 ⊢ <;> omega)
        (fun _ _ ↦ by simp [Function.update_idem, Function.update_eq_self])
        (fun γ hγ ↦ by
          simp [Function.update_idem, Nat.sub_add_cancel (Finset.mem_filter.mp hγ).2])
        (fun _ _ ↦ by simp [Function.update_idem, Function.update_eq_self])
    have hs2 : ∑ γ ∈ boxBelow α', c γ • T γ = ∑ γ ∈ boxBelow α, c γ • T γ :=
      Finset.sum_subset (fun γ hγ ↦ mem_boxBelow.mpr fun i ↦ (mem_boxBelow.mp hγ i).trans
        (by by_cases hi : i = j <;> simp [α', hi, hb])) fun γ hγ hn ↦ by
        obtain ⟨i, hi⟩ := not_forall.mp (mt mem_boxBelow.mpr hn)
        have hij : i = j := by_contra fun h ↦ hi (by simpa [α', h] using mem_boxBelow.mp hγ i)
        subst hij; dsimp only [c]
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [Nat.choose_eq_zero_of_lt (not_le.mp hi)]), zero_smul]
    symm; rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← hs1, ← hs2]

private lemma sum_boxBelow_prod_choose {d : ℕ} (α : Fin d → ℕ) :
    ∑ γ ∈ boxBelow α, (∏ i : Fin d, (Nat.choose (α i) (γ i) : ℝ)) = (2 : ℝ) ^ (∑ i, α i) := by
  rw [← Finset.prod_pow_eq_pow_sum, show (∏ i : Fin d, (2 : ℝ) ^ α i) =
      ∏ i : Fin d, ∑ r : Finset.range (α i + 1), (Nat.choose (α i) r.val : ℝ) from
    Finset.prod_congr rfl fun i _ ↦ by
      rw [Finset.sum_coe_sort (Finset.range (α i + 1)) (fun r ↦ (Nat.choose (α i) r : ℝ))]
      exact_mod_cast (Nat.sum_range_choose (α i)).symm, Fintype.prod_sum]
  exact Finset.sum_bij (fun γ _ i ↦ ⟨γ i, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (mem_boxBelow.mp ‹_› i))⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ funext fun i ↦ congrArg Subtype.val (congrFun heq i)) (fun g _ ↦
      ⟨fun i ↦ (g i).val, mem_boxBelow.mpr fun i ↦ Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (g i).property), rfl⟩) (fun _ _ ↦ rfl)
end MultiIndexHelpers

/-! ### 2. Affine Shrink and Mollification for $W^{m,\infty}_M$ -/

section MollifyApprox
private abbrev lsmulℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

private lemma univ_nonempty {d : ℕ} (hd : 1 ≤ d) :
    (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, by simp⟩

private lemma abs_sub_ofLp_le_of_mem_closedBall {d : ℕ} {x y : E d} {r : ℝ}
    (hy : y ∈ closedBall x r) (i : Fin d) : |y.ofLp i - x.ofLp i| ≤ r :=
  (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - x) i).trans
    (by simpa [mem_closedBall, dist_eq_norm] using hy)

private lemma integrable_indicator_openEuclidBox {d : ℕ} {a b : Fin d → ℝ} {M : ℝ}
    {g : E d → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (openEuclidBox a b)))
    (hgb : ∀ᵐ x ∂(volume.restrict (openEuclidBox a b)), |g x| ≤ M) :
    Integrable ((openEuclidBox a b).indicator g) volume :=
  (integrable_indicator_iff (measurableSet_openEuclidBox a b)).mpr ((integrableOn_const
    (ne_top_of_le_ne_top (isCompact_euclidBox a b).measure_lt_top.ne (measure_mono
      (openEuclidBox_subset_euclidBox a b)))).mono' hg_meas
    (hgb.mono fun _ hy ↦ by simpa [Real.norm_eq_abs] using hy))

private lemma euclidMultiIndexDeriv_convolution_left {d : ℕ} {φ g : E d → ℝ}
    (hφ_cs : HasCompactSupport φ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : LocallyIntegrable g volume) : ∀ (k : ℕ) (α : Fin d → ℕ), ∑ i, α i = k →
      euclidMultiIndexDeriv α (φ ⋆[lsmulℝ, volume] g) =
        (euclidMultiIndexDeriv α φ) ⋆[lsmulℝ, volume] g
  | 0, α, hα => by rcases eq_zero_of_sum_eq_zero hα with rfl; simp
  | k + 1, α, hα => by
    obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hα
    rw [euclidMultiIndexDeriv_peel_outer j hb (contDiff_infty.mp
        (hφ_cs.contDiff_convolution_left lsmulℝ hφ_cd hg) _),
      euclidMultiIndexDeriv_convolution_left hφ_cs hφ_cd hg k _ hupd,
      euclidMultiIndexDeriv_peel_outer j hb (contDiff_infty.mp hφ_cd _)]
    ext x; rw [euclidCoordDeriv_apply, ← convolution_flip (L := lsmulℝ),
      (hasCompactSupport_euclidMultiIndexDeriv _ hφ_cs |>.fderiv_convolution_right_apply _ hg
        (contDiff_euclidMultiIndexDeriv _ (contDiff_infty.mp hφ_cd _)) x _),
      convolution_flip (L := lsmulℝ)]; rfl

private lemma abs_euclidMultiIndexDeriv_mollify_le {d : ℕ} {a b : Fin d → ℝ} {g w : E d → ℝ}
    {α : Fin d → ℕ} {M : ℝ} (hwd : HasMultiIndexWeakDerivOn (openEuclidBox a b) α g w)
    (hwb : ∀ᵐ x ∂(volume.restrict (openEuclidBox a b)), |w x| ≤ M)
    (hgb : ∀ᵐ x ∂(volume.restrict (openEuclidBox a b)), |g x| ≤ M)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (openEuclidBox a b)))
    (φ : ContDiffBump (0 : E d)) {x : E d} (hx : closedBall x φ.rOut ⊆ openEuclidBox a b) :
    |euclidMultiIndexDeriv α
      (φ.normed volume ⋆[lsmulℝ, volume] ((openEuclidBox a b).indicator g)) x| ≤ M := by
  let B := openEuclidBox a b; let g0 := B.indicator g; let ρ := φ.normed volume
  let ψ : E d → ℝ := fun y ↦ ρ (x - y)
  have hψ_tsupp : tsupport ψ ⊆ closedBall x φ.rOut := closure_minimal (fun y
      (hy : x - y ∈ Function.support ρ) ↦ by
    rw [φ.support_normed_eq, mem_ball_zero_iff] at hy
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy.le) isClosed_closedBall
  rw [euclidMultiIndexDeriv_convolution_left φ.hasCompactSupport_normed φ.contDiff_normed
    (integrable_indicator_openEuclidBox hg_meas hgb).locallyIntegrable (∑ i, α i) α rfl]
  have hconv_eq : ((euclidMultiIndexDeriv α ρ ⋆[lsmulℝ, volume] g0) x) =
      (-1 : ℝ) ^ (∑ i, α i) * ∫ y in B, g y * euclidMultiIndexDeriv α ψ y := by
    have hsub := integral_sub_left_eq_self
      (fun y ↦ lsmulℝ (euclidMultiIndexDeriv α ρ (x - y)) (g0 y)) volume x
    simp only [sub_sub_cancel] at hsub
    rw [convolution_def, show (∫ t, lsmulℝ (euclidMultiIndexDeriv α ρ t) (g0 (x - t))) =
        ∫ y in B, g y * euclidMultiIndexDeriv α ρ (x - y) by
      rw [hsub, ← integral_indicator (measurableSet_openEuclidBox a b)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦
        by by_cases hy : y ∈ B <;> simp [g0, B, hy, mul_comm]), ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_openEuclidBox a b) fun y _ ↦ ?_
    rw [euclidMultiIndexDeriv_comp_sub_left x (∑ i, α i) α rfl (contDiff_infty.mp
      φ.contDiff_normed _) y, mul_left_comm (g y), ← mul_assoc _ ((-1) ^ _), ← mul_pow,
      show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul, mul_comm (g y)]
  rw [hconv_eq, (hasMultiIndexWeakDerivOn_iff.mp hwd).2.2 ψ
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x φ.rOut)
        ((subset_tsupport ψ).trans hψ_tsupp))
      (φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)) (hψ_tsupp.trans hx), ← mul_assoc,
    ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul]
  have hρ_int : Integrable (fun y ↦ M * ρ (x - y)) volume :=
    (φ.integrable_normed.comp_sub_left x).const_mul M
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hρ_int.integrableOn (hwb.mono fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed (x - y))]
    exact mul_le_mul_of_nonneg_right hy (φ.nonneg_normed (x - y)))).trans ?_
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero (f := ψ) fun y hy ↦
    image_eq_zero_of_notMem_tsupport (f := ψ) fun hm ↦ hy (hx (hψ_tsupp hm))]
  change M * ∫ y, ρ (x - y) ≤ M
  rw [integral_sub_left_eq_self ρ volume x, φ.integral_normed, mul_one]

private lemma lipschitz_of_ae_mollify_tendsto {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {M : ℝ}
    {a b : Fin d → ℝ} {f : E d → ℝ} (hf : MemSobolevBall m M (euclidBox a b) f)
    (hf0_int : Integrable ((openEuclidBox a b).indicator f) volume)
    {φ : ℕ → ContDiffBump (0 : E d)} (hφ_out : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    {x y : E d} (hx_open : x ∈ openEuclidBox a b) (hy_open : y ∈ openEuclidBox a b)
    (hx_tend : Tendsto (fun n ↦ ((φ n).normed volume ⋆[lsmulℝ, volume]
      ((openEuclidBox a b).indicator f)) x) atTop (𝓝 (f x)))
    (hy_tend : Tendsto (fun n ↦ ((φ n).normed volume ⋆[lsmulℝ, volume]
      ((openEuclidBox a b).indicator f)) y) atTop (𝓝 (f y))) :
    |f y - f x| ≤ M * ∑ i : Fin d, |y.ofLp i - x.ofLp i| := by
  let B := openEuclidBox a b; obtain ⟨_, hf_meas, hfb_open, _⟩ := memSobolevBall_iff.mp hf
  rw [← volume_restrict_openEuclidBox_eq a b] at hf_meas hfb_open
  let δ : ℝ := (Finset.univ.inf' (univ_nonempty hd) fun i ↦
    min (min (x.ofLp i) (y.ofLp i) - a i) (b i - max (x.ofLp i) (y.ofLp i))) / 2
  have hδ : 0 < δ := div_pos ((Finset.lt_inf'_iff _).mpr fun i _ ↦ lt_min
    (sub_pos.mpr (lt_min (hx_open i).1 (hy_open i).1))
    (sub_pos.mpr (max_lt (hx_open i).2 (hy_open i).2))) two_pos
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hy_tend.sub hx_tend)) ?_
  filter_upwards [hφ_out.eventually (gt_mem_nhds hδ)] with n hn
  let gn := (φ n).normed volume ⋆[lsmulℝ, volume] (B.indicator f)
  have hgn_cd : ContDiff ℝ (⊤ : ℕ∞) gn := (φ n).hasCompactSupport_normed.contDiff_convolution_left
    lsmulℝ (φ n).contDiff_normed hf0_int.locallyIntegrable
  have hseg_sub : ∀ s ∈ Icc (0 : ℝ) 1, closedBall (x + s • (y - x)) (φ n).rOut ⊆ B := by
    intro s hs w hw i; let xi := x.ofLp i; let yi := y.ofLp i
    have hdist := abs_le.mp (abs_sub_ofLp_le_of_mem_closedBall hw i)
    have hδ_le : 2 * δ ≤ min (min xi yi - a i) (b i - max xi yi) := by
      have := Finset.inf'_le (f := fun j ↦ min (min (x.ofLp j) (y.ofLp j) - a j)
        (b j - max (x.ofLp j) (y.ofLp j))) (Finset.mem_univ i); dsimp only [δ]; linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hdist
    exact ⟨by nlinarith [hdist.1, min_le_left xi yi, min_le_right xi yi, hs.1, hs.2, hn,
        hδ_le.trans (min_le_left _ _), hδ],
      by nlinarith [hdist.2, le_max_left xi yi, le_max_right xi yi, hs.1, hs.2, hn,
        hδ_le.trans (min_le_right _ _), hδ]⟩
  have hgn_ftc : gn y - gn x = ∫ s in (0 : ℝ)..1, fderiv ℝ gn (x + s • (y - x)) (y - x) := by
    simpa only [one_smul, zero_smul, add_sub_cancel, add_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun s ↦
        gn (x + s • (y - x))) (fun s _ ↦ ((contDiff_infty.mp hgn_cd 1).differentiable
        one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (by
          simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x))
        ((((contDiff_infty.mp hgn_cd 1).continuous_fderiv one_ne_zero).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const |>.intervalIntegrable _ _)).symm
  change |gn y - gn x| ≤ _
  rw [hgn_ftc, intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M * ∑ i : Fin d, |y.ofLp i - x.ofLp i|) ?_
    ).trans_eq (by simp [Measure.real])
  rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun s hs ↦ ?_
  rw [Real.norm_eq_abs, fderiv_eq_sum_coordDeriv, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  obtain ⟨w, hwd, hwb⟩ := (memSobolevBall_iff.mp hf).2.2.2 (Pi.single i 1) (by simpa using hm)
  rw [interior_euclidBox] at hwd hwb; rw [abs_mul, mul_comm M,
    ← euclidMultiIndexDeriv_piSingle i (contDiff_infty.mp hgn_cd 1)]
  exact mul_le_mul_of_nonneg_left (abs_euclidMultiIndexDeriv_mollify_le hwd hwb hfb_open hf_meas
    (φ n) (hseg_sub s ⟨hs.1.le, hs.2⟩)) (abs_nonneg _)

/-- **Affine shrink and mollification for $W^{m,\infty}_M(\prod_{i=1}^d [a_i, b_i])$**:
for $d \ge 1$, $m \ge 1$, $M \ge 0$, $f \in W^{m,\infty}_M(\mathrm{euclidBox}\;a\;b)$, and
$\eta \in (0, 1/4]$, there exists $f_\eta \in C^\infty(\mathbb{R}^d)$ with derivatives up to
order $m$ bounded by $M$ on the closed box and
$|f_\eta(x) - f(x)| \le \bigl(\sum_i (b_i - a_i)\bigr) M \eta$ a.e. -/
theorem exists_contDiff_approx_memSobolevBall {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {M : ℝ}
    (hM : 0 ≤ M) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemSobolevBall m M (euclidBox a b) f) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∃ f_η : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f_η ∧
      (∀ x ∈ euclidBox a b, ∀ α : Fin d → ℕ, ∑ i, α i ≤ m →
        |euclidMultiIndexDeriv α f_η x| ≤ M) ∧
      (∀ᵐ x ∂(volume.restrict (euclidBox a b)),
        |f_η x - f x| ≤ (∑ i : Fin d, (b i - a i)) * M * η) := by
  let B := openEuclidBox a b
  let r_min : ℝ := Finset.univ.inf' (univ_nonempty hd) fun i ↦ (b i - a i) / 2
  have hr_min : 0 < r_min :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos (sub_pos.mpr (hab i)) two_pos
  let φ_η : ContDiffBump (0 : E d) :=
    ⟨(η / 4) * r_min, (η / 2) * r_min, by positivity, by nlinarith⟩
  let φn := φ_η.normed volume; let center : E d := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
  let S_η : E d → E d := fun x ↦ center + (1 - η) • (x - center); let f0 := B.indicator f
  obtain ⟨_, hf_meas, hfb_open, _⟩ := memSobolevBall_iff.mp hf
  rw [← volume_restrict_openEuclidBox_eq a b] at hf_meas hfb_open
  have hf0_int := integrable_indicator_openEuclidBox hf_meas hfb_open
  let g_η := φn ⋆[lsmulℝ, volume] f0; let f_η : E d → ℝ := fun x ↦ g_η (S_η x)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_η := φ_η.hasCompactSupport_normed.contDiff_convolution_left
    lsmulℝ φ_η.contDiff_normed hf0_int.locallyIntegrable
  have hS_eq (x) : S_η x = (η • center) + WithLp.toLp 2 fun i ↦ (1 - η) * x.ofLp i := by
    ext i; simp only [S_η, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, center]
    ring
  have hxc : ∀ x ∈ euclidBox a b, ∀ i : Fin d, |x.ofLp i - center.ofLp i| ≤ (b i - a i) / 2 :=
    fun x hx i ↦ abs_le.mpr
      ⟨by change -((b i - a i) / 2) ≤ x.ofLp i - (a i + b i) / 2; linarith [(hx i).1],
       by change x.ofLp i - (a i + b i) / 2 ≤ (b i - a i) / 2; linarith [(hx i).2]⟩
  have hball_sub : ∀ x ∈ euclidBox a b, closedBall (S_η x) φ_η.rOut ⊆ B := fun x hx y hy i ↦ by
    have hS_dist : |(S_η x).ofLp i - center.ofLp i| ≤ (b i - a i) / 2 - η * r_min := by
      rw [show (S_η x).ofLp i - center.ofLp i = (1 - η) * (x.ofLp i - center.ofLp i) from by
        simp [S_η], abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - η)]
      nlinarith [hxc x hx i,
        Finset.inf'_le (f := fun j ↦ (b j - a j) / 2) (Finset.mem_univ i), hη0]
    have hy_dist := abs_sub_ofLp_le_of_mem_closedBall hy i; rw [abs_le] at hS_dist hy_dist
    have hrO : φ_η.rOut = (η / 2) * r_min := rfl; have hc : center.ofLp i = (a i + b i) / 2 := rfl
    exact ⟨by change a i < y.ofLp i; nlinarith [hS_dist.1, hy_dist.1, hrO, hr_min, hη0, hc],
      by change y.ofLp i < b i; nlinarith [hS_dist.2, hy_dist.2, hrO, hr_min, hη0, hc]⟩
  refine ⟨f_η, hg_cd.comp (contDiff_const.add
      ((contDiff_id.sub contDiff_const).const_smul (1 - η))), fun x hx α hα ↦ ?_, ?_⟩
  · obtain ⟨w, hwd, hwb⟩ := (memSobolevBall_iff.mp hf).2.2.2 α hα
    rw [interior_euclidBox] at hwd hwb
    have hcomp := euclidMultiIndexDeriv_comp_diagAffine (fun _ : Fin d ↦ (1 - η)) (η • center)
      (∑ i, α i) α rfl (contDiff_infty.mp hg_cd _) x
    rw [← show f_η = fun v ↦ g_η ((η • center) + WithLp.toLp 2 fun i ↦ (1 - η) * v.ofLp i)
        from funext fun v ↦ congrArg g_η (hS_eq v), ← hS_eq x] at hcomp
    rw [hcomp, abs_mul, Finset.prod_pow_eq_pow_sum, abs_pow,
      abs_of_nonneg (by linarith : 0 ≤ 1 - η)]
    exact (mul_le_mul (pow_le_one₀ (by linarith) (by linarith))
      (abs_euclidMultiIndexDeriv_mollify_le hwd hwb hfb_open hf_meas φ_η (hball_sub x hx))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  · rw [← volume_restrict_openEuclidBox_eq, ae_restrict_iff' (measurableSet_openEuclidBox a b)]
    have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (φ := ContDiffBump.shrinking hr_min) (K := 2) (ContDiffBump.tendsto_rOut_shrinking hr_min)
      (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hr_min n).le)
      hf0_int.locallyIntegrable
    have hφ_int : Integrable φn volume := φ_η.integrable_normed
    filter_upwards [hae_conv] with x hx_tend hx_open
    have hx_box := openEuclidBox_subset_euclidBox a b hx_open
    simp only [indicator_of_mem hx_open f] at hx_tend
    have hmp : MeasurePreserving (fun u : E d ↦ S_η x - u) volume volume := by
      simpa [sub_eq_add_neg, Function.comp_def] using
        (measurePreserving_add_left volume (S_η x)).comp (Measure.measurePreserving_neg volume)
    have hint1 : Integrable (fun u ↦ φn u * f0 (S_η x - u)) volume := by
      simpa using (φ_η.hasCompactSupport_normed.convolutionExists_left lsmulℝ
        φ_η.continuous_normed hf0_int.locallyIntegrable (S_η x)).integrable
    have hdiff_int : f_η x - f x = ∫ u, φn u * (f0 (S_η x - u) - f x) := by
      conv_lhs => rw [show f_η x = ∫ u, φn u * f0 (S_η x - u) from by
        simp [f_η, g_η, convolution_def], show f x = ∫ u, φn u * f x from by
        rw [integral_mul_const, φ_η.integral_normed, one_mul],
        ← integral_sub hint1 (hφ_int.mul_const (f x))]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hae_bd : ∀ᵐ u ∂volume, ‖φn u * (f0 (S_η x - u) - f x)‖ ≤
        φn u * ((∑ i, (b i - a i)) * M * η) := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hae_conv] with u hu_tend
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ_η.nonneg_normed u)]
      by_cases hu_ball : u ∈ closedBall (0 : E d) φ_η.rOut
      · have hmem : S_η x - u ∈ B := hball_sub x hx_box (by
          simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hu_ball)
        simp only [f0, B, indicator_of_mem hmem f] at hu_tend ⊢
        have hcoord_sum : ∑ i : Fin d, |(S_η x - u).ofLp i - x.ofLp i| ≤
            (∑ i : Fin d, (b i - a i)) * η := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
          have hu_i : |u.ofLp i| ≤ (η / 2) * ((b i - a i) / 2) :=
            (by simpa using abs_sub_ofLp_le_of_mem_closedBall hu_ball i :
              |u.ofLp i| ≤ φ_η.rOut).trans (mul_le_mul_of_nonneg_left
              (Finset.inf'_le (f := fun j ↦ (b j - a j) / 2) (Finset.mem_univ i)) (by positivity))
          rw [show (S_η x - u).ofLp i - x.ofLp i = -η * (x.ofLp i - center.ofLp i) - u.ofLp i
            from by simp [S_η]; ring]; refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_pos hη0]; nlinarith [hxc x hx_box i, hu_i, hab i]
        exact mul_le_mul_of_nonneg_left ((lipschitz_of_ae_mollify_tendsto hd hm hf hf0_int
          (ContDiffBump.tendsto_rOut_shrinking hr_min) hx_open hmem hx_tend hu_tend).trans
          ((mul_le_mul_of_nonneg_left hcoord_sum hM).trans_eq (by ring))) (φ_η.nonneg_normed u)
      · simp [φn, ContDiffBump.normed_def, φ_η.zero_of_le_dist (le_of_not_ge (by
          simpa [mem_closedBall] using hu_ball))]
    rw [hdiff_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hφ_int.mul_const _) hae_bd).trans_eq ?_
    rw [integral_mul_const, φ_η.integral_normed, one_mul]
end MollifyApprox

/-! ### 3. Multivariate Taylor Polynomial and $B$-Spline Quasi-Interpolant -/

section TaylorBSpline
private lemma euclidMultiIndexDeriv_sum {d : ℕ} (α : Fin d → ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → E d → ℝ) (hf : ∀ a ∈ s, ContDiff ℝ (∑ i, α i : ℕ) (f a)) :
    euclidMultiIndexDeriv α (∑ a ∈ s, f a) = ∑ a ∈ s, euclidMultiIndexDeriv α (f a) := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by
    simpa using euclidMultiIndexDeriv_const_smul α (0 : ℝ)
      (contDiff_const : ContDiff ℝ (∑ i, α i : ℕ) (fun _ : E d ↦ (1 : ℝ))))
    fun a s has ih hf ↦ ?_
  rw [Finset.sum_insert has, Finset.sum_insert has, euclidMultiIndexDeriv_add α
    (hf a (Finset.mem_insert_self a s)) (Finset.sum_induction f _ (fun _ _ ↦ ContDiff.add)
      contDiff_const fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
    ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma euclidMultiIndexDeriv_sub {d : ℕ} (α : Fin d → ℕ) {f g : E d → ℝ}
    (hf : ContDiff ℝ (∑ i, α i : ℕ) f) (hg : ContDiff ℝ (∑ i, α i : ℕ) g) :
    euclidMultiIndexDeriv α (f - g) = euclidMultiIndexDeriv α f - euclidMultiIndexDeriv α g := by
  have hng : ContDiff ℝ (∑ i, α i : ℕ) ((-1 : ℝ) • g) := hg.const_smul (-1 : ℝ)
  rw [show f - g = f + (-1 : ℝ) • g from by ext; simp [sub_eq_add_neg],
    euclidMultiIndexDeriv_add α hf hng, euclidMultiIndexDeriv_const_smul α (-1 : ℝ) hg]
  ext; simp [sub_eq_add_neg]

/-- Multivariate Taylor polynomial of total degree `< m` at base point `z` for `h`. -/
def taylorMultiPoly (d m : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (z t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ β : {β : Fin d → ℕ // ∑ i, β i < m}, (∏ i : Fin d, ((β.val i).factorial : ℝ)⁻¹) *
    euclidMultiIndexDeriv β.val h z * ∏ i : Fin d, (t.ofLp i - z.ofLp i) ^ β.val i

/-- Definitional unapplied identity for `taylorMultiPoly`. -/
theorem taylorMultiPoly_def (d m : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : taylorMultiPoly d m h z = fun t ↦
      ∑ β : {β : Fin d → ℕ // ∑ i, β i < m}, (∏ i : Fin d, ((β.val i).factorial : ℝ)⁻¹) *
        euclidMultiIndexDeriv β.val h z * ∏ i : Fin d, (t.ofLp i - z.ofLp i) ^ β.val i := by rfl

/-- Pointwise evaluation identity for `taylorMultiPoly`. -/
@[simp, grind =] theorem taylorMultiPoly_apply (d m : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (z t : EuclideanSpace ℝ (Fin d)) : taylorMultiPoly d m h z t =
      ∑ β : {β : Fin d → ℕ // ∑ i, β i < m}, (∏ i : Fin d, ((β.val i).factorial : ℝ)⁻¹) *
        euclidMultiIndexDeriv β.val h z * ∏ i : Fin d, (t.ofLp i - z.ofLp i) ^ β.val i := by rfl

private lemma contDiff_taylorMultiPoly {d m : ℕ} (h : E d → ℝ) (z : E d) :
    ContDiff ℝ (⊤ : ℕ∞) (taylorMultiPoly d m h z) := by
  rw [taylorMultiPoly_def]; exact ContDiff.sum (f := fun (β : {β : Fin d → ℕ // ∑ i, β i < m})
    (t : E d) ↦ (∏ i, ((β.val i).factorial : ℝ)⁻¹) * euclidMultiIndexDeriv β.val h z *
      ∏ i, (t.ofLp i - z.ofLp i) ^ β.val i) fun β _ ↦ contDiff_const.mul
    (contDiff_euclidProd_set (fun i ↦ (contDiff_id.sub contDiff_const).pow (β.val i)) Finset.univ)

private def sliceIdx (d K r : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range K).filter (fun β ↦ ∑ i, β i = r)

private lemma mem_sliceIdx {d K r : ℕ} {β : Fin d → ℕ} :
    β ∈ sliceIdx d K r ↔ (∀ i, β i < K) ∧ ∑ i, β i = r := by
  simp [sliceIdx, Fintype.mem_piFinset, Finset.mem_range]

private lemma sliceIdx_zero {d K : ℕ} (hK : 0 < K) : sliceIdx d K 0 = {0} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_sliceIdx.mpr ⟨fun _ ↦ hK, by simp⟩,
    fun _ hβ ↦ eq_zero_of_sum_eq_zero (mem_sliceIdx.mp hβ).2⟩

private lemma prod_inv_factorial_update {d : ℕ} (β : Fin d → ℕ) (j : Fin d) :
    (∏ i : Fin d, ((Function.update β j (β j + 1) i).factorial : ℝ)⁻¹) * ((β j : ℝ) + 1) =
      ∏ i : Fin d, ((β i).factorial : ℝ)⁻¹ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← Finset.mul_prod_erase
    Finset.univ (fun i ↦ ((β i).factorial : ℝ)⁻¹) (Finset.mem_univ j), Function.update_self,
    mul_right_comm, show ((β j + 1).factorial : ℝ)⁻¹ * ((β j : ℝ) + 1) = ((β j).factorial : ℝ)⁻¹
      from by rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp]
  exact congrArg _ (Finset.prod_congr rfl fun _ hi ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

private lemma sum_fin_sum_sliceIdx {d K r : ℕ} (hr : r + 1 < K) (T : (Fin d → ℕ) → ℝ) :
    ∑ j : Fin d, ∑ β ∈ sliceIdx d K r, T (Function.update β j (β j + 1)) * ((β j : ℝ) + 1) =
      ((r + 1 : ℕ) : ℝ) * ∑ γ ∈ sliceIdx d K (r + 1), T γ := by
  have hstep (j : Fin d) : ∑ β ∈ sliceIdx d K r, T (Function.update β j (β j + 1)) *
      ((β j : ℝ) + 1) = ∑ γ ∈ sliceIdx d K (r + 1), T γ * (γ j : ℝ) := by
    rw [← Finset.sum_subset (Finset.filter_subset (0 < · j) (sliceIdx d K (r + 1))) fun _ hγ hn ↦
      by simp only [Finset.mem_filter, hγ, true_and, not_lt, Nat.le_zero] at hn; simp [hn]]
    refine Finset.sum_nbij' (fun β ↦ Function.update β j (β j + 1))
      (fun γ ↦ Function.update γ j (γ j - 1))
      (fun β hβ ↦ Finset.mem_filter.mpr ⟨mem_sliceIdx.mpr ⟨fun i ↦ by
        obtain ⟨hK, _⟩ := mem_sliceIdx.mp hβ
        have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        by_cases hi : i = j <;> simp [hi, hK i]; omega,
        by have := (mem_sliceIdx.mp hβ).2; have := sum_update_eq β j (β j + 1); omega⟩, by simp⟩)
      (fun γ hγ ↦ mem_sliceIdx.mpr (by
        rw [Finset.mem_filter, mem_sliceIdx] at hγ; obtain ⟨⟨hK, _⟩, hjpos⟩ := hγ
        have := sum_update_eq γ j (γ j - 1); have := Nat.sub_add_cancel hjpos
        refine ⟨fun i ↦ ?_, by omega⟩
        by_cases hi : i = j <;> simp [hi, hK i]; have := hK j; omega))
      (fun _ _ ↦ by simp [Function.update_idem, Function.update_eq_self])
      (fun γ hγ ↦ by simp [Function.update_idem, Nat.sub_add_cancel (Finset.mem_filter.mp hγ).2])
      (fun _ _ ↦ by simp [Function.update_self])
  simp_rw [hstep]; rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ hγ ↦ by
    rw [← Finset.mul_sum, mul_comm (T γ)]; congr 1; exact_mod_cast (mem_sliceIdx.mp hγ).2

private lemma iteratedFDeriv_eq_sum_slice {d K : ℕ} (v : E d) :
    ∀ (r : ℕ), r < K → ∀ {h : E d → ℝ}, ContDiff ℝ r h →
      ∀ z, (r.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ r h z (fun _ ↦ v) =
        ∑ β ∈ sliceIdx d K r, (∏ i : Fin d, ((β i).factorial : ℝ)⁻¹) *
          euclidMultiIndexDeriv β h z * ∏ i : Fin d, v.ofLp i ^ β i
  | 0, hr, _, _, _ => by simp [sliceIdx_zero hr]
  | r + 1, hr, h, hh, z => by
    let F := fun w ↦ (r.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ r h w (fun _ ↦ v)
    have hF_sum : F = ∑ β ∈ sliceIdx d K r, ((∏ i, ((β i).factorial : ℝ)⁻¹) *
        ∏ i, v.ofLp i ^ β i) • euclidMultiIndexDeriv β h := by
      ext w; rw [Finset.sum_apply, show F w = _ from iteratedFDeriv_eq_sum_slice v r
        (Nat.lt_of_succ_lt hr) (hh.of_le (by exact_mod_cast Nat.le_succ r)) w]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; ring
    have hF_fd : fderiv ℝ F z v = (r.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (r + 1) h z (fun _ ↦ v) := by
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E d) ℝ (fun _ ↦ v)
      change (fderiv ℝ (fun w ↦ (r.factorial : ℝ)⁻¹ * (ev ∘ iteratedFDeriv ℝ r h) w) z) v = _
      rw [((ev.hasFDerivAt.comp z ((hh.differentiable_iteratedFDeriv (m := r)
        (by norm_cast; omega) z).hasFDerivAt)).const_mul (r.factorial : ℝ)⁻¹).fderiv]
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ev,
        ContinuousMultilinearMap.apply_apply]; rw [iteratedFDeriv_succ_apply_left]; rfl
    have hcd1 {β} (hβ : β ∈ sliceIdx d K r) : Differentiable ℝ (euclidMultiIndexDeriv β h) :=
      (contDiff_euclidMultiIndexDeriv β (hh.of_le (by
        rw [(mem_sliceIdx.mp hβ).2]; norm_cast; omega))).differentiable one_ne_zero
    let T : (Fin d → ℕ) → ℝ := fun γ ↦
      (∏ i, ((γ i).factorial : ℝ)⁻¹) * euclidMultiIndexDeriv γ h z * ∏ i, v.ofLp i ^ γ i
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc, show (r.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (r + 1) h z (fun _ ↦ v) =
        ((r + 1 : ℕ) : ℝ) * ∑ γ ∈ sliceIdx d K (r + 1), T γ by
      rw [← hF_fd, fderiv_eq_sum_coordDeriv, ← sum_fin_sum_sliceIdx hr T]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show euclidCoordDeriv j F z = ∑ β ∈ sliceIdx d K r, ((∏ i, ((β i).factorial : ℝ)⁻¹) *
            ∏ i, v.ofLp i ^ β i) * euclidMultiIndexDeriv (Function.update β j (β j + 1)) h z by
          rw [hF_sum, euclidCoordDeriv_sum j _ _ fun _ hβ ↦ by simpa using (hcd1 hβ).const_smul _,
            Finset.sum_apply]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
          rw [euclidCoordDeriv_const_smul j _ (hcd1 hβ), Pi.smul_apply, smul_eq_mul,
            euclidCoordDeriv_multiIndexDeriv j β (by rw [(mem_sliceIdx.mp hβ).2]; exact hh)],
        Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_; dsimp only [T]
      rw [show v.ofLp j * (((∏ i, ((β i).factorial : ℝ)⁻¹) * ∏ i, v.ofLp i ^ β i) *
          euclidMultiIndexDeriv (Function.update β j (β j + 1)) h z) = (∏ i, ((β i).factorial :
          ℝ)⁻¹) * (v.ofLp j * ∏ i, v.ofLp i ^ β i) * euclidMultiIndexDeriv (Function.update β j
          (β j + 1)) h z by ring, ← prod_inv_factorial_update β j, ← prod_pow_update_succ]; ring,
      ← mul_assoc (((r + 1 : ℕ) : ℝ)⁻¹), inv_mul_cancel₀ (by positivity), one_mul]

private lemma sum_sliceIdx_inv_factorial {d K : ℕ} :
    ∀ (r : ℕ), r < K → ∑ β ∈ sliceIdx d K r, (∏ i : Fin d, ((β i).factorial : ℝ)⁻¹) =
      (r.factorial : ℝ)⁻¹ * (d : ℝ) ^ r
  | 0, hr => by simp [sliceIdx_zero hr]
  | r + 1, hr => by
    have hsum := sum_fin_sum_sliceIdx (d := d) (K := K) hr
      (fun γ ↦ ∏ i : Fin d, ((γ i).factorial : ℝ)⁻¹)
    simp_rw [prod_inv_factorial_update, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_sliceIdx_inv_factorial (d := d) r (Nat.lt_of_succ_lt hr)] at hsum
    apply mul_left_cancel₀ (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)
    rw [← hsum, Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ', ← mul_assoc ((r + 1 : ℕ) :
      ℝ), ← mul_assoc ((r + 1 : ℕ) : ℝ), mul_inv_cancel₀ (by positivity)]; ring

/-- Agreement of `taylorMultiPoly d m h z t` with the coordinate-free Fréchet Taylor sum
$\sum_{r < m} \frac{1}{r!} D^r h(z)(t - z, \dots, t - z)$. -/
theorem taylorMultiPoly_eq_sum_iteratedFDeriv {d m : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ m h) (z t : EuclideanSpace ℝ (Fin d)) : taylorMultiPoly d m h z t =
      ∑ r ∈ Finset.range m, (r.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ r h z (fun _ ↦ t - z) := by
  cases m with
  | zero => simp [Finset.sum_eq_zero fun (β : {β : Fin d → ℕ // ∑ i, β i < 0}) _ ↦
      absurd β.property (Nat.not_lt_zero _)]
  | succ m' =>
    let U := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (m' + 1)).filter (∑ i, · i < m' + 1)
    let T : (Fin d → ℕ) → ℝ := fun β ↦ (∏ i, ((β i).factorial : ℝ)⁻¹) *
      euclidMultiIndexDeriv β h z * ∏ i, (t.ofLp i - z.ofLp i) ^ β i
    rw [show taylorMultiPoly d (m' + 1) h z t = ∑ β ∈ U, T β by
        rw [taylorMultiPoly_apply]; exact Finset.sum_bij (fun β _ ↦ β.val) (fun β _ ↦
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)).trans_lt β.property),
            β.property⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun β hβ ↦ ⟨⟨β,
                (Finset.mem_filter.mp hβ).2⟩,
            Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl,
      ← Finset.sum_fiberwise_of_maps_to (fun β hβ ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hβ).2) T]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; have hr_lt := Finset.mem_range.mp hr
    rw [show U.filter (fun β ↦ ∑ i, β i = r) = sliceIdx d (m' + 1) r from Finset.ext fun β ↦ by
      simp only [U, sliceIdx, Finset.mem_filter]; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.symm ▸ hr_lt⟩, h.2⟩⟩]
    exact (iteratedFDeriv_eq_sum_slice (t - z) r hr_lt
      (hh.of_le (by exact_mod_cast hr_lt.le)) z).symm

private lemma iteratedDeriv_sub_const_pow (c : ℝ) :
    ∀ (q b : ℕ) (y : ℝ), iteratedDeriv q (fun x : ℝ ↦ (x - c) ^ b) y =
      if q ≤ b then (b.factorial : ℝ) * ((b - q).factorial : ℝ)⁻¹ * (y - c) ^ (b - q) else 0
  | 0, _, _ => by simp [Nat.factorial_ne_zero]
  | _ + 1, 0, _ => by simp [iteratedDeriv_succ']
  | q + 1, b + 1, y => by
    rw [iteratedDeriv_succ', show deriv (fun x : ℝ ↦ (x - c) ^ (b + 1)) =
        fun x ↦ ((b + 1 : ℕ) : ℝ) * (x - c) ^ b from by ext x; simp,
      iteratedDeriv_const_mul_field, iteratedDeriv_sub_const_pow]
    by_cases hqb : q ≤ b
    · simp [hqb, show q + 1 ≤ b + 1 by omega, Nat.succ_sub_succ, Nat.factorial_succ]; ring
    · simp [hqb, show ¬ (q + 1 ≤ b + 1) by omega]

/-- Differentiating `taylorMultiPoly d m h z` by a multi-index `γ` shifts the Taylor degree to
`m - ∑ i, γ i` and shifts the base function to `euclidMultiIndexDeriv γ h`. -/
theorem euclidMultiIndexDeriv_taylorMultiPoly {d m : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (hh : ContDiff ℝ m h) (z : EuclideanSpace ℝ (Fin d)) (γ : Fin d → ℕ) :
    euclidMultiIndexDeriv γ (taylorMultiPoly d m h z) =
      taylorMultiPoly d (m - ∑ i, γ i) (euclidMultiIndexDeriv γ h) z := by
  ext t
  let C (β : {β : Fin d → ℕ // ∑ i, β i < m}) : ℝ :=
    (∏ i, ((β.val i).factorial : ℝ)⁻¹) * euclidMultiIndexDeriv β.val h z
  let P (β : {β : Fin d → ℕ // ∑ i, β i < m}) (y : E d) : ℝ := ∏ i, (y.ofLp i - z.ofLp i) ^ β.val i
  have hP_cd (β) : ContDiff ℝ (∑ i, γ i : ℕ) (P β) :=
    contDiff_euclidProd_set (fun i ↦ (contDiff_id.sub contDiff_const).pow (β.val i)) Finset.univ
  rw [show taylorMultiPoly d m h z = ∑ β, C β • P β from by
      ext y; rw [taylorMultiPoly_apply, Finset.sum_apply]; rfl,
    euclidMultiIndexDeriv_sum γ Finset.univ (fun β ↦ C β • P β)
      fun β _ ↦ (hP_cd β).const_smul (C β), Finset.sum_apply]
  have hterm (β : {β : Fin d → ℕ // ∑ i, β i < m}) :
      euclidMultiIndexDeriv γ (C β • P β) t = if ∀ i, γ i ≤ β.val i then
        (∏ i, (((β.val i - γ i).factorial : ℝ)⁻¹)) * euclidMultiIndexDeriv β.val h z *
          ∏ i, (t.ofLp i - z.ofLp i) ^ (β.val i - γ i) else 0 := by
    rw [euclidMultiIndexDeriv_const_smul γ (C β) (hP_cd β), Pi.smul_apply, smul_eq_mul,
      euclidMultiIndexDeriv_prod_coord (∑ i, γ i) γ rfl (fun i x ↦ (x - z.ofLp i) ^ β.val i)
        (fun i ↦ (contDiff_id.sub contDiff_const).pow _) t]
    simp_rw [iteratedDeriv_sub_const_pow]; by_cases hle : ∀ i, γ i ≤ β.val i
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle hc, Finset.prod_congr rfl fun i _ ↦
        ite_eq_left_iff.mpr fun hc ↦ absurd (hle i) hc]; simp_rw [Finset.prod_mul_distrib]
      have hinv : (∏ i, ((β.val i).factorial : ℝ)⁻¹) * ∏ i, ((β.val i).factorial : ℝ) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun _ _ ↦ inv_mul_cancel₀ (by positivity)
      dsimp only [C]; linear_combination (euclidMultiIndexDeriv β.val h z *
        (∏ x, ((β.val x - γ x).factorial : ℝ)⁻¹) *
        ∏ x, (t.ofLp x - z.ofLp x) ^ (β.val x - γ x)) * hinv
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hle]; push Not at hle; obtain ⟨i₀, hi₀⟩ := hle
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [not_le.mpr hi₀]), mul_zero]
  simp_rw [hterm, taylorMultiPoly_apply]; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun β hβ ↦ ⟨fun i ↦ β.val i - γ i, Nat.lt_sub_of_add_lt ((by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel
        ((Finset.mem_filter.mp hβ).2 i) : ∑ i, (β.val i - γ i) + ∑ i, γ i = ∑ i, β.val i).trans_lt
        β.property)⟩) (fun _ _ ↦ Finset.mem_univ _) (fun β₁ hβ₁ β₂ hβ₂ heq ↦ Subtype.ext
            (funext fun i ↦
      by have h1 := congrFun (congrArg Subtype.val heq) i; dsimp only at h1
         have := (Finset.mem_filter.mp hβ₁).2 i; have := (Finset.mem_filter.mp hβ₂).2 i; omega))
    (fun α _ ↦ ⟨⟨fun i ↦ α.val i + γ i, by rw [Finset.sum_add_distrib]; have := α.property; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ Nat.le_add_left _ _⟩,
      Subtype.ext (funext fun i ↦ Nat.add_sub_cancel _ _)⟩) fun β hβ ↦ by
    have hadd : (fun i ↦ (β.val i - γ i) + γ i) = β.val :=
      funext fun i ↦ Nat.sub_add_cancel ((Finset.mem_filter.mp hβ).2 i)
    have heq := euclidMultiIndexDeriv_add_index (∑ i, (β.val i - γ i))
      (fun i ↦ β.val i - γ i) γ rfl (hh.of_le (by rw [hadd]; exact_mod_cast β.property.le))
    rw [hadd] at heq; rw [heq]

/-- Multivariate Taylor remainder bound for all partial derivatives of order `≤ m`. -/
theorem abs_euclidMultiIndexDeriv_sub_taylorMultiPoly_le {d m : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ m h)
    {z t : EuclideanSpace ℝ (Fin d)} {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r)
    (htz : ∀ i, |t.ofLp i - z.ofLp i| ≤ r)
    (hbnd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α : Fin d → ℕ, ∑ i, α i = m →
      |euclidMultiIndexDeriv α h (z + s • (t - z))| ≤ B) {γ : Fin d → ℕ} (hγ : ∑ i, γ i ≤ m) :
    |euclidMultiIndexDeriv γ h t - euclidMultiIndexDeriv γ (taylorMultiPoly d m h z) t| ≤
      (d : ℝ) ^ (m - ∑ i, γ i) * B * r ^ (m - ∑ i, γ i) := by
  rw [euclidMultiIndexDeriv_taylorMultiPoly h hh z γ]
  rcases hγ.eq_or_lt with hγ_eq | hγ_lt
  · rw [hγ_eq, Nat.sub_self, pow_zero, pow_zero, one_mul, mul_one,
      show taylorMultiPoly d 0 (euclidMultiIndexDeriv γ h) z t = 0 from by
        rw [taylorMultiPoly_apply]; exact Finset.sum_eq_zero fun β _ ↦ absurd β.property (by omega),
      sub_zero]; simpa using hbnd 1 ⟨zero_le_one, le_rfl⟩ γ hγ_eq
  · set k := m - ∑ i, γ i
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    let g := euclidMultiIndexDeriv γ h
    have hg_cd : ContDiff ℝ k g := contDiff_euclidMultiIndexDeriv γ
      (hh.of_le (by norm_cast; exact (Nat.sub_add_cancel hγ).le))
    have hrem := map_add_eq_sum_add_integral_iteratedFDeriv (n := k') (f := g) (x := z)
      (y := t - z) (fun _ _ ↦ (hg_cd.of_le (by rw [hk']; norm_cast)).contDiffAt)
    rw [add_sub_cancel] at hrem; simp_rw [← hk', smul_eq_mul] at hrem
    rw [taylorMultiPoly_eq_sum_iteratedFDeriv hg_cd z t, show g t - ∑ j ∈ Finset.range k,
        (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g z (fun _ ↦ t - z) =
        ∫ s in (0 : ℝ)..1, (k'.factorial : ℝ)⁻¹ * ((1 - s) ^ k' *
          iteratedFDeriv ℝ (k' + 1) g (z + s • (t - z)) (fun _ ↦ t - z)) from by
        rw [hrem, add_sub_cancel_left, intervalIntegral.integral_const_mul],
      intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (d : ℝ) ^ k * B * r ^ k) ?_).trans_eq
      (by simp [Measure.real])
    rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun s hs ↦ ?_
    let ps := z + s • (t - z)
    have hifd_bd : (k'.factorial : ℝ)⁻¹ * |iteratedFDeriv ℝ (k' + 1) g ps (fun _ ↦ t - z)| ≤
        (d : ℝ) ^ k * B * r ^ k := by
      rw [show (k'.factorial : ℝ)⁻¹ = ((k' + 1 : ℕ) : ℝ) * ((k' + 1).factorial : ℝ)⁻¹ from by
          rw [Nat.factorial_succ, Nat.cast_mul]; field_simp, mul_assoc,
        ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k' + 1).factorial : ℝ)⁻¹), ← abs_mul,
        iteratedFDeriv_eq_sum_slice (K := k' + 2) (t - z) (k' + 1) (Nat.lt_succ_self _)
          (hg_cd.of_le (by rw [hk'])) ps]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun β ↦ (∏ i, ((β i).factorial : ℝ)⁻¹) * (B * r ^ k))
            fun β hβ ↦ ?_).trans_eq (by rw [← Finset.sum_mul,
            sum_sliceIdx_inv_factorial (k' + 1) (Nat.lt_succ_self _)])))
          (Nat.cast_nonneg _)).trans ?_
      · have hβ_sum : ∑ i, β i = k' + 1 := (mem_sliceIdx.mp hβ).2
        have hadd_sum : ∑ i, (β i + γ i) = m := by rw [Finset.sum_add_distrib]; omega
        have hfac : 0 ≤ ∏ i, ((β i).factorial : ℝ)⁻¹ := Finset.prod_nonneg fun _ _ ↦ by positivity
        have hpow_bd : |∏ i, (t - z).ofLp i ^ β i| ≤ r ^ k := by
          rw [Finset.abs_prod]; refine (Finset.prod_le_prod₀ (g := fun i ↦ r ^ β i)
            (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
            (by rw [Finset.prod_pow_eq_pow_sum, hβ_sum, hk'])
          rw [abs_pow, PiLp.sub_apply]; exact pow_le_pow_left₀ (abs_nonneg _) (htz i) _
        rw [abs_mul, abs_mul, abs_of_nonneg hfac, (congrFun (euclidMultiIndexDeriv_add_index
          (k' + 1) β γ hβ_sum (hh.of_le (by rw [hadd_sum]))) ps).symm]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hbnd s ⟨hs.1.le, hs.2⟩ _ hadd_sum) hfac)
          hpow_bd (abs_nonneg _) (mul_nonneg hfac hB)).trans_eq (by ring)
      · have h1 : ((k' + 1 : ℕ) : ℝ) * ((k' + 1).factorial : ℝ)⁻¹ ≤ 1 := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc]; push_cast
          rw [mul_inv_cancel₀ (by positivity), one_mul]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k')
        rw [mul_assoc _ _ (B * r ^ k), ← mul_assoc ((k' + 1 : ℕ) : ℝ)]
        exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (d : ℝ) ^ (k' + 1) *
          (B * r ^ k))).trans_eq (by rw [one_mul, hk']; ring)
    have h1s : |(1 - s) ^ k'| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg (by linarith [hs.2])]
      exact pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1.le])
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      mul_left_comm _ |(1 - s) ^ k'|]
    exact (mul_le_of_le_one_left (by positivity) h1s).trans hifd_bd

private def taylorMonomCoeff {d m : ℕ} (h : E d → ℝ) (z : E d)
    (η : {η : Fin d → ℕ // ∑ i, η i < m}) : ℝ :=
  ∑ β : {β : Fin d → ℕ // ∑ i, β i < m}, if ∀ i, η.val i ≤ β.val i then
    (∏ i, ((β.val i).factorial : ℝ)⁻¹) * euclidMultiIndexDeriv β.val h z *
      ∏ i, (Nat.choose (β.val i) (η.val i) : ℝ) * (-z.ofLp i) ^ (β.val i - η.val i) else 0

private lemma taylorMultiPoly_eq_monomial_sum {d m : ℕ} (h : E d → ℝ) (z t : E d) :
    taylorMultiPoly d m h z t =
      ∑ η : {η : Fin d → ℕ // ∑ i, η i < m}, taylorMonomCoeff h z η * ∏ i, t.ofLp i ^ η.val i := by
  have hexp (β : {β : Fin d → ℕ // ∑ i, β i < m}) :
      ∏ i, (t.ofLp i - z.ofLp i) ^ β.val i = ∑ η : {η : Fin d → ℕ // ∑ i, η i < m},
        (if ∀ i, η.val i ≤ β.val i then ∏ i, (Nat.choose (β.val i) (η.val i) : ℝ) *
          (-z.ofLp i) ^ (β.val i - η.val i) else 0) * ∏ i, t.ofLp i ^ η.val i := by
    rw [show ∏ i, (t.ofLp i - z.ofLp i) ^ β.val i = ∏ i, ∑ r : Finset.range (β.val i + 1),
        ((Nat.choose (β.val i) r.val : ℝ) * (-z.ofLp i) ^ (β.val i - r.val)) * t.ofLp i ^ r.val from
      Finset.prod_congr rfl fun i _ ↦ by
        rw [sub_eq_add_neg, add_pow, ← Finset.sum_coe_sort (Finset.range (β.val i + 1))]
        exact Finset.sum_congr rfl fun r _ ↦ by ring, Fintype.prod_sum]
    simp_rw [Finset.prod_mul_distrib, ite_mul, zero_mul]
    rw [← Finset.sum_filter (p := fun η : {η : Fin d → ℕ // ∑ i, η i < m} ↦ ∀ i, η.val i ≤ β.val i)]
    exact Finset.sum_bij (fun g _ ↦ ⟨fun i ↦ (g i).val, (Finset.sum_le_sum fun i _ ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (g i).property)).trans_lt β.property⟩) (fun g _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (g i).property)⟩) (fun _ _ _ _ heq ↦ funext fun i ↦ Subtype.ext
            (congrFun
        (congrArg Subtype.val heq) i)) (fun η hη ↦ ⟨fun i ↦ ⟨η.val i, Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.mem_filter.mp hη).2 i))⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rw [taylorMultiPoly_apply]; simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ ↦ ?_; rw [taylorMonomCoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> ring

private def unitCube (d : ℕ) : Set (E d) := euclidBox (0 : Fin d → ℝ) (fun _ ↦ 1)

private lemma convex_mem_unitCube {d : ℕ} {z t : E d} (hz : z ∈ unitCube d) (ht : t ∈ unitCube d)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : z + s • (t - z) ∈ unitCube d := fun i ↦ by
  have hzi : 0 ≤ z.ofLp i ∧ z.ofLp i ≤ 1 := hz i; have hti : 0 ≤ t.ofLp i ∧ t.ofLp i ≤ 1 := ht i
  exact ⟨by change 0 ≤ z.ofLp i + s * (t.ofLp i - z.ofLp i); nlinarith [hzi.1, hti.1, hs.1, hs.2],
    by change z.ofLp i + s * (t.ofLp i - z.ofLp i) ≤ 1; nlinarith [hzi.2, hti.2, hs.1, hs.2]⟩

private def bsplineTensor (p d N : ℕ) (k : Fin d → Fin (N + p)) (t : E d) : ℝ :=
  ∏ i, cardinalBSpline p ((N : ℝ) * t.ofLp i - ((k i).val : ℝ) + p)

private lemma contDiff_bsplineCoord {p m N : ℕ} (hmp : m + 1 ≤ p) (k : Fin (N + p)) :
    ContDiff ℝ m (fun y : ℝ ↦ cardinalBSpline p ((N : ℝ) * y - (k.val : ℝ) + p)) :=
  (contDiff_cardinalBSpline hmp).comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const)

private lemma contDiff_bsplineTensor {p d m N : ℕ} (hmp : m + 1 ≤ p)
    (k : Fin d → Fin (N + p)) : ContDiff ℝ m (bsplineTensor p d N k) :=
  contDiff_euclidProd_set (fun i ↦ contDiff_bsplineCoord hmp (k i)) Finset.univ

private def bsplineCenter {d p N : ℕ} (k : Fin d → Fin (N + p)) : E d :=
  WithLp.toLp 2 fun i ↦ min 1 (((k i).val : ℝ) / (N : ℝ))

private def bsplineTaylorPolySum (p d m N : ℕ) (h : E d → ℝ) (t : E d) : ℝ :=
  ∑ k : Fin d → Fin (N + p), bsplineTensor p d N k t * taylorMultiPoly d m h (bsplineCenter k) t

private def activeK (p d N : ℕ) (t : E d) : Finset (Fin d → Fin (N + p)) :=
  Fintype.piFinset fun i ↦ Finset.univ.filter fun ki : Fin (N + p) ↦
    (N : ℝ) * t.ofLp i - (ki.val : ℝ) + p ∈ Icc (0 : ℝ) ((p : ℝ) + 1)

private lemma bsplineCenter_mem_unitCube {d p N : ℕ} (k : Fin d → Fin (N + p)) :
    bsplineCenter k ∈ unitCube d := fun i ↦ ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

private lemma card_activeK_le (p d N : ℕ) (t : E d) : (activeK p d N t).card ≤ (p + 2) ^ d := by
  rw [activeK, Fintype.piFinset, Finset.card_map, Finset.card_pi]
  refine (Finset.prod_le_prod (g := fun _ ↦ p + 2) fun i _ ↦ ?_).trans_eq (by simp)
  rw [show (Finset.univ.filter fun ki : Fin (N + p) ↦ (N : ℝ) * t.ofLp i - (ki.val : ℝ) + p ∈
      Icc (0 : ℝ) ((p : ℝ) + 1)).card = Set.ncard {ki : Fin (N + p) |
        (N : ℝ) * t.ofLp i - (ki : ℝ) + p ∈ Icc (0 : ℝ) ((p : ℝ) + 1)} from by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp]
  exact card_active_bspline_indices_le p N ((N : ℝ) * t.ofLp i)

private lemma card_activeK_le_real (p d N : ℕ) (t : E d) :
    ((activeK p d N t).card : ℝ) ≤ ((p : ℝ) + 2) ^ d := by exact_mod_cast card_activeK_le p d N t

private lemma activeK_dist_le {p d N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) {t : E d}
    (ht : t ∈ unitCube d) {k : Fin d → Fin (N + p)} (hk : k ∈ activeK p d N t) (i : Fin d) :
    |t.ofLp i - (bsplineCenter k).ofLp i| ≤ (p : ℝ) / (N : ℝ) := by
  have hmem := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hk i)).2
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hb1 : -((p : ℝ) / N) ≤ t.ofLp i - ((k i).val : ℝ) / N := by
    rw [← mul_le_mul_iff_right₀ hN0]; field_simp; linarith [hmem.1]
  have hb2 : t.ofLp i - ((k i).val : ℝ) / N ≤ (p : ℝ) / N := by
    rw [← mul_le_mul_iff_right₀ hN0]; field_simp; linarith [hmem.2, hp1]
  change |t.ofLp i - min 1 (((k i).val : ℝ) / N)| ≤ (p : ℝ) / N; rw [abs_le]
  rcases le_or_gt (((k i).val : ℝ) / N) 1 with h | h
  · rw [min_eq_right h]; exact ⟨hb1, hb2⟩
  · rw [min_eq_left h.le]; exact ⟨by linarith [hb1], by linarith [(ht i).2, hN0]⟩

private lemma euclidMultiIndexDeriv_bsplineTensor {p d m N : ℕ} (hmp : m + 1 ≤ p)
    {γ : Fin d → ℕ} (hγ : ∑ i, γ i ≤ m) (k : Fin d → Fin (N + p)) (t : E d) :
    euclidMultiIndexDeriv γ (bsplineTensor p d N k) t = ∏ i, (N : ℝ) ^ γ i *
      iteratedDeriv (γ i) (cardinalBSpline p) ((N : ℝ) * t.ofLp i - ((k i).val : ℝ) + p) := by
  rw [show bsplineTensor p d N k = fun y ↦ ∏ i, cardinalBSpline p ((N : ℝ) * y.ofLp i -
      ((k i).val : ℝ) + p) from rfl, euclidMultiIndexDeriv_prod_coord (∑ j, γ j) γ rfl _
      (fun i ↦ contDiff_bsplineCoord (by omega) (k i)) t]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hrp : γ i + 1 ≤ p :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hγ |>.trans_lt hmp
  rw [show (fun y : ℝ ↦ cardinalBSpline p ((N : ℝ) * y - ((k i).val : ℝ) + p)) = fun y ↦
      cardinalBSpline p ((N : ℝ) * y + (-((k i).val : ℝ) + p)) from funext fun y ↦ by ring_nf,
    iteratedDeriv_comp_const_mul_add (contDiff_cardinalBSpline hrp),
    show (N : ℝ) * t.ofLp i + (-((k i).val : ℝ) + p) = (N : ℝ) * t.ofLp i - ((k i).val : ℝ) + p
      by ring]

private lemma euclidMultiIndexDeriv_bsplineTensor_eq_zero {p d m N : ℕ} (hmp : m + 1 ≤ p)
    {γ : Fin d → ℕ} (hγ : ∑ i, γ i ≤ m) {t : E d} {k : Fin d → Fin (N + p)}
    (hk : k ∉ activeK p d N t) : euclidMultiIndexDeriv γ (bsplineTensor p d N k) t = 0 := by
  rw [activeK, Fintype.mem_piFinset] at hk; push Not at hk; obtain ⟨i₀, hi₀⟩ := hk
  rw [Finset.mem_filter, not_and] at hi₀; have hnot := hi₀ (Finset.mem_univ _)
  have hrp : γ i₀ + 1 ≤ p := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i₀)).trans hγ |>.trans_lt hmp
  rw [euclidMultiIndexDeriv_bsplineTensor hmp hγ]; refine Finset.prod_eq_zero (Finset.mem_univ i₀)
    (by rw [mem_Icc, not_and_or] at hnot; rcases hnot with h1 | h2
        · rw [iteratedDeriv_cardinalBSpline_eq_zero_of_nonpos hrp (le_of_not_ge h1), mul_zero]
        · rw [iteratedDeriv_cardinalBSpline_eq_zero_of_ge hrp (le_of_not_ge h2), mul_zero])

private lemma abs_euclidMultiIndexDeriv_bsplineTensor_le {p d m N : ℕ} (hmp : m + 1 ≤ p)
    {γ : Fin d → ℕ} (hγ : ∑ i, γ i ≤ m) (k : Fin d → Fin (N + p)) (t : E d) :
    |euclidMultiIndexDeriv γ (bsplineTensor p d N k) t| ≤
      (N : ℝ) ^ (∑ i, γ i) * ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d := by
  rw [euclidMultiIndexDeriv_bsplineTensor hmp hγ, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (g := fun i ↦ (N : ℝ) ^ γ i * (2 * ((p : ℝ) + 1)) ^ (p + 1))
    (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq (by rw [Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_fin])
  have hγi := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hγ
  rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_cardinalBSpline_le hmp hγi _) (by positivity)

private lemma sum_bsplineTensor_eq_one {p d N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) {t : E d}
    (ht : t ∈ unitCube d) : ∑ k : Fin d → Fin (N + p), bsplineTensor p d N k t = 1 := by
  rw [show (∑ k : Fin d → Fin (N + p), bsplineTensor p d N k t) = ∑ k : Fin d → Fin (N + p),
      ∏ i, cardinalBSpline p ((N : ℝ) * t.ofLp i - ((k i).val : ℝ) + p) from rfl,
    ← Fintype.prod_sum (fun i (ki : Fin (N + p)) ↦
      cardinalBSpline p ((N : ℝ) * t.ofLp i - (ki.val : ℝ) + p))]
  exact Finset.prod_eq_one fun i _ ↦ sum_cardinalBSpline_eq_one hp hN (ht i).1 (ht i).2

private lemma abs_sub_bsplineTaylorPolySum_le {p d m N : ℕ} (hm : 1 ≤ m) (hmp : m + 1 ≤ p)
    (hN : 1 ≤ N) {h : E d → ℝ} (hh : ContDiff ℝ m h) {B : ℝ} (hB : 0 ≤ B)
    (hbnd : ∀ z ∈ unitCube d, ∀ α : Fin d → ℕ, ∑ i, α i ≤ m → |euclidMultiIndexDeriv α h z| ≤ B)
    {t : E d} (ht : t ∈ unitCube d) :
    |h t - bsplineTaylorPolySum p d m N h t| ≤ ((p : ℝ) + 2) ^ d *
      ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d * ((d : ℝ) * (p : ℝ)) ^ m * B / (N : ℝ) ^ m := by
  have hp : 1 ≤ p := (by omega); let c0 : ℝ := ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d
  rw [bsplineTaylorPolySum, show h t - ∑ k : Fin d → Fin (N + p), bsplineTensor p d N k t *
      taylorMultiPoly d m h (bsplineCenter k) t = ∑ k : Fin d → Fin (N + p),
      bsplineTensor p d N k t * (h t - taylorMultiPoly d m h (bsplineCenter k) t) from by
      conv_lhs => arg 1; rw [← one_mul (h t), ← sum_bsplineTensor_eq_one hp hN ht, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.sum_subset (Finset.subset_univ (activeK p d N t)) fun k _ hk ↦ by
      have hz := euclidMultiIndexDeriv_bsplineTensor_eq_zero (γ := 0) hmp (by simp) hk
      simp only [euclidMultiIndexDeriv_zero] at hz; simp [hz]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
      c0 * ((d : ℝ) * (p : ℝ)) ^ m * B / (N : ℝ) ^ m) fun k hk ↦ ?_).trans ?_)
  · have hbs : |bsplineTensor p d N k t| ≤ c0 := by
      simpa [c0] using abs_euclidMultiIndexDeriv_bsplineTensor_le (γ := 0) hmp (by simp) k t
    have hrem := abs_euclidMultiIndexDeriv_sub_taylorMultiPoly_le (γ := 0) hh hB
      (by positivity : 0 ≤ (p : ℝ) / (N : ℝ)) (activeK_dist_le hp hN ht hk)
      (fun s hs α hα ↦ hbnd _ (convex_mem_unitCube (bsplineCenter_mem_unitCube k) ht hs) α hα.le)
      (by simp)
    simp only [euclidMultiIndexDeriv_zero, Pi.zero_apply, Finset.sum_const_zero,
      tsub_zero] at hrem
    rw [abs_mul]; exact (mul_le_mul hbs hrem (abs_nonneg _) (by positivity)).trans_eq
      (by rw [div_pow, mul_pow]; ring)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (card_activeK_le_real p d N t) (by positivity)).trans_eq
      (by dsimp only [c0]; ring)

private lemma abs_euclidMultiIndexDeriv_bsplineTaylorPolySum_le {p d m N : ℕ} (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hmp : m + 1 ≤ p) (hN : 1 ≤ N) {h : E d → ℝ} (hh : ContDiff ℝ m h) {B : ℝ}
    (hB : 0 ≤ B)
    (hbnd : ∀ z ∈ unitCube d, ∀ α : Fin d → ℕ, ∑ i, α i ≤ m → |euclidMultiIndexDeriv α h z| ≤ B)
    {t : E d} (ht : t ∈ openEuclidBox 0 1) {α : Fin d → ℕ} (hα : ∑ i, α i ≤ m) :
    |euclidMultiIndexDeriv α (bsplineTaylorPolySum p d m N h) t| ≤ (1 + ((p : ℝ) + 2) ^ d *
      ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d * (2 * (d : ℝ) * (p : ℝ)) ^ m) * B := by
  have hp : 1 ≤ p := (by omega); have ht_cube := openEuclidBox_subset_euclidBox 0 1 ht
  let c0 : ℝ := ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d
  let g_k (k : Fin d → Fin (N + p)) (y : E d) : ℝ :=
    bsplineTensor p d N k y * (taylorMultiPoly d m h (bsplineCenter k) y - h y)
  have hdiff_cd (k : Fin d → Fin (N + p)) :
      ContDiff ℝ (∑ i, α i : ℕ) (taylorMultiPoly d m h (bsplineCenter k) - h) :=
    (contDiff_infty.mp (contDiff_taylorMultiPoly (m := m) h (bsplineCenter k)) _).sub
      (hh.of_le (by exact_mod_cast hα))
  have hgk_cd (k) : ContDiff ℝ (∑ i, α i : ℕ) (g_k k) :=
    ((contDiff_bsplineTensor hmp k).of_le (by exact_mod_cast hα)).mul (hdiff_cd k)
  rw [euclidMultiIndexDeriv_congr_of_eqOn α (openEuclidBox_isOpen 0 1) (g := h + ∑ k, g_k k)
      (fun y hy ↦ by
        simp only [Pi.add_apply, Finset.sum_apply, g_k, bsplineTaylorPolySum]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_bsplineTensor_eq_one hp hN (openEuclidBox_subset_euclidBox 0 1 hy), one_mul]
        ring) ht,
    euclidMultiIndexDeriv_add α (hh.of_le (by exact_mod_cast hα))
      (Finset.sum_induction g_k _ (fun _ _ ↦ ContDiff.add) contDiff_const fun k _ ↦ hgk_cd k),
    euclidMultiIndexDeriv_sum α Finset.univ g_k fun k _ ↦ hgk_cd k, Pi.add_apply,
    Finset.sum_apply]
  have hgk_eq (k) : euclidMultiIndexDeriv α (g_k k) t =
      ∑ γ ∈ boxBelow α, (∏ i, (Nat.choose (α i) (γ i) : ℝ)) *
        (euclidMultiIndexDeriv γ (bsplineTensor p d N k) t *
          (euclidMultiIndexDeriv (fun i ↦ α i - γ i) (taylorMultiPoly d m h (bsplineCenter k)) t
            - euclidMultiIndexDeriv (fun i ↦ α i - γ i) h t)) := by
    rw [show g_k k = bsplineTensor p d N k * (taylorMultiPoly d m h (bsplineCenter k) - h)
        from rfl,
      euclidMultiIndexDeriv_mul_aux (∑ i, α i) α rfl ((contDiff_bsplineTensor hmp k).of_le
        (by exact_mod_cast hα)) (hdiff_cd k), Finset.sum_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, euclidMultiIndexDeriv_sub _ (contDiff_infty.mp
      (contDiff_taylorMultiPoly (m := m) h (bsplineCenter k)) _) (hh.of_le (by
      exact_mod_cast (Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _).trans hα)), Pi.sub_apply]
  have hterm : ∀ k ∈ activeK p d N t, |euclidMultiIndexDeriv α (g_k k) t| ≤
      c0 * (2 * (d : ℝ) * (p : ℝ)) ^ m * B := fun k hk ↦ by
    rw [hgk_eq k]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun γ ↦
        (∏ i, ((α i).choose (γ i) : ℝ)) * (c0 * ((d : ℝ) * (p : ℝ)) ^ m * B))
        fun γ hγ ↦ ?_).trans ?_)
    · have hγ_i := mem_boxBelow.mp hγ
      have hsub_eq : ∑ i, γ i + ∑ i, (α i - γ i) = ∑ i, α i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_cancel' (hγ_i i)
      have hrem := abs_euclidMultiIndexDeriv_sub_taylorMultiPoly_le (γ := fun i ↦ α i - γ i) hh hB
        (by positivity : 0 ≤ (p : ℝ) / (N : ℝ)) (activeK_dist_le hp hN ht_cube hk)
        (fun s hs β hβ ↦ hbnd _ (convex_mem_unitCube (bsplineCenter_mem_unitCube k) ht_cube hs)
          β hβ.le) ((Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _).trans hα)
      have hfac : 0 ≤ ∏ i, ((α i).choose (γ i) : ℝ) := Finset.prod_nonneg fun _ _ ↦ by positivity
      rw [abs_sub_comm] at hrem; rw [abs_mul, abs_of_nonneg hfac, abs_mul]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul
        (abs_euclidMultiIndexDeriv_bsplineTensor_le hmp
          ((Finset.sum_le_sum fun i _ ↦ hγ_i i).trans hα) k t) hrem (abs_nonneg _)
        (by positivity)).trans ?_) hfac
      have hN_pow : (N : ℝ) ^ (∑ i, γ i) * ((N : ℝ)⁻¹) ^ (m - ∑ i, (α i - γ i)) ≤ 1 := by
        rw [inv_pow, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (pow_le_pow_right₀ (by exact_mod_cast hN) (by omega))
          (by positivity)
      calc _ = c0 * B * (((N : ℝ) ^ (∑ i, γ i) * ((N : ℝ)⁻¹) ^ (m - ∑ i, (α i - γ i))) *
            ((d : ℝ) * (p : ℝ)) ^ (m - ∑ i, (α i - γ i))) := by
            dsimp only [c0]; rw [div_pow, mul_pow]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul hN_pow (pow_le_pow_right₀
            (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (by exact_mod_cast hp))
            (Nat.sub_le m _)) (by positivity) zero_le_one) (by positivity)).trans_eq (by ring)
    · rw [← Finset.sum_mul, sum_boxBelow_prod_choose]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hα)
        (by positivity)).trans_eq (by rw [mul_assoc, mul_pow]; ring)
  have hsum_err : |∑ k, euclidMultiIndexDeriv α (g_k k) t| ≤
      ((p : ℝ) + 2) ^ d * c0 * (2 * (d : ℝ) * (p : ℝ)) ^ m * B := by
    rw [← Finset.sum_subset (Finset.subset_univ (activeK p d N t)) fun k _ hk ↦ by
      rw [hgk_eq k]; exact Finset.sum_eq_zero fun γ hγ ↦ by
        rw [euclidMultiIndexDeriv_bsplineTensor_eq_zero hmp ((Finset.sum_le_sum fun i _ ↦
          mem_boxBelow.mp hγ i).trans hα) hk, zero_mul, mul_zero]]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (card_activeK_le_real p d N t) (by positivity)).trans_eq
      (by ring)
  exact (abs_add_le _ _).trans ((add_le_add (hbnd t ht_cube α hα) hsum_err).trans_eq
    (by dsimp only [c0]; ring))
end TaylorBSpline

/-! ### 4. Sparse $\sigma_p$-Network Sobolev-Ball Approximation -/

section SobolevApprox
private lemma prod_abs_pow_le_one_add_sum_pow {d m : ℕ} (w : Fin d → ℝ) {α : Fin d → ℕ}
    (hα : ∑ i, α i ≤ m) : ∏ i : Fin d, |w i ^ α i| ≤ (1 + ∑ i : Fin d, |w i|) ^ m := by
  simp_rw [abs_pow]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _)
    (le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f := fun j ↦ |w j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hα

/-- Uniform $W^{m,\infty}$ Sobolev regularity constant for the sparse $\sigma_p$-network
approximants on `euclidBox a b`, independent of the grid parameter `N` and function `f`. -/
def bsplineTaylorSieveBound (d m p : ℕ) (a b : Fin d → ℝ) (M : ℝ) : ℝ :=
  (1 + ((p : ℝ) + 2) ^ d * ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d * (2 * (d : ℝ) * (p : ℝ)) ^ m) *
    ((1 + ∑ i : Fin d, |b i - a i|⁻¹) * (1 + ∑ i : Fin d, |b i - a i|)) ^ m * M

/-- Definitional identity for `bsplineTaylorSieveBound`. -/
theorem bsplineTaylorSieveBound_def (d m p : ℕ) (a b : Fin d → ℝ) (M : ℝ) :
    bsplineTaylorSieveBound d m p a b M = (1 + ((p : ℝ) + 2) ^ d *
      ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d * (2 * (d : ℝ) * (p : ℝ)) ^ m) *
      ((1 + ∑ i : Fin d, |b i - a i|⁻¹) * (1 + ∑ i : Fin d, |b i - a i|)) ^ m * M := by rfl

/-- Pointwise evaluation identity for `bsplineTaylorSieveBound`. -/
@[simp, grind =] theorem bsplineTaylorSieveBound_apply (d m p : ℕ) (a b : Fin d → ℝ) (M : ℝ) :
    bsplineTaylorSieveBound d m p a b M = (1 + ((p : ℝ) + 2) ^ d *
      ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d * (2 * (d : ℝ) * (p : ℝ)) ^ m) *
      ((1 + ∑ i : Fin d, |b i - a i|⁻¹) * (1 + ∑ i : Fin d, |b i - a i|)) ^ m * M :=
  bsplineTaylorSieveBound_def d m p a b M

/-- Nonnegativity of `bsplineTaylorSieveBound` whenever `0 ≤ M`. -/
theorem bsplineTaylorSieveBound_nonneg (d m p : ℕ) (a b : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ bsplineTaylorSieveBound d m p a b M := by rw [bsplineTaylorSieveBound_apply]; positivity

/-- Quantitative $N^{-m}$ approximation error constant on `euclidBox a b`, strictly positive
for `0 ≤ M` and independent of `N` and `f`. -/
def bsplineTaylorApproxErrorBound (d m p : ℕ) (a b : Fin d → ℝ) (M : ℝ) : ℝ :=
  (1 + ((p : ℝ) + 2) ^ d * ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d * ((d : ℝ) * (p : ℝ)) ^ m) *
    (1 + ∑ i : Fin d, |b i - a i|) ^ m * (M + 1)

/-- Definitional identity for `bsplineTaylorApproxErrorBound`. -/
theorem bsplineTaylorApproxErrorBound_def (d m p : ℕ) (a b : Fin d → ℝ) (M : ℝ) :
    bsplineTaylorApproxErrorBound d m p a b M = (1 + ((p : ℝ) + 2) ^ d *
      ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d * ((d : ℝ) * (p : ℝ)) ^ m) *
      (1 + ∑ i : Fin d, |b i - a i|) ^ m * (M + 1) := by rfl

/-- Pointwise evaluation identity for `bsplineTaylorApproxErrorBound`. -/
@[simp, grind =] theorem bsplineTaylorApproxErrorBound_apply (d m p : ℕ) (a b : Fin d → ℝ)
    (M : ℝ) : bsplineTaylorApproxErrorBound d m p a b M = (1 + ((p : ℝ) + 2) ^ d *
      ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d * ((d : ℝ) * (p : ℝ)) ^ m) *
      (1 + ∑ i : Fin d, |b i - a i|) ^ m * (M + 1) :=
  bsplineTaylorApproxErrorBound_def d m p a b M

/-- Positivity of `bsplineTaylorApproxErrorBound` whenever `0 ≤ M`. -/
theorem bsplineTaylorApproxErrorBound_pos (d m p : ℕ) (a b : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 < bsplineTaylorApproxErrorBound d m p a b M := by
  rw [bsplineTaylorApproxErrorBound_apply]; positivity

/-- **Sparse $\sigma_p$-MLP $W^{m,\infty}$ Sobolev-ball approximation (a.e. form)**:
for $m + 1 \le p$, $d, m, N \ge 1$, $M \ge 0$, and $f \in W^{m,\infty}_M(\prod_i [a_i, b_i])$,
there exists $g$ in `maskedReluPowEuclidClass` with grid resolution $N$ satisfying
$g \in W^{m,\infty}_{C_{\mathrm{sob}}}(\prod_i [a_i, b_i])$ uniformly in $N$ and
$|f(x) - g(x)| \le C_{\mathrm{err}} N^{-m}$ a.e. -/
theorem exists_maskedReluPowEuclid_memSobolevBall_approx {p d m N : ℕ}
    (hmp : m + 1 ≤ p) (hd : 1 ≤ d) (hm : 1 ≤ m) (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemSobolevBall m M (euclidBox a b) f) :
    ∃ g ∈ maskedReluPowEuclidClass p d (bsplineTaylorActiveCount p d m N)
        (bsplineTaylorTemplate p d m N) (bsplineTaylorTemplate_inDim p d m N)
        (bsplineTaylorTemplate_outDim p d m N) (bsplineTaylorSlot p d m N),
      MemSobolevBall m (bsplineTaylorSieveBound d m p a b M) (euclidBox a b) g ∧
      ∀ᵐ x ∂(volume.restrict (euclidBox a b)),
        |f x - g x| ≤ bsplineTaylorApproxErrorBound d m p a b M / (N : ℝ) ^ m := by
  let η : ℝ := 1 / (4 * (N : ℝ) ^ m); have hη0 : 0 < η := by positivity
  have hNm1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hN)
  obtain ⟨f_η, hfη_cd, hfη_deriv, hfη_ae⟩ := exists_contDiff_approx_memSobolevBall hd hm hM hab hf
    hη0 (div_le_div_of_nonneg_left zero_le_one zero_lt_four (by linarith))
  let B := euclidBox a b; let U := openEuclidBox a b; let x₀ : E d := WithLp.toLp 2 a
  let span : ℝ := 1 + ∑ i : Fin d, |b i - a i|
  let fromUnit : E d → E d := fun t ↦ x₀ + WithLp.toLp 2 fun i ↦ (b i - a i) * t.ofLp i
  let toUnit : E d → E d := fun x ↦ WithLp.toLp 2 fun i ↦ (x.ofLp i - a i) / (b i - a i)
  have hfrom_mem : ∀ t ∈ unitCube d, fromUnit t ∈ B := fun t ht i ↦ by
    have hti : (0 : ℝ) ≤ t.ofLp i ∧ t.ofLp i ≤ 1 := ht i
    exact ⟨by change a i ≤ a i + (b i - a i) * t.ofLp i; nlinarith [hab i, hti.1],
      by change a i + (b i - a i) * t.ofLp i ≤ b i; nlinarith [hab i, hti.2]⟩
  have hto_mem : ∀ x ∈ B, toUnit x ∈ unitCube d := fun x hx i ↦ ⟨div_nonneg
    (sub_nonneg.mpr (hx i).1) (sub_pos.mpr (hab i)).le,
    div_le_one_of_le₀ (sub_le_sub_right (hx i).2 _) (sub_pos.mpr (hab i)).le⟩
  have hto_open : ∀ x ∈ U, toUnit x ∈ openEuclidBox 0 1 := fun x hx i ↦ ⟨div_pos
    (sub_pos.mpr (hx i).1) (sub_pos.mpr (hab i)),
    (div_lt_one (sub_pos.mpr (hab i))).mpr (sub_lt_sub_right (hx i).2 _)⟩
  let h : E d → ℝ := fun t ↦ f_η (fromUnit t)
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h :=
    hfη_cd.comp (contDiff_const.add (diagAffineCLM (fun i ↦ b i - a i)).contDiff)
  have hbnd_h : ∀ t ∈ unitCube d, ∀ α : Fin d → ℕ, ∑ i, α i ≤ m →
      |euclidMultiIndexDeriv α h t| ≤ span ^ m * M := fun t ht α hα ↦ by
    rw [euclidMultiIndexDeriv_comp_diagAffine (fun i ↦ b i - a i) x₀ (∑ i, α i) α rfl
      (contDiff_infty.mp hfη_cd _) t, abs_mul, Finset.abs_prod]
    exact mul_le_mul (prod_abs_pow_le_one_add_sum_pow _ hα)
      (hfη_deriv _ (hfrom_mem t ht) α hα) (abs_nonneg _) (by positivity)
  obtain ⟨g, hg_mem, hg_eq⟩ := exists_maskedReluPowEuclid_eq_bsplineTaylorSum (by omega : 2 ≤ p)
    hd hm hN a b hab (fun k η' ↦ taylorMonomCoeff h (bsplineCenter k) η')
  let Q := bsplineTaylorPolySum p d m N h
  have hg_poly : ∀ x ∈ B, g x = Q (toUnit x) := fun x hx ↦ (hg_eq x hx).trans
    (Finset.sum_congr rfl fun k _ ↦ by
      simp only [bsplineTensor]; congr 1
      exact (taylorMultiPoly_eq_monomial_sum h (bsplineCenter k) (toUnit x)).symm)
  have hg_cd : ContDiff ℝ m g := by
    rw [maskedReluPowEuclidClass_def] at hg_mem; obtain ⟨θ, rfl⟩ := hg_mem
    exact ANN.contDiff_realizeEuclidScalar_reluPow _ hmp _ _
  have hg_deriv_open : ∀ x ∈ U, ∀ α : Fin d → ℕ, ∑ i, α i ≤ m →
      |euclidMultiIndexDeriv α g x| ≤ bsplineTaylorSieveBound d m p a b M := fun x hx α hα ↦ by
    rw [euclidMultiIndexDeriv_congr_of_eqOn α (openEuclidBox_isOpen a b)
      (fun y hy ↦ hg_poly y (openEuclidBox_subset_euclidBox a b hy)) hx]
    let y₀ : E d := WithLp.toLp 2 fun i ↦ -(a i) / (b i - a i)
    have hpoly_cd : ContDiff ℝ (∑ i, α i : ℕ) Q := (ContDiff.sum fun k _ ↦ (contDiff_bsplineTensor
      hmp k).mul (contDiff_infty.mp (contDiff_taylorMultiPoly h (bsplineCenter k)) _)).of_le
      (by exact_mod_cast hα)
    have hto_aff (y : E d) : toUnit y = y₀ + WithLp.toLp 2 fun i ↦ (b i - a i)⁻¹ * y.ofLp i := by
      ext i; change (y.ofLp i - a i) / (b i - a i) = -(a i) / (b i - a i) + _ * y.ofLp i; ring
    rw [show (fun y ↦ Q (toUnit y)) = fun y ↦ Q (y₀ + WithLp.toLp 2 fun i ↦ (b i - a i)⁻¹ *
          y.ofLp i) from funext fun y ↦ congrArg _ (hto_aff y),
      euclidMultiIndexDeriv_comp_diagAffine (fun i ↦ (b i - a i)⁻¹) y₀ (∑ i, α i) α rfl
        hpoly_cd x, ← hto_aff x, abs_mul, Finset.abs_prod]
    refine (mul_le_mul (by
        simpa only [abs_inv] using prod_abs_pow_le_one_add_sum_pow (fun i ↦ (b i - a i)⁻¹) hα)
      (abs_euclidMultiIndexDeriv_bsplineTaylorPolySum_le hd hm hmp hN (contDiff_infty.mp hh_cd m)
        (by positivity) hbnd_h (hto_open x hx) hα) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [bsplineTaylorSieveBound_apply, mul_pow (1 + ∑ i : Fin d, |b i - a i|⁻¹) span]; ring
  refine ⟨g, hg_mem, memSobolevBall_of_contDiffOn (bsplineTaylorSieveBound_nonneg d m p a b hM)
    hg_cd.continuous.aestronglyMeasurable (by
      rw [← volume_restrict_openEuclidBox_eq, ae_restrict_iff' (measurableSet_openEuclidBox a b)]
      exact Eventually.of_forall fun x hx ↦ by simpa using hg_deriv_open x hx 0 (by simp))
    hg_cd.contDiffOn (by rw [interior_euclidBox]; exact hg_deriv_open), ?_⟩
  filter_upwards [hfη_ae, ae_restrict_mem (measurableSet_euclidBox a b)] with x hx_ae hx_box
  have hsum_le : ∑ i : Fin d, (b i - a i) ≤ span ^ m := ((Finset.sum_le_sum fun i _ ↦
      le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (by omega))
  have h1 : |f x - f_η x| ≤ span ^ m * (M + 1) / (N : ℝ) ^ m := by
    rw [abs_sub_comm]
    exact hx_ae.trans ((mul_le_mul (mul_le_mul hsum_le (by linarith : M ≤ M + 1) hM
      (by positivity)) (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by linarith : (N : ℝ) ^ m ≤ 4 * (N : ℝ) ^ m)) hη0.le (by positivity)).trans_eq (by ring))
  have h2 : |f_η x - g x| ≤ ((p : ℝ) + 2) ^ d * ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d *
      ((d : ℝ) * (p : ℝ)) ^ m * span ^ m * (M + 1) / (N : ℝ) ^ m := by
    rw [hg_poly x hx_box, show f_η x = h (toUnit x) from congrArg f_η (by
      ext i; change x.ofLp i = a i + (b i - a i) * ((x.ofLp i - a i) / (b i - a i))
      field_simp [(sub_pos.mpr (hab i)).ne']; ring)]
    exact (abs_sub_bsplineTaylorPolySum_le hm hmp hN (contDiff_infty.mp hh_cd m) (by positivity)
      hbnd_h (hto_mem x hx_box)).trans (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) (by positivity))
      (by positivity)).trans_eq (by ring)) (by positivity))
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq
    (by rw [bsplineTaylorApproxErrorBound_apply]; dsimp only [span]; ring))

/-- **Sparse $\sigma_p$-MLP $W^{m,\infty}$ Sobolev-ball approximation (continuous form)**:
when $f$ is continuous on $\prod_{i=1}^d [a_i, b_i]$, the a.e. bound holds pointwise
everywhere. -/
theorem exists_maskedReluPowEuclid_memSobolevBall_approx_of_continuousOn {p d m N : ℕ}
    (hmp : m + 1 ≤ p) (hd : 1 ≤ d) (hm : 1 ≤ m) (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f (euclidBox a b)) (hf : MemSobolevBall m M (euclidBox a b) f) :
    ∃ g ∈ maskedReluPowEuclidClass p d (bsplineTaylorActiveCount p d m N)
        (bsplineTaylorTemplate p d m N) (bsplineTaylorTemplate_inDim p d m N)
        (bsplineTaylorTemplate_outDim p d m N) (bsplineTaylorSlot p d m N),
      MemSobolevBall m (bsplineTaylorSieveBound d m p a b M) (euclidBox a b) g ∧
      ∀ x ∈ euclidBox a b,
        |f x - g x| ≤ bsplineTaylorApproxErrorBound d m p a b M / (N : ℝ) ^ m := by
  obtain ⟨g, hg_mem, hg_sob, hae⟩ :=
    exists_maskedReluPowEuclid_memSobolevBall_approx hmp hd hm hN hM hab hf
  have hg_cont : Continuous g := by
    rw [maskedReluPowEuclidClass_def] at hg_mem; obtain ⟨θ, rfl⟩ := hg_mem
    exact (ANN.contDiff_realizeEuclidScalar_reluPow _ hmp _ _).continuous
  refine ⟨g, hg_mem, hg_sob, fun x hx ↦ ?_⟩; by_contra hgt; push Not at hgt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hf_cont.sub hg_cont.continuousOn) x hx).abs (Ioi_mem_nhds hgt))
  obtain ⟨y, hy_open, _⟩ := Metric.mem_closure_iff.mp ((closure_openEuclidBox hab).symm ▸ hx) ε hε
  have hU_sub : openEuclidBox a b ∩ ball x ε ⊆ euclidBox a b :=
    inter_subset_left.trans (openEuclidBox_subset_euclidBox a b)
  refine ((openEuclidBox_isOpen a b).inter isOpen_ball).measure_pos volume
    ⟨y, hy_open, by rwa [mem_ball, dist_comm]⟩ |>.ne' ?_
  rw [← Set.inter_eq_left.mpr hU_sub, ← Measure.restrict_apply' (measurableSet_euclidBox a b)]
  exact measure_mono_null (fun z (hz : z ∈ openEuclidBox a b ∩ ball x ε) ↦
    not_le.mpr (hball ⟨hz.2, hU_sub hz⟩)) (ae_iff.mp hae)

/-- Concrete 1D unit-interval instantiation (`d = 1`, `m = 1`, `p = 2`, `M = 1`,
`f(x) = x₀`) verifying non-vacuity of `exists_maskedReluPowEuclid_memSobolevBall_approx`. -/
theorem exists_maskedReluPowEuclid_memSobolevBall_approx_unit {N : ℕ} (hN : 1 ≤ N) :
    ∃ g ∈ maskedReluPowEuclidClass 2 1 (bsplineTaylorActiveCount 2 1 1 N)
        (bsplineTaylorTemplate 2 1 1 N) (bsplineTaylorTemplate_inDim 2 1 1 N)
        (bsplineTaylorTemplate_outDim 2 1 1 N) (bsplineTaylorSlot 2 1 1 N),
      MemSobolevBall 1 (bsplineTaylorSieveBound 1 1 2 0 (fun _ ↦ 1) 1)
        (euclidBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)) g ∧
      ∀ x ∈ euclidBox (0 : Fin 1 → ℝ) (fun _ ↦ 1),
        |(x.ofLp 0) - g x| ≤
          bsplineTaylorApproxErrorBound 1 1 2 0 (fun _ ↦ 1) 1 / (N : ℝ) ^ 1 := by
  let L : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf_cd : ContDiff ℝ 1 (L : E 1 → ℝ) := L.contDiff
  refine exists_maskedReluPowEuclid_memSobolevBall_approx_of_continuousOn le_rfl le_rfl le_rfl hN
    zero_le_one (fun _ ↦ zero_lt_one) hf_cd.continuous.continuousOn
    (memSobolevBall_of_contDiff zero_le_one (measurableSet_euclidBox 0 _) hf_cd fun x hx α hα ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hα : α 0 ≤ 1) with h0 | h1
      · obtain rfl : α = 0 := by ext i; fin_cases i; exact h0
        rw [euclidMultiIndexDeriv_zero, abs_le]; have h0x : 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 := hx 0
        exact ⟨by change -1 ≤ x.ofLp 0; linarith [h0x.1], h0x.2⟩
      · obtain rfl : α = Pi.single 0 1 := by ext i; fin_cases i; exact h1
        change |euclidMultiIndexDeriv (Pi.single 0 1) L x| ≤ 1
        rw [euclidMultiIndexDeriv_piSingle 0 hf_cd, euclidCoordDeriv_apply, L.fderiv]
        change |(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0| ≤ 1; simp)
end SobolevApprox

end NeuralNetwork

end
