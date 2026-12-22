module

public import PaperLib.Probability.SingularSPDE.RoughCoarsening

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Multivariate Derivative Symmetry and $\mathrm{Lip}(\gamma)$ Product Regularity

Under standard Lean axioms, multivariate calculus infrastructure supporting the truncated
Taylor-form approximation
in Lyons's Universal Limit Theorem:

- Reduction of `IsLipGamma γ M` for arbitrary $1 \le p < \gamma$ to $\gamma' = \min(\gamma,
  \lfloor p \rfloor + 1)$ with `lipGammaOrder γ' = ⌊p⌋₊`, and coordinate extraction for the
  augmented vector-field matrix `vfMat V` along `augPath x y`.
- Total permutation symmetry of `iteratedFDeriv ℝ k f x` for `ContDiff ℝ k f`, fixed-argument
  derivative shift `iteratedFDeriv_eval_const`, and binomial expansion
  `iteratedFDeriv_add_self_eq_sum`.
- `IsSmoothHolder r α C g` (bounded $C^r$ with $\alpha$-Hölder $D^r g$) and its closure under
  finite products `IsSmoothHolder.fin_prod`.

## Main declarations

- `ProbabilityTheory.isLipGamma_reduce_floor`, `ProbabilityTheory.augPath`,
  `ProbabilityTheory.vfMat`, `ProbabilityTheory.isLipGamma_vfMat`,
  `ProbabilityTheory.deriv_augPath`.
- `ProbabilityTheory.iteratedFDeriv_comp_perm`, `ProbabilityTheory.iteratedFDeriv_eval_const`,
  `ProbabilityTheory.iteratedFDeriv_add_self_eq_sum`.
- `ProbabilityTheory.IsSmoothHolder`, `ProbabilityTheory.isSmoothHolder_of_isLipGamma`,
  `ProbabilityTheory.IsSmoothHolder.fin_prod`.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology Nat

namespace ProbabilityTheory

/-! ### Reduction of `IsLipGamma` and augmented vector-field matrix -/

section LipGammaReduction

theorem isLipGamma_mono_M {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ M M' : ℝ} {f : E → F}
    (hf : IsLipGamma γ M f) (hM : M ≤ M') : IsLipGamma γ M' f := by
  refine ⟨hf.1, hf.2.1.trans hM, hf.2.2.1, fun j hj x ↦ (hf.2.2.2.1 j hj x).trans hM,
    fun x y ↦ (hf.2.2.2.2 x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (norm_nonneg _) _)

/-- For $1 \le p < \gamma$ and $N = \lfloor p \rfloor$, setting $\gamma' = \min(\gamma, N + 1)$
yields $p < \gamma' \le N + 1$, `lipGammaOrder γ' = N`, and `IsLipGamma γ' M f` whenever
`IsLipGamma γ M f`. -/
theorem isLipGamma_reduce_floor {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p γ M : ℝ} {f : E → F}
    (hp : 1 ≤ p) (hγ : p < γ) (hf : IsLipGamma γ M f) :
    let N := ⌊p⌋₊
    let γ' := min γ ((N : ℝ) + 1)
    p < γ' ∧ γ' ≤ (N : ℝ) + 1 ∧ lipGammaOrder γ' = N ∧ IsLipGamma γ' M f := by
  dsimp only
  set N := ⌊p⌋₊
  set γ' := min γ ((N : ℝ) + 1)
  have hp_lt : p < (N : ℝ) + 1 := Nat.lt_floor_add_one p
  have hN_le : (N : ℝ) ≤ p := Nat.floor_le (zero_le_one.trans hp)
  have hpγ' : p < γ' := lt_min hγ hp_lt
  have hγ'_le : γ' ≤ (N : ℝ) + 1 := min_le_right _ _
  have hγ'_pos : 0 < γ' := (zero_lt_one.trans_le hp).trans hpγ'
  have hord' : lipGammaOrder γ' = N := by
    rw [lipGammaOrder_def]
    have hceil_eq : ⌈γ'⌉₊ = N + 1 := by
      refine le_antisymm ?_ ?_
      · exact Nat.ceil_le.mpr (by exact_mod_cast hγ'_le)
      · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (hN_le.trans_lt hpγ'))
    omega
  refine ⟨hpγ', hγ'_le, hord', ?_⟩
  by_cases hle : γ ≤ (N : ℝ) + 1
  · have hγ'_eq : γ' = γ := min_eq_left hle
    rwa [hγ'_eq]
  · push Not at hle
    have hγ'_eq : γ' = (N : ℝ) + 1 := min_eq_right hle.le
    have hN1_le_ord : N + 1 ≤ lipGammaOrder γ := by
      rw [lipGammaOrder_def]
      have hceil_ge : N + 2 ≤ ⌈γ⌉₊ :=
        Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hle))
      omega
    have hCD : ContDiff ℝ (N + 1 : ℕ) f :=
      hf.2.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hN1_le_ord))
    refine ⟨hγ'_pos, hf.2.1, ?_, ?_, ?_⟩
    · rw [hord']
      exact hCD.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ N)))
    · intro j hj x
      rw [hord'] at hj
      exact hf.2.2.2.1 j (hj.trans (Nat.le_succ N |>.trans hN1_le_ord)) x
    · intro x y
      rw [hord', hγ'_eq, add_sub_cancel_left, Real.rpow_one]
      have hdiff : ∀ z ∈ (Set.univ : Set E),
          DifferentiableAt ℝ (iteratedFDeriv ℝ N f) z := fun z _ ↦
        hCD.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self N)
      have hbd : ∀ z ∈ (Set.univ : Set E),
          ‖fderiv ℝ (iteratedFDeriv ℝ N f) z‖ ≤ M := fun z _ ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact hf.2.2.2.1 (N + 1) hN1_le_ord z
      simpa only [norm_sub_rev] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (Set.mem_univ y) (Set.mem_univ x)

/-- Composing a `Lip(γ)` map on the left with a continuous linear map of norm $\le 1$ preserves
`IsLipGamma γ M`. -/
theorem isLipGamma_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ M : ℝ} {f : E → F} (hf : IsLipGamma γ M f) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) :
    IsLipGamma γ M (fun x ↦ L (f x)) := by
  refine ⟨hf.1, hf.2.1, L.contDiff.comp hf.2.2.1, fun j hj x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := L.norm_iteratedFDeriv_comp_left (f := f) (n := j) (x := x)
      ((hf.2.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hj))).contDiffAt) le_rfl
    calc ‖iteratedFDeriv ℝ j (L ∘ f) x‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ := h1
      _ ≤ 1 * M := mul_le_mul hL (hf.2.2.2.1 j hj x) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  · have hcomp : ∀ z, iteratedFDeriv ℝ (lipGammaOrder γ) (L ∘ f) z =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ (lipGammaOrder γ) f z) := fun z ↦
      L.iteratedFDeriv_comp_left hf.2.2.1.contDiffAt le_rfl
    rw [show (fun x ↦ L (f x)) = L ∘ f from rfl, hcomp x, hcomp y]
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg hf.2.1 (Real.rpow_nonneg (norm_nonneg _) _)) fun m ↦ ?_
    have heq : (L.compContinuousMultilinearMap (iteratedFDeriv ℝ (lipGammaOrder γ) f x) -
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ (lipGammaOrder γ) f y)) m =
        L ((iteratedFDeriv ℝ (lipGammaOrder γ) f x -
            iteratedFDeriv ℝ (lipGammaOrder γ) f y) m) := by
      simp [map_sub]
    rw [heq]
    calc ‖L ((iteratedFDeriv ℝ (lipGammaOrder γ) f x -
              iteratedFDeriv ℝ (lipGammaOrder γ) f y) m)‖
        ≤ ‖L‖ * ‖(iteratedFDeriv ℝ (lipGammaOrder γ) f x -
              iteratedFDeriv ℝ (lipGammaOrder γ) f y) m‖ := L.le_opNorm _
      _ ≤ 1 * (‖iteratedFDeriv ℝ (lipGammaOrder γ) f x -
              iteratedFDeriv ℝ (lipGammaOrder γ) f y‖ * ∏ i, ‖m i‖) :=
          mul_le_mul hL (ContinuousMultilinearMap.le_opNorm _ m) (norm_nonneg _) zero_le_one
      _ = ‖iteratedFDeriv ℝ (lipGammaOrder γ) f x -
              iteratedFDeriv ℝ (lipGammaOrder γ) f y‖ * ∏ i, ‖m i‖ := one_mul _
      _ ≤ M * ‖x - y‖ ^ (γ - (lipGammaOrder γ : ℝ)) * ∏ i, ‖m i‖ :=
          mul_le_mul_of_nonneg_right (hf.2.2.2.2 x y)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Augmented path $z(t) = (x(t), y(t)) \in \mathbb{R}^{d + e}$. -/
def augPath {d e : ℕ} (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) :
    ℝ → Fin (d + e) → ℝ :=
  fun t α ↦ if h : α.val < d then x t ⟨α.val, h⟩ else y t ⟨α.val - d, by omega⟩

@[simp]
lemma augPath_apply_lt {d e : ℕ} (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (t : ℝ)
    {α : Fin (d + e)} (h : α.val < d) :
    augPath x y t α = x t ⟨α.val, h⟩ := by
  simp only [augPath, h, ↓reduceDIte]

@[simp]
lemma augPath_apply_ge {d e : ℕ} (x : ℝ → Fin d → ℝ) (y : ℝ → Fin e → ℝ) (t : ℝ)
    {α : Fin (d + e)} (h : ¬ α.val < d) :
    augPath x y t α = y t ⟨α.val - d, by omega⟩ := by
  simp only [augPath, h, ↓reduceDIte]

theorem contDiff_augPath {d e : ℕ} {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) :
    ContDiff ℝ 1 (augPath x y) := by
  rw [contDiff_pi]
  intro α
  by_cases h : α.val < d
  · have heq : (fun t ↦ augPath x y t α) = fun t ↦ x t ⟨α.val, h⟩ :=
      funext fun t ↦ augPath_apply_lt x y t h
    rw [heq]; exact (contDiff_pi.mp hx) ⟨α.val, h⟩
  · have heq : (fun t ↦ augPath x y t α) = fun t ↦ y t ⟨α.val - d, by omega⟩ :=
      funext fun t ↦ augPath_apply_ge x y t h
    rw [heq]; exact (contDiff_pi.mp hy) ⟨α.val - d, by omega⟩

/-- Augmented scalar vector-field matrix $F(\alpha, \beta)(y)$ for $\mathrm{d}z_\alpha =
\sum_\beta F(\alpha, \beta)(y)\,\mathrm{d}x_\beta$. -/
def vfMat {d e : ℕ} (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ))
    (α : Fin (d + e)) (β : Fin d) : (Fin e → ℝ) → ℝ :=
  if h : α.val < d then
    fun _ ↦ if α.val = β.val then 1 else 0
  else
    fun y ↦ V y (Pi.single β (1 : ℝ)) ⟨α.val - d, by omega⟩

theorem isLipGamma_vfMat {d e : ℕ} {γ M : ℝ}
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)}
    (hV : IsLipGamma γ M V) (α : Fin (d + e)) (β : Fin d) :
    IsLipGamma γ (max 1 M) (vfMat V α β) := by
  dsimp only [vfMat]
  split_ifs with h h2
  · exact isLipGamma_const hV.1 (1 : ℝ) (by simp)
  · exact isLipGamma_const hV.1 (0 : ℝ) (by simp)
  · let L : ((Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) ⟨α.val - d, by omega⟩).comp
        (ContinuousLinearMap.apply ℝ (Fin e → ℝ) (Pi.single β (1 : ℝ)))
    have hL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun T ↦ ?_
      rw [one_mul]
      have h1 : ‖L T‖ = ‖T (Pi.single β (1 : ℝ)) ⟨α.val - d, by omega⟩‖ := rfl
      rw [h1]
      have h2 := (norm_le_pi_norm (T (Pi.single β (1 : ℝ))) ⟨α.val - d, by omega⟩).trans
        (T.le_opNorm (Pi.single β (1 : ℝ)))
      have h3 : ‖(Pi.single β (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
        by_cases hj : j = β
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      exact h2.trans (mul_le_of_le_one_right (norm_nonneg T) h3)
    exact isLipGamma_comp_clm (isLipGamma_mono_M hV (le_max_right 1 M)) L hL

/-- Along a classical RDE solution `deriv y t = V (y t) (deriv x t)`, the augmented path satisfies
`deriv (augPath x y) t α = ∑ β, vfMat V α β (y t) * deriv x t β`. -/
theorem deriv_augPath {d e : ℕ} {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)}
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {t : ℝ} (hode : deriv y t = V (y t) (deriv x t)) (α : Fin (d + e)) :
    deriv (augPath x y) t α = ∑ β : Fin d, vfMat V α β (y t) * deriv x t β := by
  have hda : DifferentiableAt ℝ (augPath x y) t :=
    (contDiff_augPath hx hy).differentiable (by simp) t
  have hdx : DifferentiableAt ℝ x t := hx.differentiable (by simp) t
  have hdy : DifferentiableAt ℝ y t := hy.differentiable (by simp) t
  have hproj : deriv (augPath x y) t α = deriv (fun s ↦ augPath x y s α) t := by
    have := (ContinuousLinearMap.proj (R := ℝ) α).hasFDerivAt.comp_hasDerivAt t hda.hasDerivAt
    exact this.deriv.symm
  rw [hproj]
  by_cases h : α.val < d
  · have heq : (fun s ↦ augPath x y s α) = fun s ↦ x s ⟨α.val, h⟩ :=
      funext fun s ↦ augPath_apply_lt x y s h
    rw [heq]
    have hxproj : deriv (fun s ↦ x s ⟨α.val, h⟩) t = deriv x t ⟨α.val, h⟩ := by
      have := (ContinuousLinearMap.proj (R := ℝ) ⟨α.val, h⟩).hasFDerivAt.comp_hasDerivAt t
        hdx.hasDerivAt
      exact this.deriv
    rw [hxproj]
    rw [Finset.sum_eq_single ⟨α.val, h⟩]
    · simp [vfMat, h]
    · intro β _ hne
      have hne' : α.val ≠ β.val := fun heq' ↦ hne (Fin.ext heq'.symm)
      simp [vfMat, h, hne']
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · have heq : (fun s ↦ augPath x y s α) = fun s ↦ y s ⟨α.val - d, by omega⟩ :=
      funext fun s ↦ augPath_apply_ge x y s h
    rw [heq]
    have hyproj : deriv (fun s ↦ y s ⟨α.val - d, by omega⟩) t =
        deriv y t ⟨α.val - d, by omega⟩ := by
      have := (ContinuousLinearMap.proj (R :=
          ℝ) ⟨α.val - d, by omega⟩).hasFDerivAt.comp_hasDerivAt t
        hdy.hasDerivAt
      exact this.deriv
    rw [hyproj, hode]
    have hdecomp : deriv x t = ∑ β : Fin d, (deriv x t β) • Pi.single β (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [vfMat, h, ↓reduceDIte]

end LipGammaReduction

/-! ### Symmetry, derivative shift, and binomial expansion for `iteratedFDeriv` -/

section IteratedFDerivSymmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_iteratedFDeriv_apply_const {n : ℕ} {f : E → F}
    (hf : ContDiff ℝ (n + 1) f) (x v : E) (m : Fin n → E) :
    fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n f y m) x v =
      iteratedFDeriv ℝ (n + 1) f x (Fin.cons v m) := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    hf.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F m
  have h1 : fderiv ℝ (fun y ↦ ev (iteratedFDeriv ℝ n f y)) x =
      ev.comp (fderiv ℝ (iteratedFDeriv ℝ n f) x) :=
    (ev.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have h2 := congrArg (fun L : E →L[ℝ] F ↦ L v) h1
  dsimp only [ContinuousLinearMap.comp_apply, ev, ContinuousMultilinearMap.apply_apply] at h2
  rw [h2, iteratedFDeriv_succ_apply_left]
  rfl

theorem iteratedFDeriv_swap_zero_one {n : ℕ} {f : E → F}
    (hf : ContDiff ℝ (n + 2) f) (x u v : E) (m : Fin n → E) :
    iteratedFDeriv ℝ (n + 2) f x (Fin.cons u (Fin.cons v m)) =
      iteratedFDeriv ℝ (n + 2) f x (Fin.cons v (Fin.cons u m)) := by
  let g : E → F := fun y ↦ iteratedFDeriv ℝ n f y m
  have hfn : ContDiff ℝ 2 (iteratedFDeriv ℝ n f) :=
    hf.iteratedFDeriv_right (i := n) (m := 2) (by norm_cast; omega)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F m
  have hg : ContDiff ℝ 2 g := ev.contDiff.comp hfn
  have hsymm : fderiv ℝ (fderiv ℝ g) x u v = fderiv ℝ (fderiv ℝ g) x v u :=
    hg.contDiffAt.isSymmSndFDerivAt (by simp) u v
  have hstep : ∀ a b : E,
      fderiv ℝ (fderiv ℝ g) x a b =
        iteratedFDeriv ℝ (n + 2) f x (Fin.cons a (Fin.cons b m)) := fun a b ↦ by
    have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
    let evb : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F b
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ g y b) x a = fderiv ℝ (fderiv ℝ g) x a b := by
      have hcomp := (evb.hasFDerivAt.comp x hdg.hasFDerivAt).fderiv
      exact (congrArg (fun L : E →L[ℝ] F ↦ L a) hcomp)
    rw [← h1]
    have hfun : (fun y ↦ fderiv ℝ g y b) =
        fun y ↦ iteratedFDeriv ℝ (n + 1) f y (Fin.cons b m) := funext fun y ↦
      fderiv_iteratedFDeriv_apply_const
        (hf.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ _)))) y b m
    rw [hfun]
    exact fderiv_iteratedFDeriv_apply_const hf x a (Fin.cons b m)
  rw [← hstep u v, ← hstep v u, hsymm]

private theorem iteratedFDeriv_swap_adj :
    ∀ {k : ℕ} {f : E → F}, ContDiff ℝ k f → ∀ (x : E) (m : Fin k → E)
      (j : ℕ) (hj : j + 1 < k),
      iteratedFDeriv ℝ k f x (m ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) =
        iteratedFDeriv ℝ k f x m
  | 0, _, _, _, _, _, hj => by omega
  | 1, _, _, _, _, _, hj => by omega
  | n + 2, f, hf, x, m, 0, hj => by
      have h0eq : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
      have h1eq : (⟨0 + 1, hj⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := rfl
      have h1 : m ∘ Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) ⟨0 + 1, hj⟩ =
          Fin.cons (m ⟨1, by omega⟩) (Fin.cons (m 0) (fun r : Fin n ↦ m r.succ.succ)) := by
        rw [h0eq, h1eq]
        funext i
        refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ ?_) i') i
        · simp [Equiv.swap_apply_left]
        · simp [show (0 : Fin (n + 1)).succ = ⟨1, by omega⟩ from rfl, Equiv.swap_apply_right]
        · have hne1 : i''.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have hne2 : i''.succ.succ ≠ ⟨1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          change m (Equiv.swap (0 : Fin (n + 2)) ⟨1, by omega⟩ i''.succ.succ) = m i''.succ.succ
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have h2 : m =
          Fin.cons (m 0) (Fin.cons (m ⟨1, by omega⟩) (fun r : Fin n ↦ m r.succ.succ)) := by
        funext i
        refine Fin.cases (by simp) (fun i' ↦ Fin.cases (by simp) (fun i'' ↦ by simp) i') i
      conv_rhs => rw [h2]
      rw [h1]
      exact iteratedFDeriv_swap_zero_one hf x (m ⟨1, by omega⟩) (m 0) _
  | n + 2, f, hf, x, m, j + 1, hj => by
      have hfn1 : ContDiff ℝ (n + 1) f :=
        hf.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ _)))
      have hsw0 : Equiv.swap (⟨j + 1, by omega⟩ : Fin (n + 2)) ⟨j + 2, hj⟩ 0 = 0 := by
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
          (intro h; have := congrArg Fin.val h; simp at this)
      have hsw_tail : ∀ r : Fin (n + 1),
          (m ∘ Equiv.swap (⟨j + 1, by omega⟩ : Fin (n + 2)) ⟨j + 2, hj⟩) r.succ =
            ((m ∘ Fin.succ) ∘ Equiv.swap (⟨j, by omega⟩ : Fin (n + 1)) ⟨j + 1, by omega⟩) r := by
        intro r
        dsimp only [Function.comp_apply]
        congr 1
        by_cases hr1 : r.val = j
        · have hr1' : r = ⟨j, by omega⟩ := Fin.ext hr1
          rw [hr1']
          have hsucc : (⟨j, by omega⟩ : Fin (n + 1)).succ = ⟨j + 1, by omega⟩ := rfl
          rw [hsucc, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
        · by_cases hr2 : r.val = j + 1
          · have hr2' : r = ⟨j + 1, by omega⟩ := Fin.ext hr2
            rw [hr2']
            have hsucc : (⟨j + 1, by omega⟩ : Fin (n + 1)).succ = ⟨j + 2, hj⟩ := rfl
            rw [hsucc, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
          · have hne1 : r ≠ ⟨j, by omega⟩ := fun h ↦ hr1 (congrArg Fin.val h)
            have hne2 : r ≠ ⟨j + 1, by omega⟩ := fun h ↦ hr2 (congrArg Fin.val h)
            have hne1' : r.succ ≠ ⟨j + 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            have hne2' : r.succ ≠ ⟨j + 2, hj⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1' hne2', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hconsL : m ∘ Equiv.swap (⟨j + 1, by omega⟩ : Fin (n + 2)) ⟨j + 2, hj⟩ =
          Fin.cons (m 0)
            ((m ∘ Fin.succ) ∘ Equiv.swap (⟨j, by omega⟩ : Fin (n + 1)) ⟨j + 1, by omega⟩) := by
        funext i
        refine Fin.cases ?_ (fun r ↦ ?_) i
        · simp [hsw0]
        · simpa using hsw_tail r
      have hconsR : m = Fin.cons (m 0) (m ∘ Fin.succ) := by
        funext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
      rw [hconsL]
      conv_rhs => rw [hconsR]
      rw [← fderiv_iteratedFDeriv_apply_const hf, ← fderiv_iteratedFDeriv_apply_const hf]
      have hfun : (fun y ↦ iteratedFDeriv ℝ (n + 1) f y
            ((m ∘ Fin.succ) ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩)) =
          fun y ↦ iteratedFDeriv ℝ (n + 1) f y (m ∘ Fin.succ) := funext fun y ↦
        iteratedFDeriv_swap_adj hfn1 y (m ∘ Fin.succ) j (Nat.lt_of_succ_lt_succ hj)
      rw [hfun]

private theorem iteratedFDeriv_swap_lt {k : ℕ} {f : E → F} (hf : ContDiff ℝ k f) (x : E) :
    ∀ (d : ℕ) (a b : Fin k), a.val < b.val → b.val - a.val = d → ∀ m : Fin k → E,
      iteratedFDeriv ℝ k f x (m ∘ Equiv.swap a b) = iteratedFDeriv ℝ k f x m
  | 0, a, b, hlt, hd, _ => by omega
  | 1, a, b, hlt, hd, m => by
      have ha1 : a.val + 1 < k := lt_of_le_of_lt (by omega : a.val + 1 ≤ b.val) b.isLt
      have hb : b = ⟨a.val + 1, ha1⟩ := Fin.ext (by dsimp only; omega)
      rw [hb]
      exact iteratedFDeriv_swap_adj hf x m a.val ha1
  | d + 2, a, b, hlt, hd, m => by
      have ha1 : a.val + 1 < k := lt_of_le_of_lt (by omega : a.val + 1 ≤ b.val) b.isLt
      let c : Fin k := ⟨a.val + 1, ha1⟩
      have hca : c ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp [c] at this; omega
      have hcb : c ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [c] at this; omega
      have hba : b ≠ a := fun h ↦ by have := congrArg Fin.val h; omega
      have hcomp : Equiv.swap a b =
          Equiv.swap a c * Equiv.swap c b * Equiv.swap a c := by
        ext i
        simp only [Equiv.Perm.mul_apply]
        by_cases hi1 : i = a
        · rw [hi1, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hba hcb.symm]
        · by_cases hi2 : i = b
          · rw [hi2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hba hcb.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hi3 : i = c
            · rw [hi3, Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hca.symm hba.symm, Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, Equiv.swap_apply_of_ne_of_ne hi1 hi3,
                Equiv.swap_apply_of_ne_of_ne hi3 hi2, Equiv.swap_apply_of_ne_of_ne hi1 hi3]
      have hmul_comp : ∀ (σ τ : Equiv.Perm (Fin k)) (g : Fin k → E),
          g ∘ ⇑(σ * τ) = (g ∘ ⇑σ) ∘ ⇑τ := fun _ _ _ ↦ rfl
      rw [hcomp, hmul_comp, hmul_comp]
      rw [iteratedFDeriv_swap_adj hf x _ a.val ha1,
        iteratedFDeriv_swap_lt hf x (d + 1) c b (by dsimp [c]; omega) (by dsimp [c]; omega),
        iteratedFDeriv_swap_adj hf x _ a.val ha1]

/-- **Total permutation symmetry of `iteratedFDeriv`**: for `ContDiff ℝ k f`, the $k$-th Fréchet
derivative is invariant under arbitrary permutations of its $k$ arguments. -/
theorem iteratedFDeriv_comp_perm {k : ℕ} {f : E → F} (hf : ContDiff ℝ k f) (x : E)
    (σ : Equiv.Perm (Fin k)) (m : Fin k → E) :
    iteratedFDeriv ℝ k f x (m ∘ σ) = iteratedFDeriv ℝ k f x m := by
  induction σ using Equiv.Perm.swap_induction_on generalizing m with
  | one => rfl
  | swap_mul τ a b hab ih =>
      have hswap : ∀ g : Fin k → E,
          iteratedFDeriv ℝ k f x (g ∘ Equiv.swap a b) = iteratedFDeriv ℝ k f x g := fun g ↦ by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact iteratedFDeriv_swap_lt hf x (b.val - a.val) a b hlt rfl g
        · rw [Equiv.swap_comm]
          exact iteratedFDeriv_swap_lt hf x (a.val - b.val) b a hgt rfl g
      change iteratedFDeriv ℝ k f x ((m ∘ ⇑(Equiv.swap a b)) ∘ ⇑τ) = iteratedFDeriv ℝ k f x m
      rw [ih (m ∘ ⇑(Equiv.swap a b)), hswap m]

/-- Differentiating $b$ times a fixed-argument evaluation of `iteratedFDeriv ℝ a f` yields
`iteratedFDeriv ℝ (b + a) f` evaluated on `Fin.append`. -/
theorem iteratedFDeriv_eval_const {a : ℕ} {f : E → F} (c : Fin a → E) :
    ∀ (b : ℕ), ContDiff ℝ (b + a) f → ∀ (y : E) (m : Fin b → E),
      iteratedFDeriv ℝ b (fun z ↦ iteratedFDeriv ℝ a f z c) y m =
        iteratedFDeriv ℝ (b + a) f y (Fin.append m c)
  | 0, _, y, m => by
      simp only [iteratedFDeriv_zero_apply]
      have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : Fin n₁ → E) (v : Fin n₂ → E),
          (∀ i : Fin n₁, u i = v ⟨i.val, h ▸ i.isLt⟩) →
          iteratedFDeriv ℝ n₁ f y u = iteratedFDeriv ℝ n₂ f y v := by
        rintro n₁ _ rfl u v h; congr 1; exact funext h
      refine hcast a (0 + a) (Nat.zero_add a).symm c (Fin.append m c) fun i ↦ ?_
      have harg : (⟨i.val, (Nat.zero_add a).symm ▸ i.isLt⟩ : Fin (0 + a)) = Fin.natAdd 0 i :=
        Fin.ext (by simp)
      rw [harg, Fin.append_right]
  | b + 1, hf, y, m => by
      have hba : ContDiff ℝ (b + a) f :=
        hf.of_le (by norm_cast; omega)
      have hcongr : (fun z ↦ iteratedFDeriv ℝ b (fun z' ↦ iteratedFDeriv ℝ a f z' c) z
            (Fin.tail m)) =
          fun z ↦ iteratedFDeriv ℝ (b + a) f z (Fin.append (Fin.tail m) c) :=
        funext fun z ↦ iteratedFDeriv_eval_const c b hba z (Fin.tail m)
      have hcd_sub : ContDiff ℝ (b + 1) (fun z ↦ iteratedFDeriv ℝ a f z c) := by
        let ev : ContinuousMultilinearMap ℝ (fun _ : Fin a ↦ E) F →L[ℝ] F :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin a ↦ E) F c
        exact ev.contDiff.comp (hf.iteratedFDeriv_right (i := a) (m := b + 1) (by norm_cast))
      have hm_eq : m = Fin.cons (m 0) (Fin.tail m) := (Fin.cons_self_tail m).symm
      conv_lhs => rw [hm_eq, ← fderiv_iteratedFDeriv_apply_const hcd_sub]
      rw [hcongr]
      have hf' : ContDiff ℝ (b + a + 1) f :=
        hf.of_le (by norm_cast; omega)
      rw [fderiv_iteratedFDeriv_apply_const hf']
      have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : Fin n₁ → E) (v : Fin n₂ → E),
          (∀ i : Fin n₁, u i = v ⟨i.val, h ▸ i.isLt⟩) →
          iteratedFDeriv ℝ n₁ f y u = iteratedFDeriv ℝ n₂ f y v := by
        rintro n₁ _ rfl u v h; congr 1; exact funext h
      refine hcast (b + a + 1) (b + 1 + a) (by omega) _ _ fun i ↦ ?_
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · rw [Fin.cons_zero, show (⟨(0 : Fin (b + a + 1)).val, _⟩ : Fin (b + 1 + a)) =
            Fin.castAdd a (0 : Fin (b + 1)) from Fin.ext rfl, Fin.append_left]
      · rw [Fin.cons_succ]
        by_cases hi : i'.val < b
        · have hL : i' = Fin.castAdd a ⟨i'.val, hi⟩ := Fin.ext rfl
          have hR : (⟨i'.succ.val, by omega⟩ : Fin (b + 1 + a)) =
              Fin.castAdd a ⟨i'.val + 1, by omega⟩ := Fin.ext rfl
          rw [hR, Fin.append_left]
          conv_lhs => rw [hL, Fin.append_left]
          rfl
        · have hL : i' = Fin.natAdd b ⟨i'.val - b, by omega⟩ := Fin.ext (by dsimp; omega)
          have hR : (⟨i'.succ.val, by omega⟩ : Fin (b + 1 + a)) =
              Fin.natAdd (b + 1) ⟨i'.val - b, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hR, Fin.append_right]
          conv_lhs => rw [hL, Fin.append_right]

/-- Evaluating `iteratedFDeriv ℝ r` on `z ↦ fderiv ℝ f z h` equals `iteratedFDeriv ℝ (r + 1) f`
with `h` prepended. -/
theorem iteratedFDeriv_fderiv_apply {r : ℕ} {f : E → F} (hf : ContDiff ℝ (r + 1) f)
    (h y : E) (m : Fin r → E) :
    iteratedFDeriv ℝ r (fun z ↦ fderiv ℝ f z h) y m =
      iteratedFDeriv ℝ (r + 1) f y (Fin.cons h m) := by
  have heq : (fun z ↦ fderiv ℝ f z h) =
      fun z ↦ iteratedFDeriv ℝ 1 f z (fun _ ↦ h) := funext fun z ↦ by
    simp [iteratedFDeriv_one_apply]
  rw [heq, iteratedFDeriv_eval_const (fun _ : Fin 1 ↦ h) r hf y m]
  let σ : Equiv.Perm (Fin (r + 1)) := Fin.cycleRange (Fin.last r)
  have hcomp : Fin.append m (fun _ : Fin 1 ↦ h) = (Fin.cons h m) ∘ σ := by
    funext i
    by_cases hi : i.val < r
    · let i' : Fin r := ⟨i.val, hi⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      have hlt : i < Fin.last r := hi_eq ▸ Fin.castSucc_lt_last i'
      have hσ : σ i = i'.succ := by
        dsimp only [σ]
        rw [Fin.cycleRange_of_lt hlt]
        exact Fin.ext (by rw [Fin.val_add_one_of_lt hlt]; rfl)
      rw [Function.comp_apply, hσ, Fin.cons_succ, hi_eq,
        show i'.castSucc = Fin.castAdd 1 i' from Fin.ext rfl, Fin.append_left]
    · have hi_eq : i = Fin.last r := Fin.ext (by have := i.isLt; simp; omega)
      subst hi_eq
      have hσ : σ (Fin.last r) = 0 := Fin.cycleRange_self (Fin.last r)
      have hlast : Fin.last r = Fin.natAdd r (0 : Fin 1) := Fin.ext (by simp)
      rw [Function.comp_apply, hσ, Fin.cons_zero, hlast, Fin.append_right]
  rw [hcomp, iteratedFDeriv_comp_perm hf y σ (Fin.cons h m)]

/-- Binomial expansion of $\frac{1}{k!} D^k f(y)(v + w, \dots, v + w)$ for `ContDiff ℝ k f`. -/
theorem iteratedFDeriv_add_self_eq_sum {f : E → ℝ} :
    ∀ (k : ℕ), ContDiff ℝ k f → ∀ (y v w : E),
      ((k ! : ℝ)⁻¹) * iteratedFDeriv ℝ k f y (fun _ ↦ v + w) =
        ∑ a ∈ Finset.range (k + 1),
          ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) *
            iteratedFDeriv ℝ k f y (fun i : Fin k ↦ if i.val < a then v else w)
  | 0, _, y, v, w => by simp
  | k + 1, hf, y, v, w => by
      have hfk : ContDiff ℝ k f :=
        hf.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ k)))
      have hgv : ContDiff ℝ k (fun z ↦ fderiv ℝ f z v) := by
        let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
        exact ev.contDiff.comp (hf.fderiv_right (m := k) (by norm_cast))
      have hgw : ContDiff ℝ k (fun z ↦ fderiv ℝ f z w) := by
        let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
        exact ev.contDiff.comp (hf.fderiv_right (m := k) (by norm_cast))
      have hsplit : iteratedFDeriv ℝ (k + 1) f y (fun _ ↦ v + w) =
          iteratedFDeriv ℝ (k + 1) f y (Fin.cons v (fun _ ↦ v + w)) +
          iteratedFDeriv ℝ (k + 1) f y (Fin.cons w (fun _ ↦ v + w)) := by
        have hcons : (fun _ : Fin (k + 1) ↦ v + w) =
            Function.update (fun _ : Fin (k + 1) ↦ v + w) 0 (v + w) := by
          funext i; by_cases hi : i = 0 <;> simp [hi]
        rw [hcons, ContinuousMultilinearMap.map_update_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · congr 1; funext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
        · congr 1; funext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
      rw [← iteratedFDeriv_fderiv_apply hf v y (fun _ ↦ v + w),
          ← iteratedFDeriv_fderiv_apply hf w y (fun _ ↦ v + w)] at hsplit
      have hihv := iteratedFDeriv_add_self_eq_sum k hgv y v w
      have hihw := iteratedFDeriv_add_self_eq_sum k hgw y v w
      have hk1_ne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hsum_v : ((k ! : ℝ)⁻¹) * iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ f z v) y (fun _ ↦ v + w) =
          ∑ a ∈ Finset.range (k + 1),
            ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) *
              iteratedFDeriv ℝ (k + 1) f y
                (fun i : Fin (k + 1) ↦ if i.val < a + 1 then v else w) := by
        rw [hihv]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [iteratedFDeriv_fderiv_apply hf v y]
        congr 2; funext i
        refine Fin.cases (by simp) (fun i' ↦ by simp) i
      have hsum_w : ((k ! : ℝ)⁻¹) * iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ f z w) y (fun _ ↦ v + w) =
          ∑ a ∈ Finset.range (k + 1),
            ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) *
              iteratedFDeriv ℝ (k + 1) f y
                (fun i : Fin (k + 1) ↦ if i.val < a then v else w) := by
        rw [hihw]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [iteratedFDeriv_fderiv_apply hf w y]
        congr 1
        let σ : Equiv.Perm (Fin (k + 1)) := (Fin.cycleRange (Fin.last k)).symm
        have hperm : Fin.cons w (fun i : Fin k ↦ if i.val < a then v else w) =
            (fun i : Fin (k + 1) ↦ if i.val < a then v else w) ∘ σ := by
          funext i
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · have hσ0 : σ 0 = Fin.last k := by
              dsimp only [σ]
              exact (Equiv.symm_apply_eq _).mpr (Fin.cycleRange_self (Fin.last k)).symm
            rw [Function.comp_apply, hσ0, Fin.cons_zero]
            have ha_le : ¬ k < a := by
              have := Finset.mem_range.mp ha; omega
            simp [ha_le]
          · have hσs : σ i'.succ = i'.castSucc := by
              dsimp only [σ]
              refine (Equiv.symm_apply_eq _).mpr ?_
              rw [Fin.cycleRange_of_lt (Fin.castSucc_lt_last i')]
              exact Fin.ext (by rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i')]; rfl)
            rw [Function.comp_apply, hσs, Fin.cons_succ]
            simp
        rw [hperm, iteratedFDeriv_comp_perm hf y σ]
      have hcomb : (((k + 1) ! : ℝ)⁻¹) * iteratedFDeriv ℝ (k + 1) f y (fun _ ↦ v + w) =
          (((k + 1 : ℕ) : ℝ)⁻¹) *
            (((k ! : ℝ)⁻¹) * iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ f z v) y (fun _ ↦ v + w) +
             ((k ! : ℝ)⁻¹) * iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ f z w) y (fun _ ↦ v + w)) := by
        rw [hsplit, Nat.factorial_succ, Nat.cast_mul, mul_inv]
        ring
      rw [hcomb, hsum_v, hsum_w]
      let T : ℕ → ℝ := fun a ↦
        iteratedFDeriv ℝ (k + 1) f y (fun i : Fin (k + 1) ↦ if i.val < a then v else w)
      change (((k + 1 : ℕ) : ℝ)⁻¹) *
          ((∑ a ∈ Finset.range (k + 1), ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T (a + 1)) +
           (∑ a ∈ Finset.range (k + 1), ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T a)) =
        ∑ a ∈ Finset.range (k + 2), ((a ! : ℝ)⁻¹ * ((k + 1 - a) ! : ℝ)⁻¹) * T a
      have h1 : ∑ a ∈ Finset.range (k + 1), ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T (a + 1) =
          (∑ a ∈ Finset.range k, ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T (a + 1)) +
            ((k ! : ℝ)⁻¹ * ((0 : ℕ) ! : ℝ)⁻¹) * T (k + 1) := by
        rw [Finset.sum_range_succ, Nat.sub_self]
      have h2 : ∑ a ∈ Finset.range (k + 1), ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T a =
          (((0 : ℕ) ! : ℝ)⁻¹ * (k ! : ℝ)⁻¹) * T 0 +
            ∑ a ∈ Finset.range k, (((a + 1) ! : ℝ)⁻¹ * ((k - (a + 1)) ! : ℝ)⁻¹) * T (a + 1) := by
        rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
      have hrhs : ∑ a ∈ Finset.range (k + 2), ((a ! : ℝ)⁻¹ * ((k + 1 - a) ! : ℝ)⁻¹) * T a =
          (((0 : ℕ) ! : ℝ)⁻¹ * ((k + 1) ! : ℝ)⁻¹) * T 0 +
            (∑ a ∈ Finset.range k,
              (((a + 1) ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T (a + 1)) +
            (((k + 1) ! : ℝ)⁻¹ * ((0 : ℕ) ! : ℝ)⁻¹) * T (k + 1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
        have hsub : ∀ a ∈ Finset.range k, k + 1 - (a + 1) = k - a := fun a _ ↦ by omega
        rw [Finset.sum_congr rfl fun a ha ↦ by rw [hsub a ha]]
        ring
      rw [h1, h2, hrhs, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hmid :
          ∑ a ∈ Finset.range k,
            (((k + 1 : ℕ) : ℝ)⁻¹ * (((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T (a + 1)) +
             ((k + 1 : ℕ) : ℝ)⁻¹ * ((((a + 1) ! : ℝ)⁻¹ * ((k - (a + 1)) ! : ℝ)⁻¹) * T (a + 1))) =
          ∑ a ∈ Finset.range k, (((a + 1) ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T (a + 1) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_lt : a < k := Finset.mem_range.mp ha
        have hka : k - a = (k - (a + 1)) + 1 := by omega
        have hfa : ((a + 1) ! : ℝ) = ((a + 1 : ℕ) : ℝ) * (a ! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hfka : ((k - a) ! : ℝ) = ((k - a : ℕ) : ℝ) * ((k - (a + 1)) ! : ℝ) := by
          conv_lhs => rw [hka]
          rw [Nat.factorial_succ, Nat.cast_mul, ← hka]
        have hsum_nat : ((a + 1 : ℕ) : ℝ) + ((k - a : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (a + 1) + (k - a) = k + 1)
        have ha_ne : ((a ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
        have ha1_ne : (((a + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
        have hkas_ne : (((k - a : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hka1_ne : ((k - (a + 1)) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hcoeff : ((k + 1 : ℕ) : ℝ)⁻¹ * ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) +
            ((k + 1 : ℕ) : ℝ)⁻¹ * (((a + 1) ! : ℝ)⁻¹ * ((k - (a + 1)) ! : ℝ)⁻¹) =
            ((a + 1) ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹ := by
          rw [hfa, hfka]
          field_simp [hk1_ne, ha_ne, ha1_ne, hkas_ne, hka1_ne]
          linarith
        calc ((k + 1 : ℕ) : ℝ)⁻¹ * (((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T (a + 1)) +
              ((k + 1 : ℕ) : ℝ)⁻¹ *
                ((((a + 1) ! : ℝ)⁻¹ * ((k - (a + 1)) ! : ℝ)⁻¹) * T (a + 1))
            = (((k + 1 : ℕ) : ℝ)⁻¹ * ((a ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) +
               ((k + 1 : ℕ) : ℝ)⁻¹ * (((a + 1) ! : ℝ)⁻¹ * ((k - (a + 1)) ! : ℝ)⁻¹)) *
                T (a + 1) := by ring
          _ = (((a + 1) ! : ℝ)⁻¹ * ((k - a) ! : ℝ)⁻¹) * T (a + 1) := by rw [hcoeff]
      have hfac : ((k + 1) ! : ℝ)⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ * (k ! : ℝ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      rw [← hmid, Finset.sum_add_distrib, hfac]
      ring

end IteratedFDerivSymmetry

/-! ### Smooth-Hölder regularity and product closure -/

section SmoothHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- $g : E \to \mathbb{R}$ is $C^r$, has all derivatives up to order $r$ bounded by $C$, and has
$D^r g$ $\alpha$-Hölder with constant $C$. -/
def IsSmoothHolder (r : ℕ) (α C : ℝ) (g : E → ℝ) : Prop :=
  0 ≤ C ∧ ContDiff ℝ r g ∧
  (∀ j ≤ r, ∀ z : E, ‖iteratedFDeriv ℝ j g z‖ ≤ C) ∧
  (∀ z₁ z₂ : E, ‖iteratedFDeriv ℝ r g z₁ - iteratedFDeriv ℝ r g z₂‖ ≤ C * ‖z₁ - z₂‖ ^ α)

lemma isSmoothHolder_def (r : ℕ) (α C : ℝ) (g : E → ℝ) :
    IsSmoothHolder r α C g =
      (0 ≤ C ∧ ContDiff ℝ r g ∧
       (∀ j ≤ r, ∀ z : E, ‖iteratedFDeriv ℝ j g z‖ ≤ C) ∧
       (∀ z₁ z₂ : E, ‖iteratedFDeriv ℝ r g z₁ - iteratedFDeriv ℝ r g z₂‖ ≤
         C * ‖z₁ - z₂‖ ^ α)) := rfl

theorem IsSmoothHolder.mono_C {r : ℕ} {α C C' : ℝ} {g : E → ℝ}
    (hg : IsSmoothHolder r α C g) (hC : C ≤ C') : IsSmoothHolder r α C' g :=
  ⟨hg.1.trans hC, hg.2.1, fun j hj z ↦ (hg.2.2.1 j hj z).trans hC,
   fun z₁ z₂ ↦ (hg.2.2.2 z₁ z₂).trans
     (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem isSmoothHolder_of_isLipGamma {γ M : ℝ} {g : E → ℝ} (hg : IsLipGamma γ M g) :
    IsSmoothHolder (lipGammaOrder γ) (γ - (lipGammaOrder γ : ℝ)) M g :=
  ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2⟩

/-- Any `IsSmoothHolder (r + 1) α C g` with $0 < \alpha \le 1$ is also
`IsSmoothHolder r α (2 * C) g`. -/
theorem IsSmoothHolder.pred {r : ℕ} {α C : ℝ} {g : E → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : IsSmoothHolder (r + 1) α C g) :
    IsSmoothHolder r α (2 * C) g := by
  refine ⟨by linarith [hg.1],
    hg.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ r))),
    fun j hj z ↦ (hg.2.2.1 j (hj.trans (Nat.le_succ r)) z).trans (by linarith [hg.1]),
    fun z₁ z₂ ↦ ?_⟩
  by_cases h1 : ‖z₁ - z₂‖ ≤ 1
  · have hlip : ‖iteratedFDeriv ℝ r g z₁ - iteratedFDeriv ℝ r g z₂‖ ≤ C * ‖z₁ - z₂‖ := by
      have hdiff : ∀ z ∈ (Set.univ : Set E), DifferentiableAt ℝ (iteratedFDeriv ℝ r g) z :=
        fun z _ ↦ hg.2.1.contDiffAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self r)
      have hbd : ∀ z ∈ (Set.univ : Set E), ‖fderiv ℝ (iteratedFDeriv ℝ r g) z‖ ≤ C := fun z _ ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact hg.2.2.1 (r + 1) le_rfl z
      simpa only [norm_sub_rev] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
          (Set.mem_univ z₂) (Set.mem_univ z₁)
    have hrpow : ‖z₁ - z₂‖ ≤ ‖z₁ - z₂‖ ^ α := by
      rcases (norm_nonneg (z₁ - z₂)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne']
      · calc ‖z₁ - z₂‖ = ‖z₁ - z₂‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ‖z₁ - z₂‖ ^ α := Real.rpow_le_rpow_of_exponent_ge hpos h1 hα1
    calc ‖iteratedFDeriv ℝ r g z₁ - iteratedFDeriv ℝ r g z₂‖
        ≤ C * ‖z₁ - z₂‖ := hlip
      _ ≤ C * ‖z₁ - z₂‖ ^ α := mul_le_mul_of_nonneg_left hrpow hg.1
      _ ≤ 2 * C * ‖z₁ - z₂‖ ^ α := by
          have := Real.rpow_nonneg (norm_nonneg (z₁ - z₂)) α
          nlinarith [hg.1]
  · push Not at h1
    have hrpow : 1 ≤ ‖z₁ - z₂‖ ^ α := Real.one_le_rpow h1.le hα0.le
    calc ‖iteratedFDeriv ℝ r g z₁ - iteratedFDeriv ℝ r g z₂‖
        ≤ ‖iteratedFDeriv ℝ r g z₁‖ + ‖iteratedFDeriv ℝ r g z₂‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hg.2.2.1 r (Nat.le_succ r) z₁) (hg.2.2.1 r (Nat.le_succ r) z₂)
      _ = 2 * C * 1 := by ring
      _ ≤ 2 * C * ‖z₁ - z₂‖ ^ α := mul_le_mul_of_nonneg_left hrpow (by linarith [hg.1])

theorem IsSmoothHolder.of_le {r₁ r₂ : ℕ} {α C : ℝ} {g : E → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (h : r₁ ≤ r₂) (hg : IsSmoothHolder r₂ α C g) :
    IsSmoothHolder r₁ α (2 * C) g := by
  rcases h.eq_or_lt with rfl | hlt
  · exact hg.mono_C (by linarith [hg.1])
  · have hsucc : r₁ + 1 ≤ r₂ := hlt
    have hcd1 : ContDiff ℝ (r₁ + 1) g :=
      hg.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hsucc))
    refine ⟨by linarith [hg.1],
      hg.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr h)),
      fun j hj z ↦ (hg.2.2.1 j (hj.trans h) z).trans (by linarith [hg.1]),
      fun z₁ z₂ ↦ ?_⟩
    by_cases h1 : ‖z₁ - z₂‖ ≤ 1
    · have hlip : ‖iteratedFDeriv ℝ r₁ g z₁ - iteratedFDeriv ℝ r₁ g z₂‖ ≤ C * ‖z₁ - z₂‖ := by
        have hdiff : ∀ z ∈ (Set.univ : Set E), DifferentiableAt ℝ (iteratedFDeriv ℝ r₁ g) z :=
          fun z _ ↦ hcd1.contDiffAt.differentiableAt_iteratedFDeriv
            (by exact_mod_cast Nat.lt_succ_self r₁)
        have hbd : ∀ z ∈ (Set.univ : Set E), ‖fderiv ℝ (iteratedFDeriv ℝ r₁ g) z‖ ≤ C :=
          fun z _ ↦ by
            rw [norm_fderiv_iteratedFDeriv]
            exact hg.2.2.1 (r₁ + 1) hsucc z
        simpa only [norm_sub_rev] using
          convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
            (Set.mem_univ z₂) (Set.mem_univ z₁)
      have hrpow : ‖z₁ - z₂‖ ≤ ‖z₁ - z₂‖ ^ α := by
        rcases (norm_nonneg (z₁ - z₂)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hα0.ne']
        · calc ‖z₁ - z₂‖ = ‖z₁ - z₂‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ‖z₁ - z₂‖ ^ α := Real.rpow_le_rpow_of_exponent_ge hpos h1 hα1
      calc ‖iteratedFDeriv ℝ r₁ g z₁ - iteratedFDeriv ℝ r₁ g z₂‖
          ≤ C * ‖z₁ - z₂‖ := hlip
        _ ≤ C * ‖z₁ - z₂‖ ^ α := mul_le_mul_of_nonneg_left hrpow hg.1
        _ ≤ 2 * C * ‖z₁ - z₂‖ ^ α := by
            have := Real.rpow_nonneg (norm_nonneg (z₁ - z₂)) α
            nlinarith [hg.1]
    · push Not at h1
      have hrpow : 1 ≤ ‖z₁ - z₂‖ ^ α := Real.one_le_rpow h1.le hα0.le
      calc ‖iteratedFDeriv ℝ r₁ g z₁ - iteratedFDeriv ℝ r₁ g z₂‖
          ≤ ‖iteratedFDeriv ℝ r₁ g z₁‖ + ‖iteratedFDeriv ℝ r₁ g z₂‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hg.2.2.1 r₁ h z₁) (hg.2.2.1 r₁ h z₂)
        _ = 2 * C * 1 := by ring
        _ ≤ 2 * C * ‖z₁ - z₂‖ ^ α := mul_le_mul_of_nonneg_left hrpow (by linarith [hg.1])

/-- Fixed-argument derivative evaluation preserves `IsSmoothHolder`. -/
theorem IsSmoothHolder.eval_const {a b : ℕ} {α C : ℝ} {g : E → ℝ}
    (hg : IsSmoothHolder (b + a) α C g) (c : Fin a → E) (hc : ∀ i, ‖c i‖ ≤ 1) :
    IsSmoothHolder b α C (fun z ↦ iteratedFDeriv ℝ a g z c) := by
  have hprod : ∏ i : Fin a, ‖c i‖ ≤ 1 := by
    have : ∀ s : Finset (Fin a), ∏ i ∈ s, ‖c i‖ ≤ 1 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s _ ih =>
          rw [Finset.prod_cons]
          exact (mul_le_mul (hc x) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
    exact this Finset.univ
  refine ⟨hg.1, ?_, fun j hj z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · let ev : ContinuousMultilinearMap ℝ (fun _ : Fin a ↦ E) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin a ↦ E) ℝ c
    exact ev.contDiff.comp (hg.2.1.iteratedFDeriv_right (i := a) (m := b) (by norm_cast))
  · refine ContinuousMultilinearMap.opNorm_le_bound hg.1 fun m ↦ ?_
    have hja : ContDiff ℝ (j + a) g :=
      hg.2.1.of_le (by norm_cast; omega)
    rw [iteratedFDeriv_eval_const c j hja z m]
    calc ‖iteratedFDeriv ℝ (j + a) g z (Fin.append m c)‖
        ≤ ‖iteratedFDeriv ℝ (j + a) g z‖ * ∏ i : Fin (j + a), ‖Fin.append m c i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (j + a) g z‖ * ((∏ i : Fin j, ‖m i‖) * (∏ i : Fin a, ‖c i‖)) := by
          rw [Fin.prod_univ_add]; congr 2
          · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
          · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_right]
      _ ≤ C * ((∏ i : Fin j, ‖m i‖) * 1) :=
          mul_le_mul (hg.2.2.1 (j + a) (by omega) z)
            (mul_le_mul_of_nonneg_left hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (by positivity) hg.1
      _ = C * ∏ i : Fin j, ‖m i‖ := by ring
  · refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg hg.1 (Real.rpow_nonneg (norm_nonneg _) _)) fun m ↦ ?_
    rw [sub_apply, iteratedFDeriv_eval_const c b hg.2.1 z₁ m,
      iteratedFDeriv_eval_const c b hg.2.1 z₂ m, ← sub_apply]
    calc ‖(iteratedFDeriv ℝ (b + a) g z₁ - iteratedFDeriv ℝ (b + a) g z₂) (Fin.append m c)‖
        ≤ ‖iteratedFDeriv ℝ (b + a) g z₁ - iteratedFDeriv ℝ (b + a) g z₂‖ *
            ∏ i : Fin (b + a), ‖Fin.append m c i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (b + a) g z₁ - iteratedFDeriv ℝ (b + a) g z₂‖ *
            ((∏ i : Fin b, ‖m i‖) * (∏ i : Fin a, ‖c i‖)) := by
          rw [Fin.prod_univ_add]; congr 2
          · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
          · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_right]
      _ ≤ (C * ‖z₁ - z₂‖ ^ α) * ((∏ i : Fin b, ‖m i‖) * 1) :=
          mul_le_mul (hg.2.2.2 z₁ z₂)
            (mul_le_mul_of_nonneg_left hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (by positivity) (mul_nonneg hg.1 (Real.rpow_nonneg (norm_nonneg _) _))
      _ = C * ‖z₁ - z₂‖ ^ α * ∏ i : Fin b, ‖m i‖ := by ring

theorem IsSmoothHolder.fderiv_apply {r : ℕ} {α C : ℝ} {g : E → ℝ}
    (hg : IsSmoothHolder (r + 1) α C g) (v : E) :
    IsSmoothHolder r α (C * ‖v‖) (fun z ↦ fderiv ℝ g z v) := by
  refine ⟨mul_nonneg hg.1 (norm_nonneg v), ?_, fun j hj z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    exact ev.contDiff.comp (hg.2.1.fderiv_right (m := r) (by norm_cast))
  · refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hg.1 (norm_nonneg v)) fun m ↦ ?_
    have hj1 : ContDiff ℝ (j + 1) g :=
      hg.2.1.of_le (by norm_cast; omega)
    let vm : Fin (j + 1) → E := Fin.cons v m
    rw [iteratedFDeriv_fderiv_apply hj1 v z m]
    calc ‖iteratedFDeriv ℝ (j + 1) g z vm‖
        ≤ ‖iteratedFDeriv ℝ (j + 1) g z‖ * ∏ i : Fin (j + 1), ‖vm i‖ :=
          ContinuousMultilinearMap.le_opNorm _ vm
      _ = ‖iteratedFDeriv ℝ (j + 1) g z‖ * (‖v‖ * ∏ i : Fin j, ‖m i‖) := by
          rw [Fin.prod_univ_succ]; simp [vm]
      _ ≤ C * (‖v‖ * ∏ i : Fin j, ‖m i‖) :=
          mul_le_mul_of_nonneg_right (hg.2.2.1 (j + 1) (by omega) z) (by positivity)
      _ = C * ‖v‖ * ∏ i : Fin j, ‖m i‖ := by ring
  · refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (mul_nonneg hg.1 (norm_nonneg v)) (Real.rpow_nonneg (norm_nonneg _) _))
      fun m ↦ ?_
    let vm : Fin (r + 1) → E := Fin.cons v m
    rw [sub_apply, iteratedFDeriv_fderiv_apply hg.2.1 v z₁ m,
      iteratedFDeriv_fderiv_apply hg.2.1 v z₂ m, ← sub_apply]
    calc ‖(iteratedFDeriv ℝ (r + 1) g z₁ - iteratedFDeriv ℝ (r + 1) g z₂) vm‖
        ≤ ‖iteratedFDeriv ℝ (r + 1) g z₁ - iteratedFDeriv ℝ (r + 1) g z₂‖ *
            ∏ i : Fin (r + 1), ‖vm i‖ :=
          ContinuousMultilinearMap.le_opNorm _ vm
      _ = ‖iteratedFDeriv ℝ (r + 1) g z₁ - iteratedFDeriv ℝ (r + 1) g z₂‖ *
            (‖v‖ * ∏ i : Fin r, ‖m i‖) := by
          rw [Fin.prod_univ_succ]; simp [vm]
      _ ≤ (C * ‖z₁ - z₂‖ ^ α) * (‖v‖ * ∏ i : Fin r, ‖m i‖) :=
          mul_le_mul_of_nonneg_right (hg.2.2.2 z₁ z₂) (by positivity)
      _ = C * ‖v‖ * ‖z₁ - z₂‖ ^ α * ∏ i : Fin r, ‖m i‖ := by ring

theorem IsSmoothHolder.add {r : ℕ} {α C₁ C₂ : ℝ} {f g : E → ℝ}
    (hf : IsSmoothHolder r α C₁ f) (hg : IsSmoothHolder r α C₂ g) :
    IsSmoothHolder r α (C₁ + C₂) (fun z ↦ f z + g z) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun j hj z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hfj : ContDiff ℝ j f :=
      hf.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hj))
    have hgj : ContDiff ℝ j g :=
      hg.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hj))
    rw [show (fun z ↦ f z + g z) = f + g from rfl, iteratedFDeriv_add hfj hgj, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hf.2.2.1 j hj z) (hg.2.2.1 j hj z))
  · rw [show (fun z ↦ f z + g z) = f + g from rfl,
      iteratedFDeriv_add hf.2.1 hg.2.1, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    calc ‖(iteratedFDeriv ℝ r f z₁ - iteratedFDeriv ℝ r f z₂) +
          (iteratedFDeriv ℝ r g z₁ - iteratedFDeriv ℝ r g z₂)‖
        ≤ ‖iteratedFDeriv ℝ r f z₁ - iteratedFDeriv ℝ r f z₂‖ +
          ‖iteratedFDeriv ℝ r g z₁ - iteratedFDeriv ℝ r g z₂‖ := norm_add_le _ _
      _ ≤ C₁ * ‖z₁ - z₂‖ ^ α + C₂ * ‖z₁ - z₂‖ ^ α :=
          add_le_add (hf.2.2.2 z₁ z₂) (hg.2.2.2 z₁ z₂)
      _ = (C₁ + C₂) * ‖z₁ - z₂‖ ^ α := by ring

/-- Pointwise product of two `IsSmoothHolder r α` scalar functions is `IsSmoothHolder r α`. -/
theorem IsSmoothHolder.mul {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ {r : ℕ} {C₁ C₂ : ℝ} {f g : E → ℝ},
      IsSmoothHolder r α C₁ f → IsSmoothHolder r α C₂ g →
      IsSmoothHolder r α (4 ^ (r + 1) * C₁ * C₂) (fun z ↦ f z * g z)
  | 0, C₁, C₂, f, g, hf, hg => by
      refine ⟨by positivity [hf.1, hg.1], hf.2.1.mul hg.2.1, fun j hj z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · rw [Nat.le_zero.mp hj, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul]
        have hf0 : |f z| ≤ C₁ := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf.2.2.1 0 le_rfl z
        have hg0 : |g z| ≤ C₂ := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg.2.2.1 0 le_rfl z
        have hmul := mul_le_mul hf0 hg0 (abs_nonneg _) hf.1
        have hC : 0 ≤ C₁ * C₂ := mul_nonneg hf.1 hg.1
        have : C₁ * C₂ ≤ 4 ^ (0 + 1) * C₁ * C₂ := by norm_num; linarith
        exact hmul.trans this
      · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity [hf.1, hg.1]) fun m ↦ ?_
        simp only [sub_apply, iteratedFDeriv_zero_apply,
          Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs]
        have hf0 : |f z₁| ≤ C₁ := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf.2.2.1 0 le_rfl z₁
        have hg0 : |g z₂| ≤ C₂ := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg.2.2.1 0 le_rfl z₂
        have hfd : |f z₁ - f z₂| ≤ C₁ * ‖z₁ - z₂‖ ^ α := by
          have hle := ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ 0 f z₁ - iteratedFDeriv ℝ 0 f z₂) Fin.elim0
          simp only [sub_apply, iteratedFDeriv_zero_apply,
            Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs] at hle
          exact hle.trans (hf.2.2.2 z₁ z₂)
        have hgd : |g z₁ - g z₂| ≤ C₂ * ‖z₁ - z₂‖ ^ α := by
          have hle := ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ 0 g z₁ - iteratedFDeriv ℝ 0 g z₂) Fin.elim0
          simp only [sub_apply, iteratedFDeriv_zero_apply,
            Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs] at hle
          exact hle.trans (hg.2.2.2 z₁ z₂)
        have hC : 0 ≤ C₁ * C₂ * ‖z₁ - z₂‖ ^ α :=
          mul_nonneg (mul_nonneg hf.1 hg.1) (Real.rpow_nonneg (norm_nonneg _) α)
        calc |f z₁ * g z₁ - f z₂ * g z₂|
            = |f z₁ * (g z₁ - g z₂) + (f z₁ - f z₂) * g z₂| := by ring_nf
          _ ≤ |f z₁ * (g z₁ - g z₂)| + |(f z₁ - f z₂) * g z₂| := abs_add_le _ _
          _ = |f z₁| * |g z₁ - g z₂| + |f z₁ - f z₂| * |g z₂| := by rw [abs_mul, abs_mul]
          _ ≤ C₁ * (C₂ * ‖z₁ - z₂‖ ^ α) + (C₁ * ‖z₁ - z₂‖ ^ α) * C₂ :=
              add_le_add (mul_le_mul hf0 hgd (abs_nonneg _) hf.1)
                (mul_le_mul hfd hg0 (abs_nonneg _) (by positivity [hf.1]))
          _ = 2 * (C₁ * C₂ * ‖z₁ - z₂‖ ^ α) := by ring
          _ ≤ 4 ^ (0 + 1) * C₁ * C₂ * ‖z₁ - z₂‖ ^ α := by
              have : 2 * (C₁ * C₂ * ‖z₁ - z₂‖ ^ α) ≤ 4 * (C₁ * C₂ * ‖z₁ - z₂‖ ^ α) := by linarith
              simpa [mul_assoc] using this
  | r + 1, C₁, C₂, f, g, hf, hg => by
      have hf_pred : IsSmoothHolder r α (2 * C₁) f := hf.pred hα0 hα1
      have hg_pred : IsSmoothHolder r α (2 * C₂) g := hg.pred hα0 hα1
      have hfg_cd : ContDiff ℝ (r + 1) (fun z ↦ f z * g z) := hf.2.1.mul hg.2.1
      have hfd_eq : ∀ v : E, (fun z ↦ fderiv ℝ (fun y ↦ f y * g y) z v) =
          fun z ↦ f z * fderiv ℝ g z v + fderiv ℝ f z v * g z := fun v ↦ funext fun z ↦ by
        have h1 : HasFDerivAt (fun y ↦ f y * g y)
            (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
          (hf.2.1.differentiable (by simp) z).hasFDerivAt.mul
            (hg.2.1.differentiable (by simp) z).hasFDerivAt
        rw [h1.fderiv]; simp [mul_comm]
      have hstep : ∀ v : E,
          IsSmoothHolder r α (4 ^ (r + 2) * C₁ * C₂ * ‖v‖)
            (fun z ↦ fderiv ℝ (fun y ↦ f y * g y) z v) := fun v ↦ by
        rw [hfd_eq v]
        have h1 := IsSmoothHolder.mul hα0 hα1 hf_pred (hg.fderiv_apply v)
        have h2 := IsSmoothHolder.mul hα0 hα1 (hf.fderiv_apply v) hg_pred
        have hsum := h1.add h2
        refine hsum.mono_C (le_of_eq ?_)
        rw [pow_succ]; ring
      refine ⟨by positivity [hf.1, hg.1], hfg_cd, fun j hj z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · cases j with
        | zero =>
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul]
            have hf0 : |f z| ≤ C₁ := by
              simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
                hf.2.2.1 0 (Nat.zero_le _) z
            have hg0 : |g z| ≤ C₂ := by
              simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
                hg.2.2.1 0 (Nat.zero_le _) z
            have h4 : (1 : ℝ) ≤ 4 ^ (r + 1 + 1) := one_le_pow₀ (by norm_num)
            have hC : 0 ≤ C₁ * C₂ := mul_nonneg hf.1 hg.1
            calc |f z| * |g z| ≤ C₁ * C₂ := mul_le_mul hf0 hg0 (abs_nonneg _) hf.1
              _ = 1 * (C₁ * C₂) := (one_mul _).symm
              _ ≤ 4 ^ (r + 1 + 1) * (C₁ * C₂) := mul_le_mul_of_nonneg_right h4 hC
              _ = 4 ^ (r + 1 + 1) * C₁ * C₂ := by ring
        | succ j' =>
            refine ContinuousMultilinearMap.opNorm_le_bound (by positivity [hf.1, hg.1]) fun m ↦ ?_
            have hcdj : ContDiff ℝ (j' + 1) (fun z ↦ f z * g z) :=
              hfg_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hj))
            have hm_eq : m = Fin.cons (m 0) (Fin.tail m) := (Fin.cons_self_tail m).symm
            rw [hm_eq, ← iteratedFDeriv_fderiv_apply hcdj (m 0) z (Fin.tail m)]
            calc ‖iteratedFDeriv ℝ j' (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (m 0)) z
                    (Fin.tail m)‖
                ≤ ‖iteratedFDeriv ℝ j' (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (m 0)) z‖ *
                    ∏ i : Fin j', ‖Fin.tail m i‖ := ContinuousMultilinearMap.le_opNorm _ _
              _ ≤ (4 ^ (r + 2) * C₁ * C₂ * ‖m 0‖) * ∏ i : Fin j', ‖Fin.tail m i‖ :=
                  mul_le_mul_of_nonneg_right
                    ((hstep (m 0)).2.2.1 j' (Nat.succ_le_succ_iff.mp hj) z)
                    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              _ = 4 ^ (r + 1 + 1) * C₁ * C₂ *
                    ∏ i : Fin (j' + 1), ‖Fin.cons (m 0) (Fin.tail m) i‖ := by
                  rw [Fin.prod_univ_succ]; simp; ring
      · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity [hf.1, hg.1]) fun m ↦ ?_
        have hm_eq : m = Fin.cons (m 0) (Fin.tail m) := (Fin.cons_self_tail m).symm
        rw [hm_eq, sub_apply,
          ← iteratedFDeriv_fderiv_apply hfg_cd (m 0) z₁ (Fin.tail m),
          ← iteratedFDeriv_fderiv_apply hfg_cd (m 0) z₂ (Fin.tail m),
          ← sub_apply]
        calc ‖(iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (m 0)) z₁ -
                iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (m 0)) z₂)
                (Fin.tail m)‖
            ≤ ‖iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (m 0)) z₁ -
                iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (m 0)) z₂‖ *
                ∏ i : Fin r, ‖Fin.tail m i‖ := ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ (4 ^ (r + 2) * C₁ * C₂ * ‖m 0‖ * ‖z₁ - z₂‖ ^ α) *
                ∏ i : Fin r, ‖Fin.tail m i‖ :=
              mul_le_mul_of_nonneg_right ((hstep (m 0)).2.2.2 z₁ z₂)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          _ = 4 ^ (r + 1 + 1) * C₁ * C₂ * ‖z₁ - z₂‖ ^ α *
                ∏ i : Fin (r + 1), ‖Fin.cons (m 0) (Fin.tail m) i‖ := by
              rw [Fin.prod_univ_succ]; simp; ring

/-- Finite product of `IsSmoothHolder r α C` scalar functions is `IsSmoothHolder r α`. -/
theorem IsSmoothHolder.fin_prod {r : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C) :
    ∀ {m : ℕ} (g : Fin m → E → ℝ),
      (∀ i, IsSmoothHolder r α C (g i)) →
      IsSmoothHolder r α (4 ^ (m * (r + 1)) * (max 1 C) ^ m) (fun z ↦ ∏ i : Fin m, g i z)
  | 0, _, _ => by
      simp only [zero_mul, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty]
      refine ⟨zero_le_one, contDiff_const, fun j _ z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · cases j with
        | zero => simp [norm_iteratedFDeriv_zero]
        | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      · cases r with
        | zero =>
            have h0 : iteratedFDeriv ℝ 0 (fun _ : E ↦ (1 : ℝ)) z₁ =
                iteratedFDeriv ℝ 0 (fun _ : E ↦ (1 : ℝ)) z₂ := by ext; simp
            rw [h0, sub_self, norm_zero]; positivity
        | succ k =>
            simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, sub_self,
              norm_zero]
            positivity
  | m + 1, g, hg => by
      have heq : (fun z ↦ ∏ i : Fin (m + 1), g i z) =
          fun z ↦ g 0 z * ∏ i : Fin m, g i.succ z := funext fun z ↦ Fin.prod_univ_succ _
      rw [heq]
      have h0 := (hg 0).mono_C (le_max_right 1 C)
      have hih := IsSmoothHolder.fin_prod hα0 hα1 hC (fun i : Fin m ↦ g i.succ) (fun i ↦ hg i.succ)
      refine (IsSmoothHolder.mul hα0 hα1 h0 hih).mono_C (le_of_eq ?_)
      rw [Nat.succ_mul, pow_add, pow_succ]
      ring

end SmoothHolder

end ProbabilityTheory
