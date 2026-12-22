module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Monotone Discrete-Time Maps, Decomposition Calculus, and Box Containment

Textbook foundations for monotone and mixed-monotone discrete-time maps
`f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)` (specializing to dynamical
systems when `n_y = n_x`), following Angeli–Sontag (2003), Smith (2006), Alamo et al. (2005),
Kouvaritakis–Cannon (2016), and Coogan (2020):

## Main declarations

1. **Monotone maps and hyperrectangular reachability**: `Dynamics.IsStateMonotoneOn`,
   `Dynamics.IsParamMonotoneOn`, `Dynamics.IsMonotoneSystemOn`,
   `Dynamics.apply_mem_Icc_of_isMonotoneSystemOn`,
   `Dynamics.reachableSet_tightest_Icc_of_isMonotoneSystemOn`,
   `Dynamics.isStateMonotoneOn_Icc_of_deriv_nonneg`, and
   `Dynamics.isParamMonotoneOn_Icc_of_deriv_nonneg`.
2. **Mixed-monotone decomposition functions**: `Dynamics.IsDecompositionFun`,
   `Dynamics.apply_mem_Icc_of_isDecompositionFun`, and
   `Dynamics.IsDecompositionFun.of_isMonotoneSystemOn`.
3. **Linear splitting and decomposition calculus**: `Dynamics.posPartMat`, `Dynamics.negPartMat`,
   `Dynamics.posPartMat_add_negPartMat`, `Dynamics.isDecompositionFun_linearSplit`,
   `Dynamics.linearDecompFun`, `Dynamics.isDecompositionFun_linearDecompFun`,
   `Dynamics.IsDecompositionFun.add`, `Dynamics.IsDecompositionFun.const_smul_nonneg`,
   `Dynamics.IsDecompositionFun.mul_nonneg`, and `Dynamics.IsDecompositionFun.div_pos`.
4. **Convex and polyhedral hyperrectangle containment**: `Dynamics.boxCorner`,
   `Dynamics.boxCorner_mem_Icc`, `Dynamics.Icc_subset_convex_iff_forall_boxCorner`, and
   `Dynamics.Icc_subset_polyhedron_iff`.
5. **Concrete examples**:
   `Dynamics.exists_fin2_nonlinear_isDecompositionFun_not_isMonotoneSystemOn`,
   `Dynamics.exists_fin2_isMonotoneSystemOn_of_deriv_witness`, and
   `Dynamics.exists_nontrivial_boxCorner_separation`.

## References

* Moritz Heinlein, Sankaranarayanan Subramanian, Sergio Lucia, *Robust Model Predictive Control
  Exploiting Monotonicity Properties*, arXiv:2408.17348 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace Dynamics

/-! ### 1. Monotone Discrete-Time Maps -/

section MonotoneSystems

variable {n_x n_u n_p n_y : ℕ}
  {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
  {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}

/-- State monotonicity of `f` on `(𝕏, 𝕌, ℙ)`: `x₁ ≤ x₂ → f x₁ u p ≤ f x₂ u p`. -/
def IsStateMonotoneOn (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) : Prop :=
  ∀ x₁ ∈ 𝕏, ∀ x₂ ∈ 𝕏, x₁ ≤ x₂ → ∀ u ∈ 𝕌, ∀ p ∈ ℙ, f x₁ u p ≤ f x₂ u p

/-- Definitional unfolding of `Dynamics.IsStateMonotoneOn`. -/
theorem isStateMonotoneOn_def
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsStateMonotoneOn f 𝕏 𝕌 ℙ =
      (∀ x₁ ∈ 𝕏, ∀ x₂ ∈ 𝕏, x₁ ≤ x₂ → ∀ u ∈ 𝕌, ∀ p ∈ ℙ, f x₁ u p ≤ f x₂ u p) := by rfl

/-- Characterization of `Dynamics.IsStateMonotoneOn`. -/
theorem isStateMonotoneOn_iff : IsStateMonotoneOn f 𝕏 𝕌 ℙ ↔
    ∀ x₁ ∈ 𝕏, ∀ x₂ ∈ 𝕏, x₁ ≤ x₂ → ∀ u ∈ 𝕌, ∀ p ∈ ℙ, f x₁ u p ≤ f x₂ u p := Iff.rfl

/-- Parameter monotonicity of `f` on `(𝕏, 𝕌, ℙ)`: `p₁ ≤ p₂ → f x u p₁ ≤ f x u p₂`. -/
def IsParamMonotoneOn (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) : Prop :=
  ∀ p₁ ∈ ℙ, ∀ p₂ ∈ ℙ, p₁ ≤ p₂ → ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, f x u p₁ ≤ f x u p₂

/-- Definitional unfolding of `Dynamics.IsParamMonotoneOn`. -/
theorem isParamMonotoneOn_def
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsParamMonotoneOn f 𝕏 𝕌 ℙ =
      (∀ p₁ ∈ ℙ, ∀ p₂ ∈ ℙ, p₁ ≤ p₂ → ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, f x u p₁ ≤ f x u p₂) := by rfl

/-- Characterization of `Dynamics.IsParamMonotoneOn`. -/
theorem isParamMonotoneOn_iff : IsParamMonotoneOn f 𝕏 𝕌 ℙ ↔
    ∀ p₁ ∈ ℙ, ∀ p₂ ∈ ℙ, p₁ ≤ p₂ → ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, f x u p₁ ≤ f x u p₂ := Iff.rfl

/-- Joint state and uncertainty monotonicity of `f` on `(𝕏, 𝕌, ℙ)`. -/
def IsMonotoneSystemOn (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) : Prop :=
  IsStateMonotoneOn f 𝕏 𝕌 ℙ ∧ IsParamMonotoneOn f 𝕏 𝕌 ℙ

/-- Definitional unfolding of `Dynamics.IsMonotoneSystemOn`. -/
theorem isMonotoneSystemOn_def
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsMonotoneSystemOn f 𝕏 𝕌 ℙ =
      (IsStateMonotoneOn f 𝕏 𝕌 ℙ ∧ IsParamMonotoneOn f 𝕏 𝕌 ℙ) := by rfl

/-- Characterization of `Dynamics.IsMonotoneSystemOn`. -/
@[simp, grind =] theorem isMonotoneSystemOn_iff :
    IsMonotoneSystemOn f 𝕏 𝕌 ℙ ↔ IsStateMonotoneOn f 𝕏 𝕌 ℙ ∧ IsParamMonotoneOn f 𝕏 𝕌 ℙ :=
  Iff.rfl

/-- State monotonicity projection from `Dynamics.IsMonotoneSystemOn`. -/
theorem IsMonotoneSystemOn.stateMono (hf : IsMonotoneSystemOn f 𝕏 𝕌 ℙ) :
    IsStateMonotoneOn f 𝕏 𝕌 ℙ := hf.1

/-- Parameter monotonicity projection from `Dynamics.IsMonotoneSystemOn`. -/
theorem IsMonotoneSystemOn.paramMono (hf : IsMonotoneSystemOn f 𝕏 𝕌 ℙ) :
    IsParamMonotoneOn f 𝕏 𝕌 ℙ := hf.2

/-- Hyperrectangular one-step reachability enclosure for monotone discrete-time maps. -/
theorem apply_mem_Icc_of_isMonotoneSystemOn (hf : IsMonotoneSystemOn f 𝕏 𝕌 ℙ)
    {xL xU x : Fin n_x → ℝ} {u : Fin n_u → ℝ} {pL pU p : Fin n_p → ℝ}
    (h𝕏 : Set.Icc xL xU ⊆ 𝕏) (hℙ : Set.Icc pL pU ⊆ ℙ)
    (hx : x ∈ Set.Icc xL xU) (hu : u ∈ 𝕌) (hp : p ∈ Set.Icc pL pU) :
    f x u p ∈ Set.Icc (f xL u pL) (f xU u pU) :=
  ⟨(hf.stateMono xL (h𝕏 (Set.left_mem_Icc.mpr (hx.1.trans hx.2))) x (h𝕏 hx) hx.1 u hu
      pL (hℙ (Set.left_mem_Icc.mpr (hp.1.trans hp.2)))).trans
    (hf.paramMono pL (hℙ (Set.left_mem_Icc.mpr (hp.1.trans hp.2))) p (hℙ hp) hp.1 x (h𝕏 hx) u hu),
   (hf.paramMono p (hℙ hp) pU (hℙ (Set.right_mem_Icc.mpr (hp.1.trans hp.2))) hp.2 x
      (h𝕏 hx) u hu).trans
    (hf.stateMono x (h𝕏 hx) xU (h𝕏 (Set.right_mem_Icc.mpr (hx.1.trans hx.2))) hx.2 u hu
      pU (hℙ (Set.right_mem_Icc.mpr (hp.1.trans hp.2))))⟩

/-- Tightest hyperrectangular outer approximation for monotone maps: a hyperrectangle `Set.Icc a b`
encloses the one-step reachable set over `Set.Icc xL xU ×ˢ Set.Icc pL pU` if and only if it encloses
`Set.Icc (f xL u pL) (f xU u pU)`. -/
theorem reachableSet_tightest_Icc_of_isMonotoneSystemOn (hf : IsMonotoneSystemOn f 𝕏 𝕌 ℙ)
    {xL xU : Fin n_x → ℝ} {a b : Fin n_y → ℝ} {u : Fin n_u → ℝ} {pL pU : Fin n_p → ℝ}
    (hx : xL ≤ xU) (hp : pL ≤ pU)
    (h𝕏 : Set.Icc xL xU ⊆ 𝕏) (hℙ : Set.Icc pL pU ⊆ ℙ) (hu : u ∈ 𝕌) :
    (∀ x ∈ Set.Icc xL xU, ∀ p ∈ Set.Icc pL pU, f x u p ∈ Set.Icc a b) ↔
      Set.Icc (f xL u pL) (f xU u pU) ⊆ Set.Icc a b :=
  ⟨fun hsub _ hy ↦
    ⟨(hsub xL (Set.left_mem_Icc.mpr hx) pL (Set.left_mem_Icc.mpr hp)).1.trans hy.1,
     hy.2.trans (hsub xU (Set.right_mem_Icc.mpr hx) pU (Set.right_mem_Icc.mpr hp)).2⟩,
   fun hsub _ hx_mem _ hp_mem ↦
    hsub (apply_mem_Icc_of_isMonotoneSystemOn hf h𝕏 hℙ hx_mem hu hp_mem)⟩

private lemma monotoneOn_Icc_of_coord_deriv_nonneg {m : ℕ}
    (g : (Fin m → ℝ) → ℝ) {zMin zMax : Fin m → ℝ}
    (hcont : ∀ z ∈ Set.Icc zMin zMax, ∀ j : Fin m,
      ContinuousOn (fun t ↦ g (Function.update z j t)) (Set.Icc (zMin j) (zMax j)))
    (hdiff : ∀ z ∈ Set.Icc zMin zMax, ∀ j : Fin m,
      DifferentiableOn ℝ (fun t ↦ g (Function.update z j t)) (Set.Ioo (zMin j) (zMax j)))
    (hderiv : ∀ z ∈ Set.Icc zMin zMax, ∀ j : Fin m, ∀ t ∈ Set.Ioo (zMin j) (zMax j),
      0 ≤ deriv (fun s ↦ g (Function.update z j s)) t) :
    MonotoneOn g (Set.Icc zMin zMax) := by
  intro z₁ hz₁ z₂ hz₂ hle
  let splice : ℕ → Fin m → ℝ := fun k j ↦ if j.val < k then z₂ j else z₁ j
  have hsplice_mem : ∀ k, splice k ∈ Set.Icc zMin zMax := fun k ↦
    ⟨fun j ↦ by dsimp [splice]; split_ifs <;> [exact hz₂.1 j; exact hz₁.1 j],
     fun j ↦ by dsimp [splice]; split_ifs <;> [exact hz₂.2 j; exact hz₁.2 j]⟩
  have hstep : ∀ k (hk : k < m), g (splice k) ≤ g (splice (k + 1)) := by
    intro k hk; let j₀ : Fin m := ⟨k, hk⟩; have hz_k := hsplice_mem k
    have hmono1d := monotoneOn_of_deriv_nonneg (convex_Icc (zMin j₀) (zMax j₀))
      (hcont _ hz_k j₀) (by rw [interior_Icc]; exact hdiff _ hz_k j₀)
      (by rw [interior_Icc]; exact hderiv _ hz_k j₀)
    have h1 : Function.update (splice k) j₀ (z₁ j₀) = splice k := by
      ext j; by_cases hj : j = j₀ <;> [subst hj; simp [Function.update_of_ne hj]]
      simp [splice, j₀]
    have h2 : Function.update (splice k) j₀ (z₂ j₀) = splice (k + 1) := by
      ext j; by_cases hj : j = j₀
      · subst hj; simp [splice, j₀]
      · have hjne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
        have hlt_iff : (j.val < k + 1) ↔ (j.val < k) := by omega
        simp [Function.update_of_ne hj, splice, hlt_iff]
    rw [← h1, ← h2]; exact hmono1d ⟨hz₁.1 j₀, hz₁.2 j₀⟩ ⟨hz₂.1 j₀, hz₂.2 j₀⟩ (hle j₀)
  have hchain : ∀ k ≤ m, g (splice 0) ≤ g (splice k) := fun k hk ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)
  exact (by ext j; simp [splice, j.isLt] : splice m = z₂) ▸
    (by ext j; simp [splice] : splice 0 = z₁) ▸ hchain m le_rfl

/-- Coordinatewise directional derivative criterion for state monotonicity on
`Set.Icc xMin xMax`. -/
theorem isStateMonotoneOn_Icc_of_deriv_nonneg {xMin xMax : Fin n_x → ℝ}
    (hcont : ∀ x ∈ Set.Icc xMin xMax, ∀ u ∈ 𝕌, ∀ p ∈ ℙ, ∀ i j,
      ContinuousOn (fun t ↦ f (Function.update x j t) u p i) (Set.Icc (xMin j) (xMax j)))
    (hdiff : ∀ x ∈ Set.Icc xMin xMax, ∀ u ∈ 𝕌, ∀ p ∈ ℙ, ∀ i j,
      DifferentiableOn ℝ (fun t ↦ f (Function.update x j t) u p i) (Set.Ioo (xMin j) (xMax j)))
    (hderiv : ∀ x ∈ Set.Icc xMin xMax, ∀ u ∈ 𝕌, ∀ p ∈ ℙ, ∀ i j,
      ∀ t ∈ Set.Ioo (xMin j) (xMax j), 0 ≤ deriv (fun s ↦ f (Function.update x j s) u p i) t) :
    IsStateMonotoneOn f (Set.Icc xMin xMax) 𝕌 ℙ :=
  fun _ hx₁ _ hx₂ hle u hu p hp i ↦ monotoneOn_Icc_of_coord_deriv_nonneg (fun x ↦ f x u p i)
    (fun x hx j ↦ hcont x hx u hu p hp i j) (fun x hx j ↦ hdiff x hx u hu p hp i j)
    (fun x hx j t ht ↦ hderiv x hx u hu p hp i j t ht) hx₁ hx₂ hle

/-- Coordinatewise directional derivative criterion for parameter monotonicity on
`Set.Icc pMin pMax`. -/
theorem isParamMonotoneOn_Icc_of_deriv_nonneg {pMin pMax : Fin n_p → ℝ}
    (hcont : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ∀ p ∈ Set.Icc pMin pMax, ∀ i l,
      ContinuousOn (fun t ↦ f x u (Function.update p l t) i) (Set.Icc (pMin l) (pMax l)))
    (hdiff : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ∀ p ∈ Set.Icc pMin pMax, ∀ i l,
      DifferentiableOn ℝ (fun t ↦ f x u (Function.update p l t) i) (Set.Ioo (pMin l) (pMax l)))
    (hderiv : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ∀ p ∈ Set.Icc pMin pMax, ∀ i l,
      ∀ t ∈ Set.Ioo (pMin l) (pMax l), 0 ≤ deriv (fun s ↦ f x u (Function.update p l s) i) t) :
    IsParamMonotoneOn f 𝕏 𝕌 (Set.Icc pMin pMax) :=
  fun _ hp₁ _ hp₂ hle x hx u hu i ↦ monotoneOn_Icc_of_coord_deriv_nonneg (fun p ↦ f x u p i)
    (fun p hp l ↦ hcont x hx u hu p hp i l) (fun p hp l ↦ hdiff x hx u hu p hp i l)
    (fun p hp l t ht ↦ hderiv x hx u hu p hp i l t ht) hp₁ hp₂ hle

end MonotoneSystems

/-! ### 2. Mixed-Monotonicity and Decomposition Functions -/

section DecompositionFunctions

variable {n_x n_u n_p n_y : ℕ}
  {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
  {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
    (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
  {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}

/-- A map `d` is a *decomposition function* for `f` on `(𝕏, 𝕌, ℙ)` if it is continuous on
`𝕏 ×ˢ ℙ ×ˢ 𝕌 ×ˢ 𝕏 ×ˢ ℙ`, satisfies `f x u p = d x p u x p`, is monotone in `(x₁, p₁)`, and is
antitone in `(x₂, p₂)`. -/
def IsDecompositionFun (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) : Prop :=
  ContinuousOn (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) × (Fin n_u → ℝ) ×
      (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ d q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (𝕏 ×ˢ ℙ ×ˢ 𝕌 ×ˢ 𝕏 ×ˢ ℙ) ∧
    (∀ u ∈ 𝕌, ∀ x ∈ 𝕏, ∀ p ∈ ℙ, f x u p = d x p u x p) ∧
    (∀ x₁ ∈ 𝕏, ∀ x₁' ∈ 𝕏, ∀ x₂ ∈ 𝕏, x₁ ≤ x₁' → ∀ p₁ ∈ ℙ, ∀ p₁' ∈ ℙ, ∀ p₂ ∈ ℙ, p₁ ≤ p₁' →
      ∀ u ∈ 𝕌, d x₁ p₁ u x₂ p₂ ≤ d x₁' p₁' u x₂ p₂) ∧
    (∀ x₁ ∈ 𝕏, ∀ x₂ ∈ 𝕏, ∀ x₂' ∈ 𝕏, x₂ ≤ x₂' → ∀ p₁ ∈ ℙ, ∀ p₂ ∈ ℙ, ∀ p₂' ∈ ℙ, p₂ ≤ p₂' →
      ∀ u ∈ 𝕌, d x₁ p₁ u x₂' p₂' ≤ d x₁ p₁ u x₂ p₂)

/-- Definitional unfolding of `Dynamics.IsDecompositionFun`. -/
theorem isDecompositionFun_def
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsDecompositionFun f d 𝕏 𝕌 ℙ =
      (ContinuousOn (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) × (Fin n_u → ℝ) ×
          (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ d q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
          (𝕏 ×ˢ ℙ ×ˢ 𝕌 ×ˢ 𝕏 ×ˢ ℙ) ∧
        (∀ u ∈ 𝕌, ∀ x ∈ 𝕏, ∀ p ∈ ℙ, f x u p = d x p u x p) ∧
        (∀ x₁ ∈ 𝕏, ∀ x₁' ∈ 𝕏, ∀ x₂ ∈ 𝕏, x₁ ≤ x₁' → ∀ p₁ ∈ ℙ, ∀ p₁' ∈ ℙ, ∀ p₂ ∈ ℙ, p₁ ≤ p₁' →
          ∀ u ∈ 𝕌, d x₁ p₁ u x₂ p₂ ≤ d x₁' p₁' u x₂ p₂) ∧
        (∀ x₁ ∈ 𝕏, ∀ x₂ ∈ 𝕏, ∀ x₂' ∈ 𝕏, x₂ ≤ x₂' → ∀ p₁ ∈ ℙ, ∀ p₂ ∈ ℙ, ∀ p₂' ∈ ℙ, p₂ ≤ p₂' →
          ∀ u ∈ 𝕌, d x₁ p₁ u x₂' p₂' ≤ d x₁ p₁ u x₂ p₂)) := by rfl

/-- Characterization of `Dynamics.IsDecompositionFun`. -/
theorem isDecompositionFun_iff : IsDecompositionFun f d 𝕏 𝕌 ℙ ↔
    ContinuousOn (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) × (Fin n_u → ℝ) ×
        (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ d q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
        (𝕏 ×ˢ ℙ ×ˢ 𝕌 ×ˢ 𝕏 ×ˢ ℙ) ∧
      (∀ u ∈ 𝕌, ∀ x ∈ 𝕏, ∀ p ∈ ℙ, f x u p = d x p u x p) ∧
      (∀ x₁ ∈ 𝕏, ∀ x₁' ∈ 𝕏, ∀ x₂ ∈ 𝕏, x₁ ≤ x₁' → ∀ p₁ ∈ ℙ, ∀ p₁' ∈ ℙ, ∀ p₂ ∈ ℙ, p₁ ≤ p₁' →
        ∀ u ∈ 𝕌, d x₁ p₁ u x₂ p₂ ≤ d x₁' p₁' u x₂ p₂) ∧
      (∀ x₁ ∈ 𝕏, ∀ x₂ ∈ 𝕏, ∀ x₂' ∈ 𝕏, x₂ ≤ x₂' → ∀ p₁ ∈ ℙ, ∀ p₂ ∈ ℙ, ∀ p₂' ∈ ℙ, p₂ ≤ p₂' →
        ∀ u ∈ 𝕌, d x₁ p₁ u x₂' p₂' ≤ d x₁ p₁ u x₂ p₂) := Iff.rfl

/-- Continuity projection from `Dynamics.IsDecompositionFun`. -/
theorem IsDecompositionFun.continuousOn (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ) :
    ContinuousOn (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) × (Fin n_u → ℝ) ×
        (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ d q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (𝕏 ×ˢ ℙ ×ˢ 𝕌 ×ˢ 𝕏 ×ˢ ℙ) := hd.1

/-- Diagonal agreement projection from `Dynamics.IsDecompositionFun`. -/
theorem IsDecompositionFun.diag (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ)
    {u : Fin n_u → ℝ} (hu : u ∈ 𝕌) {x : Fin n_x → ℝ} (hx : x ∈ 𝕏) {p : Fin n_p → ℝ} (hp : p ∈ ℙ) :
    f x u p = d x p u x p := hd.2.1 u hu x hx p hp

/-- Left-argument monotonicity projection from `Dynamics.IsDecompositionFun`. -/
theorem IsDecompositionFun.mono_left (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ)
    {x₁ x₁' x₂ : Fin n_x → ℝ} (hx₁ : x₁ ∈ 𝕏) (hx₁' : x₁' ∈ 𝕏) (hx₂ : x₂ ∈ 𝕏) (hx : x₁ ≤ x₁')
    {p₁ p₁' p₂ : Fin n_p → ℝ} (hp₁ : p₁ ∈ ℙ) (hp₁' : p₁' ∈ ℙ) (hp₂ : p₂ ∈ ℙ) (hp : p₁ ≤ p₁')
    {u : Fin n_u → ℝ} (hu : u ∈ 𝕌) : d x₁ p₁ u x₂ p₂ ≤ d x₁' p₁' u x₂ p₂ :=
  hd.2.2.1 x₁ hx₁ x₁' hx₁' x₂ hx₂ hx p₁ hp₁ p₁' hp₁' p₂ hp₂ hp u hu

/-- Right-argument antitonicity projection from `Dynamics.IsDecompositionFun`. -/
theorem IsDecompositionFun.anti_right (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ)
    {x₁ x₂ x₂' : Fin n_x → ℝ} (hx₁ : x₁ ∈ 𝕏) (hx₂ : x₂ ∈ 𝕏) (hx₂' : x₂' ∈ 𝕏) (hx : x₂ ≤ x₂')
    {p₁ p₂ p₂' : Fin n_p → ℝ} (hp₁ : p₁ ∈ ℙ) (hp₂ : p₂ ∈ ℙ) (hp₂' : p₂' ∈ ℙ) (hp : p₂ ≤ p₂')
    {u : Fin n_u → ℝ} (hu : u ∈ 𝕌) : d x₁ p₁ u x₂' p₂' ≤ d x₁ p₁ u x₂ p₂ :=
  hd.2.2.2 x₁ hx₁ x₂ hx₂ x₂' hx₂' hx p₁ hp₁ p₂ hp₂ p₂' hp₂' hp u hu

/-- Mixed-monotone reachable set bound: `f x u p ∈ Set.Icc (d xL pL u xU pU) (d xU pU u xL pL)`. -/
theorem apply_mem_Icc_of_isDecompositionFun (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ)
    {xL xU x : Fin n_x → ℝ} {u : Fin n_u → ℝ} {pL pU p : Fin n_p → ℝ}
    (h𝕏 : Set.Icc xL xU ⊆ 𝕏) (hℙ : Set.Icc pL pU ⊆ ℙ)
    (hx : x ∈ Set.Icc xL xU) (hu : u ∈ 𝕌) (hp : p ∈ Set.Icc pL pU) :
    f x u p ∈ Set.Icc (d xL pL u xU pU) (d xU pU u xL pL) := by
  have hxL := h𝕏 (Set.left_mem_Icc.mpr (hx.1.trans hx.2))
  have hxU := h𝕏 (Set.right_mem_Icc.mpr (hx.1.trans hx.2))
  have hpL := hℙ (Set.left_mem_Icc.mpr (hp.1.trans hp.2))
  have hpU := hℙ (Set.right_mem_Icc.mpr (hp.1.trans hp.2))
  exact ⟨(hd.mono_left hxL (h𝕏 hx) hxU hx.1 hpL (hℙ hp) hpU hp.1 hu).trans
      ((hd.anti_right (h𝕏 hx) (h𝕏 hx) hxU hx.2 (hℙ hp) (hℙ hp) hpU hp.2 hu).trans
        (le_of_eq (hd.diag hu (h𝕏 hx) (hℙ hp)).symm)),
    (le_of_eq (hd.diag hu (h𝕏 hx) (hℙ hp))).trans
      ((hd.mono_left (h𝕏 hx) hxU (h𝕏 hx) hx.2 (hℙ hp) hpU (hℙ hp) hp.2 hu).trans
        (hd.anti_right hxU hxL (h𝕏 hx) hx.1 hpU hpL (hℙ hp) hp.1 hu))⟩

/-- Any continuous monotone map `f` on `(𝕏, 𝕌, ℙ)` is its own decomposition function. -/
theorem IsDecompositionFun.of_isMonotoneSystemOn (hf : IsMonotoneSystemOn f 𝕏 𝕌 ℙ)
    (hcont : ContinuousOn
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2)
      (𝕏 ×ˢ 𝕌 ×ˢ ℙ)) :
    IsDecompositionFun f (fun x p u _ _ ↦ f x u p) 𝕏 𝕌 ℙ :=
  ⟨hcont.comp (by fun_prop : Continuous (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) ×
      (Fin n_u → ℝ) × (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ (q.1, q.2.2.1, q.2.1))).continuousOn
      fun _ hq ↦ ⟨hq.1, hq.2.2.1, hq.2.1⟩,
   fun _ _ _ _ _ _ ↦ rfl,
   fun x₁ hx₁ x₁' hx₁' _ _ hx p₁ hp₁ p₁' hp₁' _ _ hp u hu ↦
     (hf.stateMono x₁ hx₁ x₁' hx₁' hx u hu p₁ hp₁).trans
       (hf.paramMono p₁ hp₁ p₁' hp₁' hp x₁' hx₁' u hu),
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩

end DecompositionFunctions

/-! ### 3. Linear Splitting, Termwise Calculus, and Box Containment -/

section CalculusAndBoxes
open Matrix

variable {n_x n_u n_p n_y : ℕ}

/-- Entrywise positive part `max (M i j) 0` of a real matrix `M`. -/
def posPartMat {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ := Matrix.of fun i j ↦ max (M i j) 0

/-- Definitional unfolding of `Dynamics.posPartMat`. -/
theorem posPartMat_def {m n : Type*} (M : Matrix m n ℝ) :
    posPartMat M = Matrix.of (fun i j ↦ max (M i j) 0) := by rfl

/-- Entrywise evaluation of `Dynamics.posPartMat`. -/
@[simp, grind =] lemma posPartMat_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    posPartMat M i j = max (M i j) 0 := by rfl

/-- Entrywise negative part `min (M i j) 0` of a real matrix `M`. -/
def negPartMat {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ := Matrix.of fun i j ↦ min (M i j) 0

/-- Definitional unfolding of `Dynamics.negPartMat`. -/
theorem negPartMat_def {m n : Type*} (M : Matrix m n ℝ) :
    negPartMat M = Matrix.of (fun i j ↦ min (M i j) 0) := by rfl

/-- Entrywise evaluation of `Dynamics.negPartMat`. -/
@[simp, grind =] lemma negPartMat_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    negPartMat M i j = min (M i j) 0 := by rfl

/-- Exact matrix splitting `posPartMat M + negPartMat M = M`. -/
@[simp] theorem posPartMat_add_negPartMat {m n : Type*} (M : Matrix m n ℝ) :
    posPartMat M + negPartMat M = M := by ext i j; simp [max_add_min]

/-- Entrywise nonnegativity of `Dynamics.posPartMat M`. -/
theorem posPartMat_nonneg {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ posPartMat M i j := le_max_right (M i j) 0

/-- Entrywise nonpositivity of `Dynamics.negPartMat M`. -/
theorem negPartMat_nonpos {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    negPartMat M i j ≤ 0 := min_le_right (M i j) 0

private lemma nonneg_mulVec_mono {m n : Type*} [Fintype n] {M : Matrix m n ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {x₁ x₂ : n → ℝ} (hx : x₁ ≤ x₂) : M *ᵥ x₁ ≤ M *ᵥ x₂ := fun i ↦
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (hM i j)

private lemma nonpos_mulVec_anti {m n : Type*} [Fintype n] {M : Matrix m n ℝ}
    (hM : ∀ i j, M i j ≤ 0) {x₁ x₂ : n → ℝ} (hx : x₁ ≤ x₂) : M *ᵥ x₂ ≤ M *ᵥ x₁ := fun i ↦
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonpos_left (hx j) (hM i j)

/-- Any entrywise nonnegative/nonpositive splitting `A = Apos + Aneg`, `E = Epos + Eneg` induces
an affine decomposition function for `f x u p = A *ᵥ x + B *ᵥ u + E *ᵥ p`. -/
theorem isDecompositionFun_linearSplit
    {A Apos Aneg : Matrix (Fin n_y) (Fin n_x) ℝ}
    {B : Matrix (Fin n_y) (Fin n_u) ℝ}
    {E Epos Eneg : Matrix (Fin n_y) (Fin n_p) ℝ}
    (hA : Apos + Aneg = A) (hApos : ∀ i j, 0 ≤ Apos i j) (hAneg : ∀ i j, Aneg i j ≤ 0)
    (hE : Epos + Eneg = E) (hEpos : ∀ i l, 0 ≤ Epos i l) (hEneg : ∀ i l, Eneg i l ≤ 0)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsDecompositionFun (fun x u p ↦ A *ᵥ x + B *ᵥ u + E *ᵥ p)
      (fun x₁ p₁ u x₂ p₂ ↦ Apos *ᵥ x₁ + Aneg *ᵥ x₂ + Epos *ᵥ p₁ + Eneg *ᵥ p₂ + B *ᵥ u)
      𝕏 𝕌 ℙ := by
  refine ⟨Continuous.continuousOn (continuous_pi fun i ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]; fun_prop), ?_, ?_, ?_⟩
  · intro u _ x _ p _
    have hAx : Apos *ᵥ x + Aneg *ᵥ x = A *ᵥ x := by rw [← Matrix.add_mulVec, hA]
    have hEp : Epos *ᵥ p + Eneg *ᵥ p = E *ᵥ p := by rw [← Matrix.add_mulVec, hE]
    calc A *ᵥ x + B *ᵥ u + E *ᵥ p = A *ᵥ x + E *ᵥ p + B *ᵥ u := by abel
      _ = (Apos *ᵥ x + Aneg *ᵥ x) + (Epos *ᵥ p + Eneg *ᵥ p) + B *ᵥ u := by rw [hAx, hEp]
      _ = Apos *ᵥ x + Aneg *ᵥ x + Epos *ᵥ p + Eneg *ᵥ p + B *ᵥ u := by abel
  · intro x₁ _ x₁' _ x₂ _ hx p₁ _ p₁' _ p₂ _ hp u _
    exact add_le_add (add_le_add (add_le_add
      (add_le_add (nonneg_mulVec_mono hApos hx) le_rfl)
      (nonneg_mulVec_mono hEpos hp)) le_rfl) le_rfl
  · intro x₁ _ x₂ _ x₂' _ hx p₁ _ p₂ _ p₂' _ hp u _
    exact add_le_add (add_le_add (add_le_add
      (add_le_add le_rfl (nonpos_mulVec_anti hAneg hx)) le_rfl)
      (nonpos_mulVec_anti hEneg hp)) le_rfl

/-- Canonical affine decomposition function for `f x u p = A *ᵥ x + B *ᵥ u + E *ᵥ p`. -/
def linearDecompFun (A : Matrix (Fin n_y) (Fin n_x) ℝ) (B : Matrix (Fin n_y) (Fin n_u) ℝ)
    (E : Matrix (Fin n_y) (Fin n_p) ℝ) (x₁ : Fin n_x → ℝ) (p₁ : Fin n_p → ℝ)
    (u : Fin n_u → ℝ) (x₂ : Fin n_x → ℝ) (p₂ : Fin n_p → ℝ) : Fin n_y → ℝ :=
  posPartMat A *ᵥ x₁ + negPartMat A *ᵥ x₂ + posPartMat E *ᵥ p₁ + negPartMat E *ᵥ p₂ + B *ᵥ u

/-- Definitional unfolding of `Dynamics.linearDecompFun`. -/
theorem linearDecompFun_def (A : Matrix (Fin n_y) (Fin n_x) ℝ)
    (B : Matrix (Fin n_y) (Fin n_u) ℝ) (E : Matrix (Fin n_y) (Fin n_p) ℝ) :
    linearDecompFun A B E = fun x₁ p₁ u x₂ p₂ ↦
      posPartMat A *ᵥ x₁ + negPartMat A *ᵥ x₂ +
        posPartMat E *ᵥ p₁ + negPartMat E *ᵥ p₂ + B *ᵥ u := by rfl

/-- Pointwise evaluation of `Dynamics.linearDecompFun`. -/
@[simp, grind =] lemma linearDecompFun_apply (A : Matrix (Fin n_y) (Fin n_x) ℝ)
    (B : Matrix (Fin n_y) (Fin n_u) ℝ) (E : Matrix (Fin n_y) (Fin n_p) ℝ)
    (x₁ : Fin n_x → ℝ) (p₁ : Fin n_p → ℝ) (u : Fin n_u → ℝ)
    (x₂ : Fin n_x → ℝ) (p₂ : Fin n_p → ℝ) :
    linearDecompFun A B E x₁ p₁ u x₂ p₂ =
      posPartMat A *ᵥ x₁ + negPartMat A *ᵥ x₂ +
        posPartMat E *ᵥ p₁ + negPartMat E *ᵥ p₂ + B *ᵥ u := by rfl

/-- `Dynamics.linearDecompFun A B E` is a decomposition function for `A *ᵥ x + B *ᵥ u + E *ᵥ p`. -/
theorem isDecompositionFun_linearDecompFun (A : Matrix (Fin n_y) (Fin n_x) ℝ)
    (B : Matrix (Fin n_y) (Fin n_u) ℝ) (E : Matrix (Fin n_y) (Fin n_p) ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsDecompositionFun (fun x u p ↦ A *ᵥ x + B *ᵥ u + E *ᵥ p)
      (linearDecompFun A B E) 𝕏 𝕌 ℙ :=
  isDecompositionFun_linearSplit (posPartMat_add_negPartMat A) (posPartMat_nonneg A)
    (negPartMat_nonpos A) (posPartMat_add_negPartMat E) (posPartMat_nonneg E)
    (negPartMat_nonpos E) 𝕏 𝕌 ℙ

/-- Pointwise sum of two decomposition functions is a decomposition function for the sum. -/
theorem IsDecompositionFun.add
    {f₁ f₂ : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {d₁ d₂ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hd₁ : IsDecompositionFun f₁ d₁ 𝕏 𝕌 ℙ) (hd₂ : IsDecompositionFun f₂ d₂ 𝕏 𝕌 ℙ) :
    IsDecompositionFun (fun x u p ↦ f₁ x u p + f₂ x u p)
      (fun x₁ p₁ u x₂ p₂ ↦ d₁ x₁ p₁ u x₂ p₂ + d₂ x₁ p₁ u x₂ p₂) 𝕏 𝕌 ℙ :=
  ⟨hd₁.continuousOn.add hd₂.continuousOn,
   fun u hu x hx p hp ↦ by dsimp only; rw [hd₁.diag hu hx hp, hd₂.diag hu hx hp],
   fun _ hx₁ _ hx₁' _ hx₂ hx _ hp₁ _ hp₁' _ hp₂ hp _ hu ↦ add_le_add
     (hd₁.mono_left hx₁ hx₁' hx₂ hx hp₁ hp₁' hp₂ hp hu)
     (hd₂.mono_left hx₁ hx₁' hx₂ hx hp₁ hp₁' hp₂ hp hu),
   fun _ hx₁ _ hx₂ _ hx₂' hx _ hp₁ _ hp₂ _ hp₂' hp _ hu ↦ add_le_add
     (hd₁.anti_right hx₁ hx₂ hx₂' hx hp₁ hp₂ hp₂' hp hu)
     (hd₂.anti_right hx₁ hx₂ hx₂' hx hp₁ hp₂ hp₂' hp hu)⟩

/-- Nonnegative scalar multiplication preserves decomposition functions. -/
theorem IsDecompositionFun.const_smul_nonneg
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ) {c : ℝ} (hc : 0 ≤ c) :
    IsDecompositionFun (fun x u p ↦ c • f x u p)
      (fun x₁ p₁ u x₂ p₂ ↦ c • d x₁ p₁ u x₂ p₂) 𝕏 𝕌 ℙ :=
  ⟨hd.continuousOn.const_smul c,
   fun u hu x hx p hp ↦ by dsimp only; rw [hd.diag hu hx hp],
   fun _ hx₁ _ hx₁' _ hx₂ hx _ hp₁ _ hp₁' _ hp₂ hp _ hu ↦
     smul_le_smul_of_nonneg_left (hd.mono_left hx₁ hx₁' hx₂ hx hp₁ hp₁' hp₂ hp hu) hc,
   fun _ hx₁ _ hx₂ _ hx₂' hx _ hp₁ _ hp₂ _ hp₂' hp _ hu ↦
     smul_le_smul_of_nonneg_left (hd.anti_right hx₁ hx₂ hx₂' hx hp₁ hp₂ hp₂' hp hu) hc⟩

/-- Coordinatewise product of two nonnegative decomposition functions on `(𝕏, 𝕌, ℙ)`. -/
theorem IsDecompositionFun.mul_nonneg
    {f₁ f₂ : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {d₁ d₂ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hd₁ : IsDecompositionFun f₁ d₁ 𝕏 𝕌 ℙ) (hd₂ : IsDecompositionFun f₂ d₂ 𝕏 𝕌 ℙ)
    (h₁ : ∀ x₁ ∈ 𝕏, ∀ p₁ ∈ ℙ, ∀ u ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ p₂ ∈ ℙ, 0 ≤ d₁ x₁ p₁ u x₂ p₂)
    (h₂ : ∀ x₁ ∈ 𝕏, ∀ p₁ ∈ ℙ, ∀ u ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ p₂ ∈ ℙ, 0 ≤ d₂ x₁ p₁ u x₂ p₂) :
    IsDecompositionFun (fun x u p ↦ f₁ x u p * f₂ x u p)
      (fun x₁ p₁ u x₂ p₂ ↦ d₁ x₁ p₁ u x₂ p₂ * d₂ x₁ p₁ u x₂ p₂) 𝕏 𝕌 ℙ :=
  ⟨hd₁.continuousOn.mul hd₂.continuousOn,
   fun u hu x hx p hp ↦ by
     ext i; simp only [Pi.mul_apply]; rw [hd₁.diag hu hx hp, hd₂.diag hu hx hp],
   fun x₁ hx₁ x₁' hx₁' x₂ hx₂ hx p₁ hp₁ p₁' hp₁' p₂ hp₂ hp u hu i ↦ mul_le_mul
     (hd₁.mono_left hx₁ hx₁' hx₂ hx hp₁ hp₁' hp₂ hp hu i)
     (hd₂.mono_left hx₁ hx₁' hx₂ hx hp₁ hp₁' hp₂ hp hu i)
     (h₂ x₁ hx₁ p₁ hp₁ u hu x₂ hx₂ p₂ hp₂ i)
     (h₁ x₁' hx₁' p₁' hp₁' u hu x₂ hx₂ p₂ hp₂ i),
   fun x₁ hx₁ x₂ hx₂ x₂' hx₂' hx p₁ hp₁ p₂ hp₂ p₂' hp₂' hp u hu i ↦ mul_le_mul
     (hd₁.anti_right hx₁ hx₂ hx₂' hx hp₁ hp₂ hp₂' hp hu i)
     (hd₂.anti_right hx₁ hx₂ hx₂' hx hp₁ hp₂ hp₂' hp hu i)
     (h₂ x₁ hx₁ p₁ hp₁ u hu x₂' hx₂' p₂' hp₂' i)
     (h₁ x₁ hx₁ p₁ hp₁ u hu x₂ hx₂ p₂ hp₂ i)⟩

/-- Coordinatewise quotient of a nonnegative numerator decomposition `d₁` by a strictly positive
denominator decomposition `d₂` (with swapped endpoints in the denominator). -/
theorem IsDecompositionFun.div_pos
    {f₁ f₂ : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {d₁ d₂ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hd₁ : IsDecompositionFun f₁ d₁ 𝕏 𝕌 ℙ) (hd₂ : IsDecompositionFun f₂ d₂ 𝕏 𝕌 ℙ)
    (h₁ : ∀ x₁ ∈ 𝕏, ∀ p₁ ∈ ℙ, ∀ u ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ p₂ ∈ ℙ, 0 ≤ d₁ x₁ p₁ u x₂ p₂)
    (h₂ : ∀ x₁ ∈ 𝕏, ∀ p₁ ∈ ℙ, ∀ u ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ p₂ ∈ ℙ, ∀ i, 0 < d₂ x₁ p₁ u x₂ p₂ i) :
    IsDecompositionFun (fun x u p ↦ f₁ x u p / f₂ x u p)
      (fun x₁ p₁ u x₂ p₂ ↦ d₁ x₁ p₁ u x₂ p₂ / d₂ x₂ p₂ u x₁ p₁) 𝕏 𝕌 ℙ := by
  have hswap : ContinuousOn (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) × (Fin n_u → ℝ) ×
      (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ d₂ q.2.2.2.1 q.2.2.2.2 q.2.2.1 q.1 q.2.1)
      (𝕏 ×ˢ ℙ ×ˢ 𝕌 ×ˢ 𝕏 ×ˢ ℙ) :=
    hd₂.continuousOn.comp (by fun_prop : Continuous (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) ×
        (Fin n_u → ℝ) × (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦
        (q.2.2.2.1, q.2.2.2.2, q.2.2.1, q.1, q.2.1))).continuousOn
      fun _ hq ↦ ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.2.1, hq.1, hq.2.1⟩
  refine ⟨continuousOn_pi.2 fun i ↦
      ((continuous_apply i).comp_continuousOn hd₁.continuousOn).div
      ((continuous_apply i).comp_continuousOn hswap) (fun q hq ↦
        (h₂ q.2.2.2.1 hq.2.2.2.1 q.2.2.2.2 hq.2.2.2.2 q.2.2.1 hq.2.2.1
          q.1 hq.1 q.2.1 hq.2.1 i).ne'),
    fun u hu x hx p hp ↦ by
      ext i; simp only [Pi.div_apply]; rw [hd₁.diag hu hx hp, hd₂.diag hu hx hp],
    fun x₁ hx₁ x₁' hx₁' x₂ hx₂ hx p₁ hp₁ p₁' hp₁' p₂ hp₂ hp u hu i ↦ ?_,
    fun x₁ hx₁ x₂ hx₂ x₂' hx₂' hx p₁ hp₁ p₂ hp₂ p₂' hp₂' hp u hu i ↦ ?_⟩
  · exact div_le_div₀ (h₁ x₁' hx₁' p₁' hp₁' u hu x₂ hx₂ p₂ hp₂ i)
      (hd₁.mono_left hx₁ hx₁' hx₂ hx hp₁ hp₁' hp₂ hp hu i)
      (h₂ x₂ hx₂ p₂ hp₂ u hu x₁' hx₁' p₁' hp₁' i)
      (hd₂.anti_right hx₂ hx₁ hx₁' hx hp₂ hp₁ hp₁' hp hu i)
  · exact div_le_div₀ (h₁ x₁ hx₁ p₁ hp₁ u hu x₂ hx₂ p₂ hp₂ i)
      (hd₁.anti_right hx₁ hx₂ hx₂' hx hp₁ hp₂ hp₂' hp hu i)
      (h₂ x₂ hx₂ p₂ hp₂ u hu x₁ hx₁ p₁ hp₁ i)
      (hd₂.mono_left hx₂ hx₂' hx₁ hx hp₂ hp₂' hp₁ hp hu i)

/-- Extreme vertex of `Set.Icc xL xU` selected by boolean mask `σ`. -/
def boxCorner {n : ℕ} (xL xU : Fin n → ℝ) (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if σ i then xU i else xL i

/-- Definitional unfolding of `Dynamics.boxCorner`. -/
theorem boxCorner_def {n : ℕ} (xL xU : Fin n → ℝ) (σ : Fin n → Bool) :
    boxCorner xL xU σ = fun i ↦ if σ i then xU i else xL i := by rfl

/-- Coordinatewise evaluation of `Dynamics.boxCorner`. -/
@[simp, grind =] lemma boxCorner_apply {n : ℕ} (xL xU : Fin n → ℝ) (σ : Fin n → Bool) (i : Fin n) :
    boxCorner xL xU σ i = if σ i then xU i else xL i := by rfl

/-- Every extreme vertex `Dynamics.boxCorner xL xU σ` belongs to `Set.Icc xL xU` when `xL ≤ xU`. -/
theorem boxCorner_mem_Icc {n : ℕ} {xL xU : Fin n → ℝ} (hx : xL ≤ xU) (σ : Fin n → Bool) :
    boxCorner xL xU σ ∈ Set.Icc xL xU :=
  ⟨fun i ↦ by simp only [boxCorner_apply]; cases σ i <;> [exact le_rfl; exact hx i],
   fun i ↦ by simp only [boxCorner_apply]; cases σ i <;> [exact hx i; exact le_rfl]⟩

/-- Vertex characterization of hyperrectangle containment in convex sets: for convex `𝕏` and
`xL ≤ xU`, `Set.Icc xL xU ⊆ 𝕏 ↔ ∀ σ, boxCorner xL xU σ ∈ 𝕏`. -/
theorem Icc_subset_convex_iff_forall_boxCorner {n : ℕ} {𝕏 : Set (Fin n → ℝ)}
    (h𝕏 : Convex ℝ 𝕏) {xL xU : Fin n → ℝ} (hx : xL ≤ xU) :
    Set.Icc xL xU ⊆ 𝕏 ↔ ∀ σ : Fin n → Bool, boxCorner xL xU σ ∈ 𝕏 := by
  refine ⟨fun hsub σ ↦ hsub (boxCorner_mem_Icc hx σ), fun hvert x hx_mem ↦ ?_⟩
  let hybrid : ℕ → (Fin n → Bool) → Fin n → ℝ :=
    fun k σ j ↦ if j.val < k then x j else boxCorner xL xU σ j
  have hstep : ∀ k ≤ n, ∀ σ : Fin n → Bool, hybrid k σ ∈ 𝕏 := by
    intro k hk; induction k with
    | zero => intro σ; exact (by ext j; simp [hybrid] : hybrid 0 σ = boxCorner xL xU σ) ▸ hvert σ
    | succ k ih =>
      intro σ; let j₀ : Fin n := ⟨k, hk⟩
      let σU := Function.update σ j₀ true; let σL := Function.update σ j₀ false
      have hvU := ih (Nat.le_of_succ_le hk) σU; have hvL := ih (Nat.le_of_succ_le hk) σL
      rcases eq_or_lt_of_le (hx j₀) with heq_j | hlt_j
      · have heq : hybrid (k + 1) σ = hybrid k σU := by
          ext j; by_cases hj : j = j₀
          · subst hj; have hxj : x j₀ = xU j₀ := le_antisymm (hx_mem.2 j₀) (heq_j ▸ hx_mem.1 j₀)
            simp [hybrid, j₀, σU, hxj]
          · have hjne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
            have hlt_iff : (j.val < k + 1) ↔ (j.val < k) := by omega
            simp [hybrid, hlt_iff, σU, Function.update_of_ne hj]
        exact heq ▸ hvU
      · have hdenom : 0 < xU j₀ - xL j₀ := sub_pos.mpr hlt_j
        let t : ℝ := (x j₀ - xL j₀) / (xU j₀ - xL j₀)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx_mem.1 j₀)) hdenom.le
        have h1mt : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hdenom]; linarith [hx_mem.2 j₀]
        have hcomb : t • hybrid k σU + (1 - t) • hybrid k σL = hybrid (k + 1) σ := by
          ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; by_cases hj : j = j₀
          · subst hj; simp only [hybrid, j₀, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false,
              boxCorner_apply, σU, σL, Function.update_self, Bool.false_eq_true]
            dsimp [t]; field_simp [hdenom.ne']; ring
          · have hjne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
            have hlt_iff : (j.val < k + 1) ↔ (j.val < k) := by omega
            dsimp [hybrid]; rw [if_congr hlt_iff rfl rfl]
            simp only [boxCorner_apply, σU, σL, Function.update_of_ne hj]; split_ifs <;> ring
        exact hcomb ▸ h𝕏 hvU hvL ht0 h1mt (add_sub_cancel t 1)
  exact (by ext j; exact ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h :
    hybrid n (fun _ ↦ true) = x) ▸ hstep n le_rfl (fun _ ↦ true)

/-- Polyhedral hyperrectangle containment: for `xL ≤ xU`, `Set.Icc xL xU ⊆ {x | C *ᵥ x ≤ q} ↔
posPartMat C *ᵥ xU + negPartMat C *ᵥ xL ≤ q`. -/
theorem Icc_subset_polyhedron_iff {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ)
    {xL xU : Fin n → ℝ} (hx : xL ≤ xU) :
    Set.Icc xL xU ⊆ {x | C *ᵥ x ≤ q} ↔
      posPartMat C *ᵥ xU + negPartMat C *ᵥ xL ≤ q := by
  constructor
  · intro hsub i; let v : Fin n → ℝ := boxCorner xL xU (fun j ↦ decide (0 ≤ C i j))
    have hCv : (C *ᵥ v) i ≤ q i := hsub (boxCorner_mem_Icc hx _) i
    have heq : (posPartMat C *ᵥ xU + negPartMat C *ᵥ xL) i = (C *ᵥ v) i := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [v]; by_cases hC : 0 ≤ C i j
      · simp [hC]
      · have hClt : C i j < 0 := not_le.mp hC
        simp [hC, max_eq_right hClt.le, min_eq_left hClt.le]
    exact heq ▸ hCv
  · intro hle x hx_mem
    have hC : C *ᵥ x = posPartMat C *ᵥ x + negPartMat C *ᵥ x := by
      rw [← Matrix.add_mulVec, posPartMat_add_negPartMat]
    rw [Set.mem_ofPred_eq, hC]
    exact (add_le_add (nonneg_mulVec_mono (posPartMat_nonneg C) hx_mem.2)
      (nonpos_mulVec_anti (negPartMat_nonpos C) hx_mem.1)).trans hle

end CalculusAndBoxes

/-! ### 4. Concrete Examples -/

section Examples

/-- Concrete `Fin 2` nonlinear mixed-monotone system on `𝕏 = {x | 0 ≤ x}` admitting an explicit
polynomial decomposition function while failing state and system monotonicity. -/
theorem exists_fin2_nonlinear_isDecompositionFun_not_isMonotoneSystemOn :
    ∃ (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (d : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) →
        (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (𝕏 : Set (Fin 2 → ℝ)),
      IsDecompositionFun f d 𝕏 Set.univ Set.univ ∧
        ¬ IsStateMonotoneOn f 𝕏 Set.univ Set.univ ∧
        ¬ IsMonotoneSystemOn f 𝕏 Set.univ Set.univ := by
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun x u p ↦ ![x 0 - x 1 ^ 2 + u 0 + p 0, x 0 - x 1 + p 0]
  let d : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) →
      (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun x₁ p₁ u x₂ _ ↦ ![x₁ 0 - x₂ 1 ^ 2 + u 0 + p₁ 0, x₁ 0 - x₂ 1 + p₁ 0]
  let 𝕏 : Set (Fin 2 → ℝ) := {x | 0 ≤ x}
  have hnot_sm : ¬ IsStateMonotoneOn f 𝕏 Set.univ Set.univ := by
    intro hsm
    have hle := hsm ![0, 0] (fun i ↦ by fin_cases i <;> norm_num)
      ![0, 1] (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) 0 (Set.mem_univ _) 0 (Set.mem_univ _) 0
    simp only [f, Pi.zero_apply, Matrix.cons_val_zero] at hle; norm_num at hle
  refine ⟨f, d, 𝕏, ?_, hnot_sm, fun hm ↦ hnot_sm hm.stateMono⟩
  refine ⟨Continuous.continuousOn (continuous_pi fun i ↦ by fin_cases i <;> dsimp [d] <;> fun_prop),
    fun _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩
  · intro x₁ _ x₁' _ x₂ _ hx p₁ _ p₁' _ p₂ _ hp u _ i
    fin_cases i <;> dsimp [d] <;> linarith [hx 0, hp 0]
  · intro x₁ _ x₂ hx₂ x₂' _ hx p₁ _ p₂ _ p₂' _ _ u _ i
    fin_cases i <;> dsimp [d]
    · have h0 : 0 ≤ x₂ 1 := hx₂ 1; have h1 : x₂ 1 ≤ x₂' 1 := hx 1; nlinarith
    · linarith [hx 1]

/-- Concrete `Fin 2` monotone system on `Set.Icc 0 1` certified via
`Dynamics.isStateMonotoneOn_Icc_of_deriv_nonneg` and
`Dynamics.isParamMonotoneOn_Icc_of_deriv_nonneg`. -/
theorem exists_fin2_isMonotoneSystemOn_of_deriv_witness :
    ∃ f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ),
      IsMonotoneSystemOn f (Set.Icc 0 1) Set.univ (Set.Icc 0 1) := by
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun x u p ↦ ![2 * x 0 + x 1 + u 0 + p 0, x 0 + 3 * x 1 + 2 * p 0]
  have hx_slice : ∀ (x : Fin 2 → ℝ) (u p : Fin 1 → ℝ) (i j : Fin 2),
      ∃ a b : ℝ, 0 ≤ a ∧ (fun t ↦ f (Function.update x j t) u p i) = fun t ↦ a * t + b := by
    intro x u p i j; fin_cases i <;> fin_cases j
    · exact ⟨2, x 1 + u 0 + p 0, by norm_num, by ext t; simp [f]; ring⟩
    · exact ⟨1, 2 * x 0 + u 0 + p 0, by norm_num, by ext t; simp [f]; ring⟩
    · exact ⟨1, 3 * x 1 + 2 * p 0, by norm_num, by ext t; simp [f]; ring⟩
    · exact ⟨3, x 0 + 2 * p 0, by norm_num, by ext t; simp [f]; ring⟩
  have hp_slice : ∀ (x : Fin 2 → ℝ) (u p : Fin 1 → ℝ) (i : Fin 2) (l : Fin 1),
      ∃ a b : ℝ, 0 ≤ a ∧ (fun t ↦ f x u (Function.update p l t) i) = fun t ↦ a * t + b := by
    intro x u p i l; fin_cases i <;> fin_cases l
    · exact ⟨1, 2 * x 0 + x 1 + u 0, by norm_num, by ext t; simp [f]; ring⟩
    · exact ⟨2, x 0 + 3 * x 1, by norm_num, by ext t; simp [f]; ring⟩
  refine ⟨f, ⟨?_, ?_⟩⟩
  · refine isStateMonotoneOn_Icc_of_deriv_nonneg
      (fun x _ u _ p _ i j ↦ by obtain ⟨a, b, _, hfn⟩ := hx_slice x u p i j; rw [hfn]; fun_prop)
      (fun x _ u _ p _ i j ↦ by obtain ⟨a, b, _, hfn⟩ := hx_slice x u p i j; rw [hfn]; fun_prop)
      (fun x _ u _ p _ i j t _ ↦ by
        obtain ⟨a, b, ha, hfn⟩ := hx_slice x u p i j; rw [hfn]; simpa using ha)
  · refine isParamMonotoneOn_Icc_of_deriv_nonneg
      (fun x _ u _ p _ i l ↦ by obtain ⟨a, b, _, hfn⟩ := hp_slice x u p i l; rw [hfn]; fun_prop)
      (fun x _ u _ p _ i l ↦ by obtain ⟨a, b, _, hfn⟩ := hp_slice x u p i l; rw [hfn]; fun_prop)
      (fun x _ u _ p _ i l t _ ↦ by
        obtain ⟨a, b, ha, hfn⟩ := hp_slice x u p i l; rw [hfn]; simpa using ha)

/-- Separation example for `Dynamics.boxCorner` and non-monotone dynamics when `[NeZero n]`. -/
theorem exists_nontrivial_boxCorner_separation {n : ℕ} [NeZero n] :
    ∃ xL xU : Fin n → ℝ,
      xL ≤ xU ∧
      boxCorner xL xU (fun _ ↦ false) ≠ boxCorner xL xU (fun _ ↦ true) ∧
      ¬ IsStateMonotoneOn (fun (x : Fin n → ℝ) (_ _ : Fin 1 → ℝ) ↦ -x)
        Set.univ Set.univ Set.univ := by
  refine ⟨0, 1, fun _ ↦ zero_le_one, ?_, ?_⟩
  · intro heq; have h0 := congr_fun heq 0
    simp only [boxCorner_apply, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, Pi.one_apply] at h0
    exact zero_ne_one h0
  · intro hsm
    have hle := hsm 0 (Set.mem_univ _) 1 (Set.mem_univ _) (fun _ ↦ zero_le_one)
      0 (Set.mem_univ _) 0 (Set.mem_univ _) 0
    simp only [Pi.neg_apply, neg_zero, Pi.zero_apply, Pi.one_apply] at hle; norm_num at hle

end Examples

end Dynamics
