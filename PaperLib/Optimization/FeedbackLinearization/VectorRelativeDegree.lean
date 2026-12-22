module

public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.ContinuousOn

/-!
# MIMO Vector Relative Degree and Input-Output Feedback Linearization

Differential-geometric control infrastructure for square multi-input multi-output (MIMO)
control-affine systems $\dot{x} = f(x) + \sum_{j: \mathrm{Fin}\, p} u_j g_j(x)$,
$y_i = h_i(x)$ on real normed vector spaces `E: Type*`:

1. **Decoupling matrix and drift derivative vector (`Dynamics.decouplingMatrix`,
   `Dynamics.driftIteratedVector`)**: the $p \times p$ interaction matrix
   $A(x)_{i,j} = L_{g_j} L_f^{r_i - 1} h_i(x)$ and drift vector $b(x)_i = L_f^{r_i} h_i(x)$.
2. **Vector relative degree (`Dynamics.HasVectorRelativeDegreeOn`)**: positivity $r_i > 0$,
   vanishing $L_{g_j} L_f^k h_i(x) = 0$ on $U$ for all $k < r_i - 1$, and invertibility
   `IsUnit (decouplingMatrix f g h r x)` on $U$, together with monotonicity, uniqueness on
   nonempty domains (`Dynamics.HasVectorRelativeDegreeOn.unique`), and open-neighborhood
   persistence of nonsingularity (`Dynamics.exists_isOpen_isUnit_decouplingMatrix`).
3. **MIMO feedback linearization (`Dynamics.mimoFeedbackLinearizingInput`)**: exact
   cancellation identity `Dynamics.mimoFeedbackLinearizingInput_identity` and closed-loop
   output time-derivative decoupling
   `Dynamics.iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn`,
   `Dynamics.iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn`, and
   `Dynamics.iteratedDeriv_comp_mimoFeedbackLinearizing`.
4. **Concrete non-vacuity and sharpness witnesses on `Fin 3 → ℝ`**: a 2-input 2-output system
   with vector relative degree `(2, 1)` on `{x | x 1 ≠ 0}` and a negative sharpness witness at
   `x 1 = 0`.

## Main declarations

* `Dynamics.decouplingMatrix`, `Dynamics.decouplingMatrix_def`, `Dynamics.decouplingMatrix_apply`,
  `Dynamics.driftIteratedVector`, `Dynamics.driftIteratedVector_def`,
  `Dynamics.driftIteratedVector_apply`.
* `Dynamics.HasVectorRelativeDegreeOn`, `Dynamics.hasVectorRelativeDegreeOn_def`,
  `Dynamics.hasVectorRelativeDegreeOn_iff`, `Dynamics.HasVectorRelativeDegreeOn.pos`,
  `Dynamics.HasVectorRelativeDegreeOn.lieDeriv_g_eq_zero`,
  `Dynamics.HasVectorRelativeDegreeOn.isUnit_decouplingMatrix`,
  `Dynamics.HasVectorRelativeDegreeOn.det_decouplingMatrix_ne_zero`,
  `Dynamics.HasVectorRelativeDegreeOn.mono`, `Dynamics.HasVectorRelativeDegreeOn.unique`,
  `Dynamics.exists_isOpen_isUnit_decouplingMatrix`.
* `Dynamics.mimoFeedbackLinearizingInput`, `Dynamics.mimoFeedbackLinearizingInput_def`,
  `Dynamics.mimoFeedbackLinearizingInput_identity`,
  `Dynamics.iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn`,
  `Dynamics.iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn`,
  `Dynamics.iteratedDeriv_comp_mimoFeedbackLinearizing`.
* `Dynamics.witnessMimoDrift`, `Dynamics.witnessMimoInput`, `Dynamics.witnessMimoOutput`,
  `Dynamics.witnessMimo_hasVectorRelativeDegreeOn`, `Dynamics.witnessMimo_linearizes`,
  `Dynamics.witnessMimoSharp_not_hasVectorRelativeDegreeOn`.

* Following A. Isidori, *Nonlinear Control Systems*,
  3rd ed., Springer, 1995, Section 5.1 (Definition 5.1.1 and Proposition 5.1.2):
  - `Dynamics.decouplingMatrix`,
    `Dynamics.driftIteratedVector`, `Dynamics.HasVectorRelativeDegreeOn`,
    `Dynamics.mimoFeedbackLinearizingInput`.
  - `Dynamics.HasVectorRelativeDegreeOn.mono`,
    `Dynamics.HasVectorRelativeDegreeOn.unique`, `Dynamics.exists_isOpen_isUnit_decouplingMatrix`,
    `Dynamics.mimoFeedbackLinearizingInput_identity`.
  -
    `Dynamics.iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn`,
    `Dynamics.iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn`,
    `Dynamics.iteratedDeriv_comp_mimoFeedbackLinearizing`.
  - `Dynamics.witnessMimo_hasVectorRelativeDegreeOn`,
    `Dynamics.witnessMimo_linearizes`, `Dynamics.witnessMimoSharp_not_hasVectorRelativeDegreeOn`.

## References

* Mirko Mizzoni, Pieter van Goor, Antonio Franchi, *Unified Feedback Linearization for Nonlinear
  Systems with Dexterous and Energy-Saving Modes*, arXiv:2502.20524 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff Matrix Topology

namespace Dynamics

section VectorRelativeDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $p \times p$ decoupling (interaction) matrix $A(x)$ associated with drift `f`, input
vector fields `g : Fin p → E → E`, outputs `h : Fin p → E → ℝ`, and relative-degree tuple
`r : Fin p → ℕ`, with `(i, j)` entry $L_{g_j} L_f^{r_i - 1} h_i(x)$. -/
noncomputable def decouplingMatrix {p : ℕ} (f : E → E) (g : Fin p → E → E)
    (h : Fin p → E → ℝ) (r : Fin p → ℕ) (x : E) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ lieDeriv (g j) (iteratedLieDeriv f (r i - 1) (h i)) x

/-- Definitional unfolding of `Dynamics.decouplingMatrix`. -/
theorem decouplingMatrix_def {p : ℕ} (f : E → E) (g : Fin p → E → E)
    (h : Fin p → E → ℝ) (r : Fin p → ℕ) (x : E) :
    decouplingMatrix f g h r x =
      Matrix.of fun i j ↦ lieDeriv (g j) (iteratedLieDeriv f (r i - 1) (h i)) x := rfl

/-- Entrywise evaluation of `Dynamics.decouplingMatrix`. -/
@[simp, grind =]
theorem decouplingMatrix_apply {p : ℕ} (f : E → E) (g : Fin p → E → E)
    (h : Fin p → E → ℝ) (r : Fin p → ℕ) (x : E) (i j : Fin p) :
    decouplingMatrix f g h r x i j =
      lieDeriv (g j) (iteratedLieDeriv f (r i - 1) (h i)) x := rfl

/-- The drift derivative vector $b(x) \in \mathbb{R}^p$ with $i$-th component
$L_f^{r_i} h_i(x)$. -/
noncomputable def driftIteratedVector {p : ℕ} (f : E → E) (h : Fin p → E → ℝ)
    (r : Fin p → ℕ) (x : E) : Fin p → ℝ :=
  fun i ↦ iteratedLieDeriv f (r i) (h i) x

/-- Definitional unfolding of `Dynamics.driftIteratedVector`. -/
theorem driftIteratedVector_def {p : ℕ} (f : E → E) (h : Fin p → E → ℝ)
    (r : Fin p → ℕ) (x : E) :
    driftIteratedVector f h r x = fun i ↦ iteratedLieDeriv f (r i) (h i) x := rfl

/-- Component evaluation of `Dynamics.driftIteratedVector`. -/
@[simp, grind =]
theorem driftIteratedVector_apply {p : ℕ} (f : E → E) (h : Fin p → E → ℝ)
    (r : Fin p → ℕ) (x : E) (i : Fin p) :
    driftIteratedVector f h r x i = iteratedLieDeriv f (r i) (h i) x := rfl

/-- A square MIMO control-affine system $\dot{x} = f(x) + \sum_j u_j g_j(x)$, $y_i = h_i(x)$ has
**vector relative degree** `r : Fin p → ℕ` on `U : Set E` if `0 < r i` for every `i`,
$L_{g_j} L_f^k h_i(x) = 0$ on `U` for all `i, j` and `k < r i - 1`, and the decoupling matrix
`decouplingMatrix f g h r x` is invertible (`IsUnit`) at every `x ∈ U`. -/
def HasVectorRelativeDegreeOn {p : ℕ} (f : E → E) (g : Fin p → E → E)
    (h : Fin p → E → ℝ) (U : Set E) (r : Fin p → ℕ) : Prop :=
  (∀ i : Fin p, 0 < r i) ∧
    (∀ (i j : Fin p), ∀ k < r i - 1, ∀ x ∈ U,
      lieDeriv (g j) (iteratedLieDeriv f k (h i)) x = 0) ∧
    (∀ x ∈ U, IsUnit (decouplingMatrix f g h r x))

/-- Definitional unfolding of `Dynamics.HasVectorRelativeDegreeOn`. -/
theorem hasVectorRelativeDegreeOn_def {p : ℕ} (f : E → E) (g : Fin p → E → E)
    (h : Fin p → E → ℝ) (U : Set E) (r : Fin p → ℕ) :
    HasVectorRelativeDegreeOn f g h U r =
      ((∀ i : Fin p, 0 < r i) ∧
        (∀ (i j : Fin p), ∀ k < r i - 1, ∀ x ∈ U,
          lieDeriv (g j) (iteratedLieDeriv f k (h i)) x = 0) ∧
        (∀ x ∈ U, IsUnit (decouplingMatrix f g h r x))) := rfl

/-- Characterization of `Dynamics.HasVectorRelativeDegreeOn`. -/
@[simp, grind =]
theorem hasVectorRelativeDegreeOn_iff {p : ℕ} (f : E → E) (g : Fin p → E → E)
    (h : Fin p → E → ℝ) (U : Set E) (r : Fin p → ℕ) :
    HasVectorRelativeDegreeOn f g h U r ↔
      (∀ i : Fin p, 0 < r i) ∧
        (∀ (i j : Fin p), ∀ k < r i - 1, ∀ x ∈ U,
          lieDeriv (g j) (iteratedLieDeriv f k (h i)) x = 0) ∧
        (∀ x ∈ U, IsUnit (decouplingMatrix f g h r x)) := Iff.rfl

/-- Each component of a vector relative degree is strictly positive. -/
theorem HasVectorRelativeDegreeOn.pos {p : ℕ} {f : E → E} {g : Fin p → E → E}
    {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) (i : Fin p) : 0 < r i :=
  hr.1 i

/-- Vanishing of $L_{g_j} L_f^k h_i(x)$ on `U` for all `k < r i - 1`. -/
theorem HasVectorRelativeDegreeOn.lieDeriv_g_eq_zero {p : ℕ} {f : E → E} {g : Fin p → E → E}
    {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) (i j : Fin p) {k : ℕ} (hk : k < r i - 1)
    {x : E} (hx : x ∈ U) :
    lieDeriv (g j) (iteratedLieDeriv f k (h i)) x = 0 :=
  hr.2.1 i j k hk x hx

/-- Invertibility of `decouplingMatrix f g h r x` at every `x ∈ U`. -/
theorem HasVectorRelativeDegreeOn.isUnit_decouplingMatrix {p : ℕ} {f : E → E} {g : Fin p → E → E}
    {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) {x : E} (hx : x ∈ U) :
    IsUnit (decouplingMatrix f g h r x) :=
  hr.2.2 x hx

/-- Nonvanishing of `(decouplingMatrix f g h r x).det` at every `x ∈ U`. -/
theorem HasVectorRelativeDegreeOn.det_decouplingMatrix_ne_zero {p : ℕ} {f : E → E}
    {g : Fin p → E → E} {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) {x : E} (hx : x ∈ U) :
    (decouplingMatrix f g h r x).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hr.isUnit_decouplingMatrix hx))

/-- Vector relative degree restricts to any subset `V ⊆ U`. -/
theorem HasVectorRelativeDegreeOn.mono {p : ℕ} {f : E → E} {g : Fin p → E → E}
    {h : Fin p → E → ℝ} {U V : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) (hVU : V ⊆ U) :
    HasVectorRelativeDegreeOn f g h V r :=
  ⟨hr.pos, fun i j _ hk _ hx ↦ hr.lieDeriv_g_eq_zero i j hk (hVU hx),
    fun _ hx ↦ hr.isUnit_decouplingMatrix (hVU hx)⟩

/-- Uniqueness of vector relative degree on any nonempty domain `U`. -/
theorem HasVectorRelativeDegreeOn.unique {p : ℕ} {f : E → E} {g : Fin p → E → E}
    {h : Fin p → E → ℝ} {U : Set E} {r₁ r₂ : Fin p → ℕ}
    (hr₁ : HasVectorRelativeDegreeOn f g h U r₁)
    (hr₂ : HasVectorRelativeDegreeOn f g h U r₂) (hU : U.Nonempty) :
    r₁ = r₂ := by
  obtain ⟨x, hx⟩ := hU
  funext i
  rcases lt_trichotomy (r₁ i) (r₂ i) with hlt | heq | hgt
  · have h1pos := hr₁.pos i
    have hrow0 : ∀ j : Fin p, decouplingMatrix f g h r₁ x i j = 0 := fun j ↦ by
      rw [decouplingMatrix_apply]
      exact hr₂.lieDeriv_g_eq_zero i j (by omega) hx
    have hdet0 : (decouplingMatrix f g h r₁ x).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i hrow0
    exact absurd hdet0 (hr₁.det_decouplingMatrix_ne_zero hx)
  · exact heq
  · have h2pos := hr₂.pos i
    have hrow0 : ∀ j : Fin p, decouplingMatrix f g h r₂ x i j = 0 := fun j ↦ by
      rw [decouplingMatrix_apply]
      exact hr₁.lieDeriv_g_eq_zero i j (by omega) hx
    have hdet0 : (decouplingMatrix f g h r₂ x).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i hrow0
    exact absurd hdet0 (hr₂.det_decouplingMatrix_ne_zero hx)

/-- If `f`, `g`, and `h` are sufficiently smooth on an open set `U` and
`decouplingMatrix f g h r x₀` is invertible at `x₀ ∈ U`, then `decouplingMatrix f g h r` remains
invertible on an open neighborhood `W ⊆ U` of `x₀`. -/
theorem exists_isOpen_isUnit_decouplingMatrix {p : ℕ} {f : E → E} {g : Fin p → E → E}
    {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ} {nV nφ : ℕ∞ω} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hrpos : ∀ i : Fin p, 0 < r i)
    (hf : ContDiffOn ℝ nV f U) (hg : ∀ j : Fin p, ContDiffOn ℝ 0 (g j) U)
    (hh : ∀ i : Fin p, ContDiffOn ℝ nφ (h i) U)
    (hrf : ∀ i : Fin p, 1 < r i → ((r i - 1 : ℕ) : ℕ∞ω) ≤ nV)
    (hrh : ∀ i : Fin p, ((r i : ℕ) : ℕ∞ω) ≤ nφ)
    (hunit : IsUnit (decouplingMatrix f g h r x₀)) :
    ∃ W : Set E, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ∀ x ∈ W, IsUnit (decouplingMatrix f g h r x) := by
  have hcont_entry : ∀ i j : Fin p, ContinuousOn (fun x ↦ decouplingMatrix f g h r x i j) U := by
    intro i j
    have hpos := hrpos i
    set d := r i
    have hiter : ContDiffOn ℝ 1 (iteratedLieDeriv f (d - 1) (h i)) U := by
      refine contDiffOn_iteratedLieDeriv hU hf (hh i) (d - 1) ?_ ?_
      · intro hk0
        have hlt1 : 1 < d := by omega
        have h1 : 1 + (d - 1 - 1) = d - 1 := by omega
        have hle : ((1 : ℕ∞ω) + ((d - 1 - 1 : ℕ) : ℕ∞ω)) = ((d - 1 : ℕ) : ℕ∞ω) := by
          exact_mod_cast h1
        rw [hle]
        exact hrf i hlt1
      · have h2 : 1 + (d - 1) ≤ d := by omega
        have hle : ((1 : ℕ∞ω) + ((d - 1 : ℕ) : ℕ∞ω)) ≤ (d : ℕ∞ω) := by
          exact_mod_cast h2
        exact le_trans hle (hrh i)
    exact (contDiffOn_lieDeriv hU (hg j) hiter le_rfl).continuousOn
  have hcont_mat : ContinuousOn (decouplingMatrix f g h r) U :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ hcont_entry i j
  have hcont_det : ContinuousOn (fun x ↦ (decouplingMatrix f g h r x).det) U :=
    Continuous.comp_continuousOn continuous_id.matrix_det hcont_mat
  have hWopen : IsOpen (U ∩ (fun x ↦ (decouplingMatrix f g h r x).det) ⁻¹' {0}ᶜ) :=
    hcont_det.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℝ)))
  exact ⟨U ∩ (fun x ↦ (decouplingMatrix f g h r x).det) ⁻¹' {0}ᶜ, hWopen,
    Set.mem_inter hx₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)),
    Set.inter_subset_left, fun x hx ↦
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx.2)⟩

/-- The MIMO feedback-linearizing state-feedback law
$u_{\mathrm{lin}}(x, v) := A(x)^{-1} (-b(x) + v)$. -/
noncomputable def mimoFeedbackLinearizingInput {p : ℕ} (f : E → E) (g : Fin p → E → E)
    (h : Fin p → E → ℝ) (r : Fin p → ℕ) (x : E) (v : Fin p → ℝ) : Fin p → ℝ :=
  (decouplingMatrix f g h r x)⁻¹ *ᵥ (-driftIteratedVector f h r x + v)

/-- Definitional unfolding of `Dynamics.mimoFeedbackLinearizingInput`. -/
theorem mimoFeedbackLinearizingInput_def {p : ℕ} (f : E → E) (g : Fin p → E → E)
    (h : Fin p → E → ℝ) (r : Fin p → ℕ) (x : E) (v : Fin p → ℝ) :
    mimoFeedbackLinearizingInput f g h r x v =
      (decouplingMatrix f g h r x)⁻¹ *ᵥ (-driftIteratedVector f h r x + v) := rfl

/-- Exact cancellation identity for `Dynamics.mimoFeedbackLinearizingInput` whenever
`decouplingMatrix f g h r x` is invertible. -/
@[simp, grind =]
theorem mimoFeedbackLinearizingInput_identity {p : ℕ} {f : E → E} {g : Fin p → E → E}
    {h : Fin p → E → ℝ} {r : Fin p → ℕ} {x : E} {v : Fin p → ℝ}
    (hunit : IsUnit (decouplingMatrix f g h r x)) :
    driftIteratedVector f h r x +
        decouplingMatrix f g h r x *ᵥ mimoFeedbackLinearizingInput f g h r x v =
      v := by
  have hdet : IsUnit (decouplingMatrix f g h r x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [mimoFeedbackLinearizingInput_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]
  exact add_neg_cancel_left (driftIteratedVector f h r x) v

private lemma hasDerivAt_comp_of_hasDerivAt_add_sum_smul {p : ℕ} {f : E → E}
    {g : Fin p → E → E} {φ : E → ℝ} {x : ℝ → E} {u : Fin p → ℝ} {t : ℝ}
    (hx : HasDerivAt x (f (x t) + ∑ j : Fin p, u j • g j (x t)) t)
    (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivAt (fun s ↦ φ (x s))
      (lieDeriv f φ (x t) + ∑ j : Fin p, u j * lieDeriv (g j) φ (x t)) t := by
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, lieDeriv_def, map_add, map_sum, map_smul, smul_eq_mul] using hcomp

private lemma iteratedDeriv_comp_mimo_aux {p : ℕ} {f : E → E} {g : Fin p → E → E}
    {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ∀ i : Fin p, ContDiffOn ℝ nφ (h i) U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → Fin p → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + ∑ j : Fin p, u τ j • g j (x τ)) τ)
    (i : Fin p) :
    ∀ k : ℕ, k < r i → (1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV) → (k ≠ 0 → (k : ℕ∞ω) ≤ nφ) →
      ∀ τ ∈ I, iteratedDeriv k (fun s ↦ h i (x s)) τ = iteratedLieDeriv f k (h i) (x τ)
  | 0, _, _, _, _, _ => by simp
  | k + 1, hkr, hkf, hkh, τ, hτ => by
    have hk_lt : k < r i := Nat.lt_of_succ_lt hkr
    have hk_V : 1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV := fun hk1 ↦
      le_trans (by exact_mod_cast (by omega : k - 1 ≤ k)) (hkf (by omega))
    have hk_h : k ≠ 0 → (k : ℕ∞ω) ≤ nφ := fun hk0 ↦
      le_trans (by exact_mod_cast (by omega : k ≤ k + 1)) (hkh (Nat.succ_ne_zero k))
    have hprev : Set.EqOn (iteratedDeriv k (fun s ↦ h i (x s)))
        (fun s ↦ iteratedLieDeriv f k (h i) (x s)) I := fun s hs ↦
      iteratedDeriv_comp_mimo_aux hr hU hf hh hI hxU hx i k hk_lt hk_V hk_h s hs
    have hev : iteratedDeriv k (fun s ↦ h i (x s)) =ᶠ[𝓝 τ]
        fun s ↦ iteratedLieDeriv f k (h i) (x s) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hτ) hprev
    have hdiff_k : DifferentiableAt ℝ (iteratedLieDeriv f k (h i)) (x τ) := by
      refine differentiableAt_iteratedLieDeriv_of_contDiffOn hU (hxU τ hτ) hf (hh i) k ?_ ?_
      · intro hk0
        exact hkf (by omega)
      · exact hkh (Nat.succ_ne_zero k)
    have hcomp := hasDerivAt_comp_of_hasDerivAt_add_sum_smul (hx τ hτ) hdiff_k
    have hsum0 : ∑ j : Fin p, u τ j * lieDeriv (g j) (iteratedLieDeriv f k (h i)) (x τ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hr.lieDeriv_g_eq_zero i j (by omega) (hxU τ hτ), mul_zero]
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, hsum0, add_zero, iteratedLieDeriv_succ]

/-- Along any MIMO control-affine trajectory remaining in `U` over an open time set `I`, the
`k`-th time derivative of the `i`-th output $y_i(t) = h_i(x(t))$ equals $L_f^k h_i(x(t))$ for
every order `k < r i`, independent of the control input `u`. -/
theorem iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn
    {p : ℕ} {f : E → E} {g : Fin p → E → E} {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ∀ i : Fin p, ContDiffOn ℝ nφ (h i) U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → Fin p → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + ∑ j : Fin p, u τ j • g j (x τ)) τ)
    (i : Fin p) {k : ℕ} (hkr : k < r i)
    (hkf : 1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV) (hkh : k ≠ 0 → (k : ℕ∞ω) ≤ nφ)
    {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv k (fun s ↦ h i (x s)) t = iteratedLieDeriv f k (h i) (x t) :=
  iteratedDeriv_comp_mimo_aux hr hU hf hh hI hxU hx i k hkr hkf hkh t ht

/-- At the vector relative degree `r`, the `r i`-th time derivative of the `i`-th output along
any MIMO control-affine trajectory in `U` equals
`(driftIteratedVector f h r (x t) + decouplingMatrix f g h r (x t) *ᵥ u t) i`. -/
theorem iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn
    {p : ℕ} {f : E → E} {g : Fin p → E → E} {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ∀ i : Fin p, ContDiffOn ℝ nφ (h i) U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → Fin p → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + ∑ j : Fin p, u τ j • g j (x τ)) τ)
    (i : Fin p)
    (hrf : 1 < r i → ((r i - 1 : ℕ) : ℕ∞ω) ≤ nV) (hrh : ((r i : ℕ) : ℕ∞ω) ≤ nφ)
    {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv (r i) (fun s ↦ h i (x s)) t =
      (driftIteratedVector f h r (x t) + decouplingMatrix f g h r (x t) *ᵥ u t) i := by
  have hrpos := hr.pos i
  have hprev : Set.EqOn (iteratedDeriv (r i - 1) (fun s ↦ h i (x s)))
      (fun s ↦ iteratedLieDeriv f (r i - 1) (h i) (x s)) I := fun s hs ↦
    iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn hr hU hf hh hI hxU hx i
      (Nat.sub_lt hrpos zero_lt_one)
      (fun hr1 ↦ le_trans (by exact_mod_cast (by omega : r i - 1 - 1 ≤ r i - 1)) (hrf (by omega)))
      (fun hr0 ↦ le_trans (by exact_mod_cast (by omega : r i - 1 ≤ r i)) hrh) hs
  have hev : iteratedDeriv (r i - 1) (fun s ↦ h i (x s)) =ᶠ[𝓝 t]
      fun s ↦ iteratedLieDeriv f (r i - 1) (h i) (x s) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hprev
  have hdiff : DifferentiableAt ℝ (iteratedLieDeriv f (r i - 1) (h i)) (x t) := by
    refine differentiableAt_iteratedLieDeriv_of_contDiffOn hU (hxU t ht) hf (hh i) (r i - 1) ?_ ?_
    · intro hr1
      exact hrf (by omega)
    · have hr_eq : (((r i - 1 + 1 : ℕ)) : ℕ∞ω) = ((r i : ℕ) : ℕ∞ω) := by
        exact_mod_cast Nat.sub_add_cancel hrpos
      rw [hr_eq]
      exact hrh
  have hcomp := hasDerivAt_comp_of_hasDerivAt_add_sum_smul (hx t ht) hdiff
  have hr_eq : (r i - 1) + 1 = r i := Nat.sub_add_cancel hrpos
  rw [← hr_eq, iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, ← iteratedLieDeriv_succ, hr_eq]
  simp only [Pi.add_apply, driftIteratedVector_apply, decouplingMatrix_apply, Matrix.mulVec,
    dotProduct, add_right_inj]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Under the MIMO feedback-linearizing input `mimoFeedbackLinearizingInput f g h r (x τ) (v τ)`,
the `r i`-th time derivative of the `i`-th output decouples to `v t i`. -/
theorem iteratedDeriv_comp_mimoFeedbackLinearizing
    {p : ℕ} {f : E → E} {g : Fin p → E → E} {h : Fin p → E → ℝ} {U : Set E} {r : Fin p → ℕ}
    (hr : HasVectorRelativeDegreeOn f g h U r) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ∀ i : Fin p, ContDiffOn ℝ nφ (h i) U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {v : ℝ → Fin p → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x
      (f (x τ) + ∑ j : Fin p, mimoFeedbackLinearizingInput f g h r (x τ) (v τ) j • g j (x τ)) τ)
    (i : Fin p)
    (hrf : 1 < r i → ((r i - 1 : ℕ) : ℕ∞ω) ≤ nV) (hrh : ((r i : ℕ) : ℕ∞ω) ≤ nφ)
    {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv (r i) (fun s ↦ h i (x s)) t = v t i := by
  rw [iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn hr hU hf hh hI hxU hx i hrf hrh ht,
    mimoFeedbackLinearizingInput_identity (hr.isUnit_decouplingMatrix (hxU t ht))]

end VectorRelativeDegree

/-! ### Concrete MIMO Non-Vacuity and Sharpness Witnesses on `Fin 3 → ℝ` -/

section FinThreeMimoWitnesses

/-- Drift vector field of the concrete 2-input 2-output witness on `Fin 3 → ℝ`:
`f(x₀, x₁, x₂) = (x₁ * x₂, 0, 0)`. -/
def witnessMimoDrift (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * x 2, 0, 0]

/-- Input vector fields `g₀(x) = (0, 1, 0)` and `g₁(x) = (0, 0, 1)` on `Fin 3 → ℝ`. -/
def witnessMimoInput : Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  | 0, _ => ![0, 1, 0]
  | 1, _ => ![0, 0, 1]

/-- Output functions `h₀(x) = x₀` and `h₁(x) = x₁` on `Fin 3 → ℝ`. -/
def witnessMimoOutput : Fin 2 → (Fin 3 → ℝ) → ℝ
  | 0, x => x 0
  | 1, x => x 1

private lemma lieDeriv_witnessMimoDrift_h0 (x : Fin 3 → ℝ) :
    lieDeriv witnessMimoDrift (witnessMimoOutput 0) x = x 1 * x 2 := by
  have heq : witnessMimoOutput 0 = fun y : Fin 3 → ℝ ↦ y 0 := rfl
  rw [heq, lieDeriv_apply]
  rfl

private lemma lieDeriv_witnessMimoInput_h0 (j : Fin 2) (x : Fin 3 → ℝ) :
    lieDeriv (witnessMimoInput j) (witnessMimoOutput 0) x = 0 := by
  have heq : witnessMimoOutput 0 = fun y : Fin 3 → ℝ ↦ y 0 := rfl
  rw [heq, lieDeriv_apply]
  fin_cases j <;> rfl

private lemma lieDeriv_witnessMimoInput_Lfh0 (j : Fin 2) (x : Fin 3 → ℝ) :
    lieDeriv (witnessMimoInput j) (iteratedLieDeriv witnessMimoDrift 1 (witnessMimoOutput 0)) x =
      if j = 0 then x 2 else x 1 := by
  have heq : iteratedLieDeriv witnessMimoDrift 1 (witnessMimoOutput 0) =
      fun y : Fin 3 → ℝ ↦ y 1 * y 2 := by
    ext y
    exact lieDeriv_witnessMimoDrift_h0 y
  rw [heq]
  have hp1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).differentiableAt
  rw [lieDeriv_fun_mul hp1 hp2, lieDeriv_apply, lieDeriv_apply]
  fin_cases j <;> simp [witnessMimoInput]

private lemma lieDeriv_witnessMimoInput_h1 (j : Fin 2) (x : Fin 3 → ℝ) :
    lieDeriv (witnessMimoInput j) (witnessMimoOutput 1) x = if j = 0 then 1 else 0 := by
  have heq : witnessMimoOutput 1 = fun y : Fin 3 → ℝ ↦ y 1 := rfl
  rw [heq, lieDeriv_apply]
  fin_cases j <;> rfl

private lemma decouplingMatrix_witnessMimo (x : Fin 3 → ℝ) :
    decouplingMatrix witnessMimoDrift witnessMimoInput witnessMimoOutput ![2, 1] x =
      Matrix.of ![![x 2, x 1], ![1, 0]] := by
  ext i j
  fin_cases i
  · rw [decouplingMatrix_apply]
    fin_cases j
    · simpa using lieDeriv_witnessMimoInput_Lfh0 0 x
    · simpa using lieDeriv_witnessMimoInput_Lfh0 1 x
  · rw [decouplingMatrix_apply]
    fin_cases j
    · simpa using lieDeriv_witnessMimoInput_h1 0 x
    · simpa using lieDeriv_witnessMimoInput_h1 1 x

private lemma det_decouplingMatrix_witnessMimo (x : Fin 3 → ℝ) :
    (decouplingMatrix witnessMimoDrift witnessMimoInput witnessMimoOutput ![2, 1] x).det =
      -x 1 := by
  rw [decouplingMatrix_witnessMimo, Matrix.det_fin_two]
  simp

/-- The 2-input 2-output system `(witnessMimoDrift, witnessMimoInput, witnessMimoOutput)` has
vector relative degree `(2, 1)` on `{x : Fin 3 → ℝ | x 1 ≠ 0}`. -/
theorem witnessMimo_hasVectorRelativeDegreeOn :
    HasVectorRelativeDegreeOn witnessMimoDrift witnessMimoInput witnessMimoOutput
      {x : Fin 3 → ℝ | x 1 ≠ 0} ![2, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j k hk x _
    fin_cases i
    · have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simpa using lieDeriv_witnessMimoInput_h0 j x
    · simp at hk
  · intro x hx
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_decouplingMatrix_witnessMimo]
    exact neg_ne_zero.mpr hx

/-- Exact MIMO feedback-linearizing cancellation on `{x : Fin 3 → ℝ | x 1 ≠ 0}` for the concrete
witness system. -/
theorem witnessMimo_linearizes {x : Fin 3 → ℝ} (hx : x 1 ≠ 0) (v : Fin 2 → ℝ) :
    driftIteratedVector witnessMimoDrift witnessMimoOutput ![2, 1] x +
      decouplingMatrix witnessMimoDrift witnessMimoInput witnessMimoOutput ![2, 1] x *ᵥ
        mimoFeedbackLinearizingInput witnessMimoDrift witnessMimoInput witnessMimoOutput
          ![2, 1] x v = v :=
  mimoFeedbackLinearizingInput_identity
    (witnessMimo_hasVectorRelativeDegreeOn.isUnit_decouplingMatrix hx)

/-- Sharpness witness: on the singular hyperplane `{x : Fin 3 → ℝ | x 1 = 0}`, the decoupling
matrix has determinant `0`, so `(witnessMimoDrift, witnessMimoInput, witnessMimoOutput)` does not
have vector relative degree `(2, 1)`. -/
theorem witnessMimoSharp_not_hasVectorRelativeDegreeOn :
    ¬ HasVectorRelativeDegreeOn witnessMimoDrift witnessMimoInput witnessMimoOutput
      {x : Fin 3 → ℝ | x 1 = 0} ![2, 1] := by
  intro hr
  have hne := hr.det_decouplingMatrix_ne_zero (x := ![0, 0, 1]) (by simp)
  rw [det_decouplingMatrix_witnessMimo] at hne
  simp at hne

end FinThreeMimoWitnesses

end Dynamics
