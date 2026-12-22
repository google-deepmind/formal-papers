module

public import PaperLib.Optimization.FirstOrder.QuasiNewton

/-!
# Limited-Memory BFGS Two-Loop Recursion

Exact formulation and algebraic-spectral theory of the Limited-Memory BFGS (L-BFGS) two-loop
recursion over arbitrary finite index types `ι` (`[Fintype ι] [DecidableEq ι]`), bridging
Nocedal's matrix-free two-loop vector evaluation directly with iterated inverse BFGS matrix
updates from `PaperLib.Optimization.FirstOrder.QuasiNewton`.

## Main declarations

* `Optimization.lbfgsScaleGamma`, `Optimization.lbfgsInvMatrix`, `Optimization.lbfgsTwoLoop`,
  `Optimization.lbfgsBackwardAlphas`, `Optimization.lbfgsForwardSweep`, `Optimization.lbfgsDir`,
  `Optimization.lbfgsPushPair`: adaptive diagonal Hessian scaling $\gamma = s^\top y / y^\top y$,
  iterated inverse BFGS matrix fold, two-loop recursion, explicit backward/forward sweep
  decomposition, scaled L-BFGS search direction, and bounded-memory queue update.
* `Optimization.lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec`,
  `Optimization.lbfgsInvMatrix_reverse_mulVec_eq_lbfgsTwoLoop`,
  `Optimization.lbfgsTwoLoop_eq_lbfgsForwardSweep`: exact equivalence between the two-loop
  recursion, the explicit two-pass sweep, and the dense iterated `bfgsInvUpdate` matrix product.
* `Optimization.isSymm_lbfgsInvMatrix`, `Optimization.posDef_lbfgsInvMatrix`,
  `Optimization.posDef_lbfgsInvMatrix_scaled`, `Optimization.lbfgsInvMatrix_mulVec_head`,
  `Optimization.dotProduct_neg_lbfgsTwoLoop_lt_zero`, `Optimization.dotProduct_lbfgsDir_lt_zero`:
  symmetry preservation, hereditary positive definiteness under strict curvature `0 < y ⬝ᵥ s`,
  most-recent secant identity, and guaranteed strict descent for nonzero gradients.
* `Optimization.exists_finTwo_lbfgsTwoLoop_witness`,
  `Optimization.exists_finTwo_nonpos_curvature_lbfgs_ascent`: concrete `Fin 2` two-step L-BFGS
  verification and non-positive-curvature ascent counterexample.

## References

* Solmaz Kia, *From Inverse Problems to Adjoint Gradients: A Discrete, Implementation-Oriented
  Tutorial on PDE-Constrained Optimization*, arXiv:2610.04789 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Matrix

namespace Optimization

section LBFGS

section Core

variable {ι : Type*} [Fintype ι]

private lemma quad_pos_lbfgs {H : Matrix ι ι ℝ} (hH : H.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (H *ᵥ x) := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx

/-- Adaptive scalar Hessian initialization factor `γ = (s ⬝ᵥ y) / (y ⬝ᵥ y)` from the most
recent stored curvature pair `(s, y)`, defaulting to `1` on an empty history `[]` (newest pair
stored at the head of `pairs`). -/
noncomputable def lbfgsScaleGamma (pairs : List ((ι → ℝ) × (ι → ℝ))) : ℝ :=
  match pairs with
  | [] => 1
  | p :: _ => (p.1 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.2)

/-- Definitional unfolding of `Optimization.lbfgsScaleGamma`. -/
theorem lbfgsScaleGamma_def (pairs : List ((ι → ℝ) × (ι → ℝ))) :
    lbfgsScaleGamma pairs =
      match pairs with
      | [] => 1
      | p :: _ => (p.1 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.2) := rfl

@[simp, grind =]
theorem lbfgsScaleGamma_nil : lbfgsScaleGamma (ι := ι) [] = 1 := rfl

@[simp, grind =]
theorem lbfgsScaleGamma_cons (p : (ι → ℝ) × (ι → ℝ)) (tail : List ((ι → ℝ) × (ι → ℝ))) :
    lbfgsScaleGamma (p :: tail) = (p.1 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.2) := rfl

/-- When all stored curvature pairs satisfy `0 < p.2 ⬝ᵥ p.1`, the adaptive scaling factor
`Optimization.lbfgsScaleGamma pairs` is strictly positive. -/
theorem lbfgsScaleGamma_pos {pairs : List ((ι → ℝ) × (ι → ℝ))}
    (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) : 0 < lbfgsScaleGamma pairs := by
  cases pairs with
  | nil => simp
  | cons p tail =>
    have hp : 0 < p.2 ⬝ᵥ p.1 := hcurv p (List.mem_cons_self)
    have hy : p.2 ≠ 0 := fun h ↦ by simp [h] at hp
    have hyy : 0 < p.2 ⬝ᵥ p.2 := by
      have hpos := dotProduct_self_star_pos_iff.mpr hy
      simpa only [star_trivial] using hpos
    rw [lbfgsScaleGamma_cons, dotProduct_comm p.1 p.2]
    exact div_pos hp hyy

/-- L-BFGS two-loop recursion computing `H *ᵥ q` from base matrix `H₀` and newest-first history
`pairs` without forming any dense matrix. -/
noncomputable def lbfgsTwoLoop (H₀ : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ)))
    (q : ι → ℝ) : ι → ℝ :=
  match pairs with
  | [] => H₀ *ᵥ q
  | p :: tail =>
    let ρ : ℝ := 1 / (p.2 ⬝ᵥ p.1)
    let α : ℝ := ρ * (p.1 ⬝ᵥ q)
    let r : ι → ℝ := lbfgsTwoLoop H₀ tail (q - α • p.2)
    let β : ℝ := ρ * (p.2 ⬝ᵥ r)
    r + (α - β) • p.1

/-- Definitional unfolding of `Optimization.lbfgsTwoLoop`. -/
theorem lbfgsTwoLoop_def (H₀ : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    lbfgsTwoLoop H₀ pairs q =
      match pairs with
      | [] => H₀ *ᵥ q
      | p :: tail =>
        let ρ : ℝ := 1 / (p.2 ⬝ᵥ p.1)
        let α : ℝ := ρ * (p.1 ⬝ᵥ q)
        let r : ι → ℝ := lbfgsTwoLoop H₀ tail (q - α • p.2)
        let β : ℝ := ρ * (p.2 ⬝ᵥ r)
        r + (α - β) • p.1 := by
  cases pairs <;> rfl

@[simp, grind =]
theorem lbfgsTwoLoop_nil (H₀ : Matrix ι ι ℝ) (q : ι → ℝ) :
    lbfgsTwoLoop H₀ [] q = H₀ *ᵥ q := rfl

@[simp, grind =]
theorem lbfgsTwoLoop_cons (H₀ : Matrix ι ι ℝ) (p : (ι → ℝ) × (ι → ℝ))
    (tail : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    lbfgsTwoLoop H₀ (p :: tail) q =
      let ρ : ℝ := 1 / (p.2 ⬝ᵥ p.1)
      let α : ℝ := ρ * (p.1 ⬝ᵥ q)
      let r : ι → ℝ := lbfgsTwoLoop H₀ tail (q - α • p.2)
      let β : ℝ := ρ * (p.2 ⬝ᵥ r)
      r + (α - β) • p.1 := rfl

/-- Backward pass of the explicit two-pass L-BFGS recursion, scanning `pairs` from newest to
oldest to record multipliers `α` (ordered oldest-to-newest) and the modified gradient `q`. -/
noncomputable def lbfgsBackwardAlphas (pairs : List ((ι → ℝ) × (ι → ℝ)))
    (q : ι → ℝ) : List ℝ × (ι → ℝ) :=
  match pairs with
  | [] => ([], q)
  | p :: tail =>
    let α : ℝ := (1 / (p.2 ⬝ᵥ p.1)) * (p.1 ⬝ᵥ q)
    let res := lbfgsBackwardAlphas tail (q - α • p.2)
    (res.1 ++ [α], res.2)

@[simp, grind =]
theorem lbfgsBackwardAlphas_nil (q : ι → ℝ) :
    lbfgsBackwardAlphas (ι := ι) [] q = ([], q) := rfl

@[simp, grind =]
theorem lbfgsBackwardAlphas_cons (p : (ι → ℝ) × (ι → ℝ))
    (tail : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    lbfgsBackwardAlphas (p :: tail) q =
      let α : ℝ := (1 / (p.2 ⬝ᵥ p.1)) * (p.1 ⬝ᵥ q)
      let res := lbfgsBackwardAlphas tail (q - α • p.2)
      (res.1 ++ [α], res.2) := rfl

private lemma length_lbfgsBackwardAlphas_fst (pairs : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    (lbfgsBackwardAlphas pairs q).1.length = pairs.length := by
  induction pairs generalizing q with
  | nil => simp
  | cons p tail ih => simp [ih]

/-- Forward pass of the explicit two-pass L-BFGS recursion, iterating from oldest to newest
through `(pairs.reverse.zip alphas)` starting from `r₀ = H₀ *ᵥ q_old`. -/
noncomputable def lbfgsForwardSweep (H₀ : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) : ι → ℝ :=
  let bw := lbfgsBackwardAlphas pairs q
  (pairs.reverse.zip bw.1).foldl
    (fun r pa ↦ r + (pa.2 - (1 / (pa.1.2 ⬝ᵥ pa.1.1)) * (pa.1.2 ⬝ᵥ r)) • pa.1.1)
    (H₀ *ᵥ bw.2)

/-- Definitional unfolding of `Optimization.lbfgsForwardSweep`. -/
theorem lbfgsForwardSweep_def (H₀ : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    lbfgsForwardSweep H₀ pairs q =
      let bw := lbfgsBackwardAlphas pairs q
      (pairs.reverse.zip bw.1).foldl
        (fun r pa ↦ r + (pa.2 - (1 / (pa.1.2 ⬝ᵥ pa.1.1)) * (pa.1.2 ⬝ᵥ r)) • pa.1.1)
        (H₀ *ᵥ bw.2) := rfl

/-- Exact equality between the two-pass L-BFGS sweep and `Optimization.lbfgsTwoLoop`. -/
theorem lbfgsTwoLoop_eq_lbfgsForwardSweep (H₀ : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    lbfgsTwoLoop H₀ pairs q = lbfgsForwardSweep H₀ pairs q := by
  induction pairs generalizing q with
  | nil => simp [lbfgsForwardSweep_def]
  | cons p tail ih =>
    simp only [lbfgsTwoLoop_cons, lbfgsForwardSweep_def, lbfgsBackwardAlphas_cons,
      List.reverse_cons]
    set α : ℝ := 1 / (p.2 ⬝ᵥ p.1) * (p.1 ⬝ᵥ q)
    have hlen : tail.reverse.length = (lbfgsBackwardAlphas tail (q - α • p.2)).1.length := by
      rw [List.length_reverse, length_lbfgsBackwardAlphas_fst]
    have hzip :
        (tail.reverse ++ [p]).zip ((lbfgsBackwardAlphas tail (q - α • p.2)).1 ++ [α]) =
          tail.reverse.zip (lbfgsBackwardAlphas tail (q - α • p.2)).1 ++ [(p, α)] :=
      List.zip_append hlen
    rw [hzip, List.foldl_concat]
    have ihq := ih (q - α • p.2)
    rw [lbfgsForwardSweep_def] at ihq
    simp only [← ihq]

end Core

section MatrixEquiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma bfgsInvUpdate_mulVec_gen (B : Matrix ι ι ℝ) (s y q : ι → ℝ) :
    let ρ : ℝ := 1 / (y ⬝ᵥ s)
    let α : ℝ := ρ * (s ⬝ᵥ q)
    let r : ι → ℝ := B *ᵥ (q - α • y)
    let β : ℝ := ρ * (y ⬝ᵥ r)
    bfgsInvUpdate B s y *ᵥ q = r + (α - β) • s := by
  intro ρ α r β
  rw [bfgsInvUpdate_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have hright : (1 - ρ • Matrix.vecMulVec y s) *ᵥ q = q - α • y := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rw [hright]
  change (1 - ρ • Matrix.vecMulVec s y) *ᵥ r + (ρ • Matrix.vecMulVec s s) *ᵥ q = r + (α - β) • s
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  change r - β • s + α • s = r + (α - β) • s
  rw [sub_add_eq_add_sub, sub_smul, add_sub_assoc]

/-- Dense inverse L-BFGS Hessian matrix `B = lbfgsInvMatrix H₀ pairs`, formed by folding
`Optimization.bfgsInvUpdate` chronologically from oldest pair (at the tail of `pairs`) to
newest pair (at the head of `pairs`). -/
noncomputable def lbfgsInvMatrix (H₀ : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) : Matrix ι ι ℝ :=
  pairs.foldr (fun p B ↦ bfgsInvUpdate B p.1 p.2) H₀

/-- Definitional unfolding of `Optimization.lbfgsInvMatrix`. -/
theorem lbfgsInvMatrix_def (H₀ : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ))) :
    lbfgsInvMatrix H₀ pairs = pairs.foldr (fun p B ↦ bfgsInvUpdate B p.1 p.2) H₀ := rfl

@[simp, grind =]
theorem lbfgsInvMatrix_nil (H₀ : Matrix ι ι ℝ) : lbfgsInvMatrix H₀ [] = H₀ := rfl

@[simp, grind =]
theorem lbfgsInvMatrix_cons (H₀ : Matrix ι ι ℝ) (p : (ι → ℝ) × (ι → ℝ))
    (tail : List ((ι → ℝ) × (ι → ℝ))) :
    lbfgsInvMatrix H₀ (p :: tail) = bfgsInvUpdate (lbfgsInvMatrix H₀ tail) p.1 p.2 := rfl

/-- Appending an older curvature pair at the end updates the base matrix first. -/
theorem lbfgsInvMatrix_append_singleton (H₀ : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ)))
    (p : (ι → ℝ) × (ι → ℝ)) :
    lbfgsInvMatrix H₀ (pairs ++ [p]) = lbfgsInvMatrix (bfgsInvUpdate H₀ p.1 p.2) pairs := by
  induction pairs with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-- **Nocedal Two-Loop Equivalence Theorem**: `Optimization.lbfgsTwoLoop H₀ pairs q` equals the
dense iterated inverse-BFGS matrix-vector product `Optimization.lbfgsInvMatrix H₀ pairs *ᵥ q`. -/
theorem lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec (H₀ : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    lbfgsTwoLoop H₀ pairs q = lbfgsInvMatrix H₀ pairs *ᵥ q := by
  induction pairs generalizing q with
  | nil => simp
  | cons p tail ih =>
    rw [lbfgsTwoLoop_cons, lbfgsInvMatrix_cons, bfgsInvUpdate_mulVec_gen]
    simp only [ih]

/-- Chronological (`foldl`, oldest-to-newest) inverse-BFGS matrix-vector product equals
`Optimization.lbfgsTwoLoop` applied to the reversed history `pairs.reverse`. -/
theorem lbfgsInvMatrix_reverse_mulVec_eq_lbfgsTwoLoop (H₀ : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    pairs.foldl (fun B p ↦ bfgsInvUpdate B p.1 p.2) H₀ *ᵥ q =
      lbfgsTwoLoop H₀ pairs.reverse q := by
  have hfold :
      pairs.foldl (fun B p ↦ bfgsInvUpdate B p.1 p.2) H₀ = lbfgsInvMatrix H₀ pairs.reverse := by
    rw [lbfgsInvMatrix_def, List.foldr_reverse]
  rw [hfold, lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec]

/-- Symmetry preservation of `Optimization.lbfgsInvMatrix`. -/
theorem isSymm_lbfgsInvMatrix {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.IsSymm)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) : (lbfgsInvMatrix H₀ pairs).IsSymm := by
  induction pairs with
  | nil => exact hH₀
  | cons p tail ih => exact isSymm_bfgsInvUpdate ih p.1 p.2

/-- **Hereditary positive definiteness of `Optimization.lbfgsInvMatrix`**: if `H₀.PosDef` and
every stored pair satisfies `0 < p.2 ⬝ᵥ p.1`, then `lbfgsInvMatrix H₀ pairs` is positive
definite. -/
theorem posDef_lbfgsInvMatrix {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.PosDef)
    {pairs : List ((ι → ℝ) × (ι → ℝ))} (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) :
    (lbfgsInvMatrix H₀ pairs).PosDef := by
  induction pairs with
  | nil => exact hH₀
  | cons p tail ih =>
    have htail : (lbfgsInvMatrix H₀ tail).PosDef :=
      ih fun q hq ↦ hcurv q (List.mem_cons_of_mem p hq)
    exact posDef_bfgsInvUpdate htail (hcurv p List.mem_cons_self)

/-- Positive definiteness of the adaptive-scaled L-BFGS inverse Hessian matrix
`lbfgsInvMatrix (lbfgsScaleGamma pairs • 1) pairs` under strict curvature `0 < p.2 ⬝ᵥ p.1`. -/
theorem posDef_lbfgsInvMatrix_scaled {pairs : List ((ι → ℝ) × (ι → ℝ))}
    (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) :
    (lbfgsInvMatrix (lbfgsScaleGamma pairs • (1 : Matrix ι ι ℝ)) pairs).PosDef :=
  posDef_lbfgsInvMatrix ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul (lbfgsScaleGamma_pos hcurv))
    hcurv

/-- Most-recent secant equation for `Optimization.lbfgsInvMatrix`: when `p.2 ⬝ᵥ p.1 ≠ 0`,
`lbfgsInvMatrix H₀ (p :: tail) *ᵥ p.2 = p.1`. -/
theorem lbfgsInvMatrix_mulVec_head (H₀ : Matrix ι ι ℝ) {p : (ι → ℝ) × (ι → ℝ)}
    (tail : List ((ι → ℝ) × (ι → ℝ))) (hcurv : p.2 ⬝ᵥ p.1 ≠ 0) :
    lbfgsInvMatrix H₀ (p :: tail) *ᵥ p.2 = p.1 := by
  rw [lbfgsInvMatrix_cons]
  exact bfgsInvUpdate_mulVec (lbfgsInvMatrix H₀ tail) hcurv

end MatrixEquiv

section LinearityAndDescent

variable {ι : Type*} [Fintype ι]

/-- Zero-vector preservation of `Optimization.lbfgsTwoLoop`. -/
@[simp]
theorem lbfgsTwoLoop_zero (H₀ : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ))) :
    lbfgsTwoLoop H₀ pairs 0 = 0 := by
  classical
  rw [lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec, Matrix.mulVec_zero]

/-- Additivity of `Optimization.lbfgsTwoLoop` in the input vector `q`. -/
theorem lbfgsTwoLoop_add (H₀ : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ)))
    (q₁ q₂ : ι → ℝ) :
    lbfgsTwoLoop H₀ pairs (q₁ + q₂) = lbfgsTwoLoop H₀ pairs q₁ + lbfgsTwoLoop H₀ pairs q₂ := by
  classical
  simp only [lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec, Matrix.mulVec_add]

/-- Scalar homogeneity of `Optimization.lbfgsTwoLoop` in the input vector `q`. -/
theorem lbfgsTwoLoop_smul (H₀ : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ)))
    (a : ℝ) (q : ι → ℝ) :
    lbfgsTwoLoop H₀ pairs (a • q) = a • lbfgsTwoLoop H₀ pairs q := by
  classical
  simp only [lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec, Matrix.mulVec_smul]

/-- Strict descent along `-lbfgsTwoLoop H₀ pairs g` whenever `H₀.PosDef`, every stored pair
satisfies `0 < p.2 ⬝ᵥ p.1`, and `g ≠ 0`. -/
theorem dotProduct_neg_lbfgsTwoLoop_lt_zero {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.PosDef)
    {pairs : List ((ι → ℝ) × (ι → ℝ))} (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1)
    {g : ι → ℝ} (hg : g ≠ 0) :
    g ⬝ᵥ (-lbfgsTwoLoop H₀ pairs g) < 0 := by
  classical
  rw [lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec, dotProduct_neg]
  exact neg_lt_zero.mpr (quad_pos_lbfgs (posDef_lbfgsInvMatrix hH₀ hcurv) hg)

end LinearityAndDescent

section Direction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard scaled L-BFGS search direction `d = -B *ᵥ g` using `H₀ = γ • 1` with
`γ = lbfgsScaleGamma pairs`. -/
noncomputable def lbfgsDir (pairs : List ((ι → ℝ) × (ι → ℝ))) (g : ι → ℝ) : ι → ℝ :=
  -(lbfgsTwoLoop (lbfgsScaleGamma pairs • (1 : Matrix ι ι ℝ)) pairs g)

/-- Definitional unfolding of `Optimization.lbfgsDir`. -/
theorem lbfgsDir_def (pairs : List ((ι → ℝ) × (ι → ℝ))) (g : ι → ℝ) :
    lbfgsDir pairs g = -(lbfgsTwoLoop (lbfgsScaleGamma pairs • (1 : Matrix ι ι ℝ)) pairs g) := rfl

@[simp, grind =]
theorem lbfgsDir_nil (g : ι → ℝ) : lbfgsDir [] g = -g := by
  simp [lbfgsDir_def]

@[simp]
theorem lbfgsDir_zero (pairs : List ((ι → ℝ) × (ι → ℝ))) : lbfgsDir pairs 0 = 0 := by
  simp [lbfgsDir_def]

/-- Matrix representation of `Optimization.lbfgsDir`. -/
theorem lbfgsDir_eq_neg_mulVec (pairs : List ((ι → ℝ) × (ι → ℝ))) (g : ι → ℝ) :
    lbfgsDir pairs g = -(lbfgsInvMatrix (lbfgsScaleGamma pairs • 1) pairs *ᵥ g) := by
  rw [lbfgsDir_def, lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec]

/-- Strict descent guarantee for `Optimization.lbfgsDir`: if every stored curvature pair satisfies
`0 < p.2 ⬝ᵥ p.1` and `g ≠ 0`, then `g ⬝ᵥ lbfgsDir pairs g < 0`. -/
theorem dotProduct_lbfgsDir_lt_zero {pairs : List ((ι → ℝ) × (ι → ℝ))}
    (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) {g : ι → ℝ} (hg : g ≠ 0) :
    g ⬝ᵥ lbfgsDir pairs g < 0 :=
  dotProduct_neg_lbfgsTwoLoop_lt_zero
    ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul (lbfgsScaleGamma_pos hcurv)) hcurv hg

end Direction

section PushPair

/-- Bounded-memory L-BFGS queue push: prepends `(s, y)` as the newest pair and retains at most `M`
pairs, discarding the oldest pair when full. -/
def lbfgsPushPair {ι : Type*} (M : ℕ) (s y : ι → ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) : List ((ι → ℝ) × (ι → ℝ)) :=
  ((s, y) :: pairs).take M

/-- Definitional unfolding of `Optimization.lbfgsPushPair`. -/
theorem lbfgsPushPair_def {ι : Type*} (M : ℕ) (s y : ι → ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ))) :
    lbfgsPushPair M s y pairs = ((s, y) :: pairs).take M := rfl

@[simp]
theorem lbfgsPushPair_zero {ι : Type*} (s y : ι → ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ))) :
    lbfgsPushPair 0 s y pairs = [] := rfl

theorem length_lbfgsPushPair_le {ι : Type*} (M : ℕ) (s y : ι → ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) :
    (lbfgsPushPair M s y pairs).length ≤ M := by
  rw [lbfgsPushPair_def]
  exact List.length_take_le M ((s, y) :: pairs)

/-- Positive curvature is preserved by `Optimization.lbfgsPushPair` when `0 < y ⬝ᵥ s`. -/
theorem forall_curv_lbfgsPushPair {ι : Type*} [Fintype ι] (M : ℕ) {s y : ι → ℝ}
    {pairs : List ((ι → ℝ) × (ι → ℝ))} (hs : 0 < y ⬝ᵥ s)
    (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) :
    ∀ p ∈ lbfgsPushPair M s y pairs, 0 < p.2 ⬝ᵥ p.1 := by
  intro p hp
  have hmem := List.mem_of_mem_take hp
  rcases List.mem_cons.mp hmem with rfl | htail
  · exact hs
  · exact hcurv p htail

end PushPair

end LBFGS

/-! ### Nontrivial `Fin 2` Witnesses and Curvature-Condition Sharpness -/

section Witnesses

private lemma finTwo_e0_ne_zero_lbfgs : (![1, 0] : Fin 2 → ℝ) ≠ 0 :=
  fun h0 ↦ by have h := congr_fun h0 0; simp at h

/-- Positive `Fin 2` two-step L-BFGS witness: verifies `lbfgsTwoLoop` agrees entrywise with
two successive `bfgsInvUpdate` applications and `lbfgsForwardSweep`, preserves the most recent
secant condition, and yields strict descent `g ⬝ᵥ lbfgsDir pairs g < 0`. -/
theorem exists_finTwo_lbfgsTwoLoop_witness :
    let s₁ : Fin 2 → ℝ := ![1, 0]
    let y₁ : Fin 2 → ℝ := ![2, 1]
    let s₂ : Fin 2 → ℝ := ![0, 1]
    let y₂ : Fin 2 → ℝ := ![1, 3]
    let pairs : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := [(s₂, y₂), (s₁, y₁)]
    let g : Fin 2 → ℝ := ![1, 1]
    (∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) ∧
      lbfgsScaleGamma pairs = 3 / 10 ∧
      (lbfgsInvMatrix (lbfgsScaleGamma pairs • 1) pairs).PosDef ∧
      lbfgsTwoLoop (lbfgsScaleGamma pairs • 1) pairs g =
        lbfgsForwardSweep (lbfgsScaleGamma pairs • 1) pairs g ∧
      lbfgsInvMatrix (lbfgsScaleGamma pairs • 1) pairs *ᵥ y₂ = s₂ ∧
      g ⬝ᵥ lbfgsDir pairs g < 0 := by
  intro s₁ y₁ s₂ y₂ pairs g
  have hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1 := by
    intro p hp
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num [s₁, y₁, s₂, y₂, dotProduct, Fin.sum_univ_two]
  have hgamma : lbfgsScaleGamma pairs = 3 / 10 := by
    rw [lbfgsScaleGamma_cons]
    norm_num [s₂, y₂, dotProduct, Fin.sum_univ_two]
  have hg_ne : g ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; norm_num [g] at h
  have hy2s2 : y₂ ⬝ᵥ s₂ ≠ 0 := by
    norm_num [s₂, y₂, dotProduct, Fin.sum_univ_two]
  refine ⟨hcurv, hgamma, posDef_lbfgsInvMatrix_scaled hcurv,
    lbfgsTwoLoop_eq_lbfgsForwardSweep _ _ _,
    lbfgsInvMatrix_mulVec_head _ _ hy2s2, dotProduct_lbfgsDir_lt_zero hcurv hg_ne⟩

/-- Sharpness counterexample for curvature failure `y ⬝ᵥ s ≤ 0`: on `Fin 2`, taking `s = ![1, 0]`,
`y = ![-1, 0]` (`y ⬝ᵥ s = -1 < 0`), and `g = ![1, 0]` produces a positive-definiteness failure on
`lbfgsInvMatrix 1 [(s, y)]` and makes `lbfgsDir [(s, y)] g` an ascent direction (`0 < g ⬝ᵥ d`). -/
theorem exists_finTwo_nonpos_curvature_lbfgs_ascent :
    let s : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![-1, 0]
    let g : Fin 2 → ℝ := ![1, 0]
    y ⬝ᵥ s < 0 ∧
      ¬ (lbfgsInvMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) [(s, y)]).PosDef ∧
      0 < g ⬝ᵥ lbfgsDir [(s, y)] g := by
  intro s y g
  have hys : y ⬝ᵥ s = -1 := by norm_num [y, s, dotProduct, Fin.sum_univ_two]
  have hnotpd : ¬ (lbfgsInvMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) [(s, y)]).PosDef := by
    intro hpd
    have hpos := quad_pos_lbfgs hpd finTwo_e0_ne_zero_lbfgs
    have hmul :
        lbfgsInvMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) [(s, y)] *ᵥ y = s :=
      lbfgsInvMatrix_mulVec_head _ _ (by linarith)
    have hsy_eq : s = -y := by ext i; fin_cases i <;> norm_num [s, y]
    have hneg : lbfgsInvMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) [(s, y)] *ᵥ s = -s := by
      rw [show lbfgsInvMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) [(s, y)] *ᵥ s =
        lbfgsInvMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) [(s, y)] *ᵥ (-y) from
          congrArg _ hsy_eq, Matrix.mulVec_neg, hmul]
    have hss : s ⬝ᵥ s = 1 := by norm_num [s, dotProduct, Fin.sum_univ_two]
    rw [hneg, dotProduct_neg, hss] at hpos
    linarith
  have hascent : 0 < g ⬝ᵥ lbfgsDir [(s, y)] g := by
    have hdir : lbfgsDir [(s, y)] g = ![1, 0] := by
      ext i
      fin_cases i <;>
        simp [lbfgsDir_def, lbfgsTwoLoop_cons, lbfgsScaleGamma_cons,
          dotProduct, Fin.sum_univ_two, s, y, g]
    rw [hdir]
    norm_num [g, dotProduct, Fin.sum_univ_two]
  exact ⟨by linarith, hnotpd, hascent⟩

end Witnesses

end Optimization
