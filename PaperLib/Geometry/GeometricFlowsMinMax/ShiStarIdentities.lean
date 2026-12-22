module

public import PaperLib.Geometry.GeometricFlowsMinMax.ShiStarAlgebra
public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureVariation

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative

/-!
# Exact 3D Structural Identities in the Ricci Star-Algebra

Building on `ShiStarAlgebra`, this module constructs the explicit `RicciStarExpr` expressions and
proves their exact identities on any 3-dimensional smooth Riemannian manifold:

1. `ricciReactionExpr`: the 3D Ricci-flow reaction term `Q(Ric, Ric)` from
   `IsSmoothRicciFlowOn.hasDerivAt_ricciTensor_dim_three`.
2. `rmCommExpr m`: the curvature commutator `∇² (∇^m Ric) - swap₀₁ (∇² (∇^m Ric))`.
3. `commLapExpr m`: the Bochner–Ricci commutator `∇ (Δ (∇^m Ric)) - Δ (∇^{m+1} Ric)`.
4. `connActExpr m`: the connection-variation action `- ∑_l (∇^m Ric)(..., δΓ(u, v_l), ...)` for
   `δg = -2 Ric`.
5. `ricciEvolExpr m`: the recursive syntactic reaction term for `∂_t (∇^m Ric) - Δ (∇^m Ric)`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open ContinuousLinearMap
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

public noncomputable section

namespace TauCeti.Manifold

private theorem fin_swap_val {n : ℕ} (a b x : Fin n) :
    (Equiv.swap a b x).val = if x.val = a.val then b.val else if x.val =
        b.val then a.val else x.val := by
  by_cases h1 : x = a
  · subst h1; simp
  · by_cases h2 : x = b
    · rw [h2, Equiv.swap_apply_right]
      simp [show b.val ≠ a.val from fun e ↦ h1 (h2.trans (Fin.ext e))]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [show x.val ≠ a.val from fun e ↦ h1 (Fin.ext e),
        show x.val ≠ b.val from fun e ↦ h2 (Fin.ext e)]

section ConcreteExpressions

/-- Swap the first pair `(0, 1)` with the second pair `(2, 3)` on `Fin 4`. -/
private def swapPairs4 : Equiv.Perm (Fin 4) :=
  (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)

/-- `Scal · Ric` as a `RicciStarExpr 1 0`. -/
private def scalRicExpr : RicciStarExpr 1 0 := .trace (.base 0 0)

/-- `Ric²(v, w) = ∑_j Ric(v, b_j) Ric(w, b_j)` as a `RicciStarExpr 1 0`. -/
private def ricSqExpr : RicciStarExpr 1 0 := .trace (.perm (Equiv.swap (1 : Fin 4) 2) (.base 0 0))

/-- `|Ric|² · g` as a `RicciStarExpr 1 0`. -/
private def ricNormSqMetricExpr : RicciStarExpr 1 0 :=
  .trace (.perm swapPairs4 (.metricProd ricSqExpr))

/-- `Scal² · g` as a `RicciStarExpr 1 0`. -/
private def scalSqMetricExpr : RicciStarExpr 1 0 :=
  .trace (.perm swapPairs4 (.metricProd scalRicExpr))

/-- The 3D Ricci-flow reaction term `Q(Ric, Ric) = 3 Scal Ric - 6 Ric² + (2 |Ric|² - Scal²) g`. -/
def ricciReactionExpr : RicciStarExpr 1 0 :=
  .add (.smul 3 scalRicExpr)
    (.add (.smul (-6) ricSqExpr)
      (.add (.smul 2 ricNormSqMetricExpr) (.smul (-1) scalSqMetricExpr)))

/-- Transposition swapping slots `0` and `1` on `Fin (p + 2)`. -/
def swap01Perm (p : ℕ) : Equiv.Perm (Fin (p + 2)) :=
  Equiv.swap (0 : Fin (p + 2)) (Fin.succ 0)

/-- Transposition swapping slots `1` and `2` on `Fin (p + 3)`. -/
private def swap12Perm (p : ℕ) : Equiv.Perm (Fin (p + 3)) :=
  Equiv.swap (Fin.succ (0 : Fin (p + 2))) (Fin.succ (Fin.succ 0))

/-- Permutation for Term 1 of `rmCommExpr`: swaps `0 ↔ 3` and `1 ↔ l + 4`. -/
private def rmTerm1Perm (m : ℕ) (l : Fin (m + 2)) : Equiv.Perm (Fin (1 + m + 4 + 1)) :=
  (Equiv.swap (0 : Fin (1 + m + 4 + 1)) ⟨3, by omega⟩).trans
    (Equiv.swap ⟨1, by omega⟩ ⟨l.val + 4, by omega⟩)

/-- Permutation for Term 2 of `rmCommExpr`: swaps `1 ↔ l + 2`. -/
private def rmTerm2Perm (m : ℕ) (l : Fin (m + 2)) : Equiv.Perm (Fin (1 + m + 2 + 1)) :=
  Equiv.swap ⟨1, by omega⟩ ⟨l.val + 2, by omega⟩

/-- Permutation for Term 5 of `rmCommExpr`: maps `0 ↦ 1, 1 ↦ l + 2, l + 2 ↦ 0`. -/
private def rmTerm5Perm (m : ℕ) (l : Fin (m + 2)) : Equiv.Perm (Fin (1 + m + 2 + 1)) :=
  (Equiv.swap (0 : Fin (1 + m + 2 + 1)) ⟨1, by omega⟩).trans
    (Equiv.swap 0 ⟨l.val + 2, by omega⟩)

private def baseRicExpr (m : ℕ) : RicciStarExpr (1 + m + 2) m :=
  .cast (by omega) (.castWeight (by omega) (.base 0 m))

/-- Single-slot contribution `- ∑_j Rm(a, c, w_l, b_j) (∇^m Ric)(update w l b_j)` in 3D. -/
private def rmCommSlotExpr (m : ℕ) (l : Fin (m + 2)) : RicciStarExpr (1 + m + 2) m :=
  let t1 : RicciStarExpr (1 + m + 2) m :=
    .trace (.perm (rmTerm1Perm m l) (.metricProd (baseRicExpr m)))
  let t2 : RicciStarExpr (1 + m + 2) m := .perm (rmTerm2Perm m l) (baseRicExpr m)
  let t3 : RicciStarExpr (1 + m + 2) m := .perm (swap01Perm (1 + m + 1)) t2
  let t4 : RicciStarExpr (1 + m + 2) m := .perm (swap01Perm (1 + m + 1)) t1
  let t5 : RicciStarExpr (1 + m + 2) m :=
    .perm (rmTerm5Perm m l) (.metricProd (.trace (baseRicExpr m)))
  let t6 : RicciStarExpr (1 + m + 2) m := .perm (swap01Perm (1 + m + 1)) t5
  .smul (-1) (.add t1 (.add (.smul (-1) t2) (.add t3 (.add (.smul (-1) t4)
    (.add (.smul (-1 / 2) t5) (.smul (1 / 2) t6))))))

/-- Curvature commutator `∇² (∇^m Ric) - swap₀₁ (∇² (∇^m Ric))` as a `RicciStarExpr`. -/
def rmCommExpr (m : ℕ) : RicciStarExpr (1 + m + 2) m :=
  RicciStarExpr.sumFin (m + 2) (rmCommSlotExpr m)

/-- Bochner–Ricci commutator `∇ (Δ (∇^m Ric)) - Δ (∇^{m+1} Ric)` as a `RicciStarExpr`. -/
def commLapExpr (m : ℕ) : RicciStarExpr (1 + (m + 1)) (m + 1) :=
  .add
    (.trace (.perm (cycleThreePerm (1 + m)) (.cast (by omega) (rmCommExpr (m + 1)))))
    (.trace (.perm (swap12Perm (1 + (m + 1))) (.cast (by omega) (rmCommExpr m).deriv)))

/-- Permutation for Term A of `connActExpr`: swaps `0 ↔ 2` and `1 ↔ l + 3`. -/
private def connTermAPerm (m : ℕ) (l : Fin (m + 2)) : Equiv.Perm (Fin (1 + (m + 1) + 2 + 1)) :=
  (Equiv.swap (0 : Fin (1 + (m + 1) + 2 + 1)) ⟨2, by omega⟩).trans
    (Equiv.swap ⟨1, by omega⟩ ⟨l.val + 3, by omega⟩)

/-- Permutation for Term B of `connActExpr`: swaps `0 ↔ 1` then applies `connTermAPerm`. -/
private def connTermBPerm (m : ℕ) (l : Fin (m + 2)) : Equiv.Perm (Fin (1 + (m + 1) + 2 + 1)) :=
  (Equiv.swap (0 : Fin (1 + (m + 1) + 2 + 1)) ⟨1, by omega⟩).trans (connTermAPerm m l)

/-- Permutation for Term C of `connActExpr`: maps `0 ↦ 0, 1 ↦ 2, 2 ↦ l+3, l+3 ↦ 1`. -/
private def connTermCPerm (m : ℕ) (l : Fin (m + 2)) : Equiv.Perm (Fin (1 + (m + 1) + 2 + 1)) :=
  (Equiv.swap ⟨2, by omega⟩ ⟨l.val + 3, by omega⟩).trans
    (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)

private def baseDRicExpr (m : ℕ) : RicciStarExpr (1 + (m + 1) + 2) (m + 1) :=
  .cast (by omega) (.castWeight (by omega) (.base 1 m))

/-- Single-slot connection-variation contribution `- (∇^m Ric)(..., δΓ(u, v_l), ...)`. -/
private def connActSlotExpr (m : ℕ) (l : Fin (m + 2)) : RicciStarExpr (1 + (m + 1)) (m + 1) :=
  .add (.trace (.perm (connTermAPerm m l) (baseDRicExpr m)))
    (.add (.trace (.perm (connTermBPerm m l) (baseDRicExpr m)))
      (.smul (-1) (.trace (.perm (connTermCPerm m l) (baseDRicExpr m)))))

/-- Full connection-variation action `- ∑_l (∇^m Ric)(..., δΓ(u, v_l), ...)` for `δg = -2 Ric`. -/
def connActExpr (m : ℕ) : RicciStarExpr (1 + (m + 1)) (m + 1) :=
  RicciStarExpr.sumFin (m + 2) (connActSlotExpr m)

/-- Recursive syntactic reaction term `Q_m` for `∂_t (∇^m Ric) = Δ (∇^m Ric) + eval Q_m` along any
3-dimensional Ricci flow. -/
def ricciEvolExpr : (m : ℕ) → RicciStarExpr (1 + m) m
  | 0 => ricciReactionExpr
  | m + 1 => .add (commLapExpr m) (.add (ricciEvolExpr m).deriv (connActExpr m))

@[simp] theorem ricciEvolExpr_zero : ricciEvolExpr 0 = ricciReactionExpr := by rw [ricciEvolExpr]

@[simp] theorem ricciEvolExpr_succ (m : ℕ) :
    ricciEvolExpr (m + 1) =
      .add (commLapExpr m) (.add (ricciEvolExpr m).deriv (connActExpr m)) := by
  rw [ricciEvolExpr]

@[simp] theorem swap01Perm_zero (p : ℕ) : swap01Perm p 0 = Fin.succ 0 := by simp [swap01Perm]

theorem swap01Perm_succ_zero (p : ℕ) : swap01Perm p (Fin.succ 0) = 0 := by simp [swap01Perm]

-- Pure finite-index evaluation lemmas for the explicit permutations above.

private theorem swap01Perm_succ2 (p : ℕ) (k : Fin p) :
    swap01Perm p k.succ.succ = k.succ.succ := by
  apply Fin.ext; simp only [swap01Perm, fin_swap_val, Fin.val_zero, Fin.val_succ]; grind

private theorem swap12Perm_zero (p : ℕ) : swap12Perm p 0 = 0 := by
  apply Fin.ext; simp only [swap12Perm, fin_swap_val, Fin.val_zero, Fin.val_succ]; grind

private theorem swap12Perm_succ3 (p : ℕ) (k : Fin p) :
    swap12Perm p k.succ.succ.succ = k.succ.succ.succ := by
  apply Fin.ext; simp only [swap12Perm, fin_swap_val, Fin.val_zero, Fin.val_succ]; grind

private theorem rmTerm2Perm_zero (m : ℕ) (l : Fin (m + 2)) : rmTerm2Perm m l 0 = 0 := by
  apply Fin.ext; simp only [rmTerm2Perm, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm2Perm_one (m : ℕ) (l : Fin (m + 2)) :
    rmTerm2Perm m l ⟨1, by omega⟩ = ⟨l.val + 2, by omega⟩ := by simp [rmTerm2Perm]

private theorem rmTerm2Perm_add2_ne (m : ℕ) (l : Fin (m + 2)) {r : ℕ} (hr : r < m + 2)
    (hne : r ≠ l.val) : rmTerm2Perm m l ⟨r + 2, by omega⟩ = ⟨r + 2, by omega⟩ := by
  apply Fin.ext; simp only [rmTerm2Perm, fin_swap_val]; grind

private theorem rmTerm1Perm_zero (m : ℕ) (l : Fin (m + 2)) :
    rmTerm1Perm m l 0 = ⟨3, by omega⟩ := by
  apply Fin.ext; simp only [rmTerm1Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm1Perm_one (m : ℕ) (l : Fin (m + 2)) :
    rmTerm1Perm m l 1 = ⟨l.val + 4, by omega⟩ := by
  apply Fin.ext
  rw [show (1 : Fin (1 + m + 4 + 1)) = ⟨1, by omega⟩ from
    Fin.ext (by simp only [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega))]
  simp only [rmTerm1Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm1Perm_two (m : ℕ) (l : Fin (m + 2)) :
    rmTerm1Perm m l ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
  apply Fin.ext; simp only [rmTerm1Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm1Perm_three (m : ℕ) (l : Fin (m + 2)) :
    rmTerm1Perm m l ⟨3, by omega⟩ = 0 := by
  apply Fin.ext; simp only [rmTerm1Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm1Perm_add4_self (m : ℕ) (l : Fin (m + 2)) :
    rmTerm1Perm m l ⟨l.val + 4, by omega⟩ = ⟨1, by omega⟩ := by
  apply Fin.ext; simp only [rmTerm1Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm1Perm_add4_ne (m : ℕ) (l : Fin (m + 2)) {r : ℕ} (hr : r < m + 2)
    (hne : r ≠ l.val) : rmTerm1Perm m l ⟨r + 4, by omega⟩ = ⟨r + 4, by omega⟩ := by
  apply Fin.ext; simp only [rmTerm1Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm5Perm_zero (m : ℕ) (l : Fin (m + 2)) :
    rmTerm5Perm m l 0 = ⟨1, by omega⟩ := by
  apply Fin.ext; simp only [rmTerm5Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm5Perm_one (m : ℕ) (l : Fin (m + 2)) :
    rmTerm5Perm m l 1 = ⟨l.val + 2, by omega⟩ := by
  apply Fin.ext
  rw [show (1 : Fin (1 + m + 2 + 1)) = ⟨1, by omega⟩ from
    Fin.ext (by simp only [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega))]
  simp only [rmTerm5Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem rmTerm5Perm_succ2_self (m : ℕ) (l : Fin (m + 2)) :
    rmTerm5Perm m l (⟨l.val, by omega⟩ : Fin (1 + m + 1)).succ.succ = 0 := by
  apply Fin.ext
  simp only [rmTerm5Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero, Fin.val_succ]; grind

private theorem rmTerm5Perm_succ2_ne (m : ℕ) (l : Fin (m + 2)) (r : Fin (1 + m + 1))
    (hne : r.val ≠ l.val) : rmTerm5Perm m l r.succ.succ = ⟨r.val + 2, by omega⟩ := by
  apply Fin.ext
  simp only [rmTerm5Perm, Equiv.trans_apply, fin_swap_val, Fin.val_zero, Fin.val_succ]; grind

private theorem connTermAPerm_zero (m : ℕ) (l : Fin (m + 2)) :
    connTermAPerm m l 0 = ⟨2, by omega⟩ := by
  apply Fin.ext; simp only [connTermAPerm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem connTermAPerm_one (m : ℕ) (l : Fin (m + 2)) :
    connTermAPerm m l ⟨1, by omega⟩ = ⟨l.val + 3, by omega⟩ := by
  apply Fin.ext; simp only [connTermAPerm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem connTermAPerm_two (m : ℕ) (l : Fin (m + 2)) :
    connTermAPerm m l ⟨2, by omega⟩ = 0 := by
  apply Fin.ext; simp only [connTermAPerm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem connTermAPerm_add3_self (m : ℕ) (l : Fin (m + 2)) :
    connTermAPerm m l ⟨l.val + 3, by omega⟩ = ⟨1, by omega⟩ := by
  apply Fin.ext; simp only [connTermAPerm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem connTermAPerm_add3_ne (m : ℕ) (l : Fin (m + 2)) {r : ℕ} (hr : r < m + 2)
    (hne : r ≠ l.val) : connTermAPerm m l ⟨r + 3, by omega⟩ = ⟨r + 3, by omega⟩ := by
  apply Fin.ext; simp only [connTermAPerm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem connTermBPerm_zero (m : ℕ) (l : Fin (m + 2)) :
    connTermBPerm m l 0 = ⟨l.val + 3, by omega⟩ := by
  simp only [connTermBPerm, Equiv.trans_apply, Equiv.swap_apply_left, connTermAPerm_one]

private theorem connTermBPerm_one (m : ℕ) (l : Fin (m + 2)) :
    connTermBPerm m l ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
  simp only [connTermBPerm, Equiv.trans_apply, Equiv.swap_apply_right, connTermAPerm_zero]

private theorem connTermBPerm_two (m : ℕ) (l : Fin (m + 2)) :
    connTermBPerm m l ⟨2, by omega⟩ = 0 := by
  have hsw : Equiv.swap (0 : Fin (1 + (m + 1) + 2 + 1)) ⟨1, by omega⟩ ⟨2, by omega⟩ =
      ⟨2, by omega⟩ := by
    apply Fin.ext; simp only [fin_swap_val, Fin.val_zero]; grind
  simp only [connTermBPerm, Equiv.trans_apply, hsw, connTermAPerm_two]

private theorem connTermBPerm_add3 (m : ℕ) (l : Fin (m + 2)) {r : ℕ} (hr : r < m + 2) :
    connTermBPerm m l ⟨r + 3, by omega⟩ = connTermAPerm m l ⟨r + 3, by omega⟩ := by
  have hsw : Equiv.swap (0 : Fin (1 + (m + 1) + 2 + 1)) ⟨1, by omega⟩ ⟨r + 3, by omega⟩ =
      ⟨r + 3, by omega⟩ := by
    apply Fin.ext; simp only [fin_swap_val, Fin.val_zero]; grind
  simp only [connTermBPerm, Equiv.trans_apply, hsw]

private theorem connTermCPerm_zero (m : ℕ) (l : Fin (m + 2)) :
    connTermCPerm m l 0 = 0 := by
  apply Fin.ext; simp only [connTermCPerm, Equiv.trans_apply, fin_swap_val, Fin.val_zero]; grind

private theorem connTermCPerm_one (m : ℕ) (l : Fin (m + 2)) :
    connTermCPerm m l ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
  apply Fin.ext; simp only [connTermCPerm, Equiv.trans_apply, fin_swap_val]; grind

private theorem connTermCPerm_two (m : ℕ) (l : Fin (m + 2)) :
    connTermCPerm m l ⟨2, by omega⟩ = ⟨l.val + 3, by omega⟩ := by
  apply Fin.ext; simp only [connTermCPerm, Equiv.trans_apply, fin_swap_val]; grind

private theorem connTermCPerm_add3_self (m : ℕ) (l : Fin (m + 2)) :
    connTermCPerm m l ⟨l.val + 3, by omega⟩ = ⟨1, by omega⟩ := by
  apply Fin.ext; simp only [connTermCPerm, Equiv.trans_apply, fin_swap_val]; grind

private theorem connTermCPerm_add3_ne (m : ℕ) (l : Fin (m + 2)) {r : ℕ} (hr : r < m + 2)
    (hne : r ≠ l.val) : connTermCPerm m l ⟨r + 3, by omega⟩ = ⟨r + 3, by omega⟩ := by
  apply Fin.ext; simp only [connTermCPerm, Equiv.trans_apply, fin_swap_val]; grind

end ConcreteExpressions

section Verification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- Ricci identity for covariant derivatives of a smooth `(0, p + 1)`-tensor field. -/
theorem covFormDeriv_comm_apply (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (a c : TangentSpace I x) (v : Fin (p + 1) → TangentSpace I x) :
    evalCov I M p (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x a c) v -
      evalCov I M p (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x c a) v =
      - ∑ l : Fin (p + 1), evalCov I M p (T x)
        (Function.update v l ((leviCivitaConnection I M).curvatureTensor x a c (v l))) := by
  have hcurv : ∀ (c₁ c₂ : CovariantDerivative I (CovFormModel E p) (CovForm I M p))
      [ContMDiffCovariantDerivative c₁ ∞] [ContMDiffCovariantDerivative c₂ ∞],
      c₁ = c₂ → c₁.curvatureTensor x a c (T x) = c₂.curvatureTensor x a c (T x) := by
    intro c₁ c₂ _ _ heq; subst heq; rfl
  rw [← evalCov_sub I M p,
    covFormDeriv_covFormDeriv_eq_secondCovariantDerivative I M p hT x a c,
    covFormDeriv_covFormDeriv_eq_secondCovariantDerivative I M p hT x c a,
    (covFormConn I M p).secondCovariantDerivative_sub_swap_of_isTorsionFree
      (leviCivitaConnection I M)
      ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)) hT x a c,
    hcurv _ _ (covFormConn_def I M p), evalCov_curvatureTensor_covFormConnOfCov]

/-- Evaluation of `ricciReactionExpr` matches the 3D Ricci-flow reaction term in
`IsSmoothRicciFlowOn.hasDerivAt_ricciTensor_dim_three`. -/
theorem evalRicciStar_ricciReactionExpr {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    evalRicciStar I M ricciReactionExpr x v w =
      3 * (leviCivitaConnection I M).scalarCurvature x *
          (leviCivitaConnection I M).ricciTensor x v w -
        6 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) +
        (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
          (leviCivitaConnection I M).scalarCurvature x ^ 2) * ⟪v, w⟫ := by
  have hRic_symm (a c : TangentSpace I x) :
      (leviCivitaConnection I M).ricciTensor x a c =
        (leviCivitaConnection I M).ricciTensor x c a :=
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x a c
  have hScal : (leviCivitaConnection I M).scalarCurvature x =
      ∑ i, (leviCivitaConnection I M).ricciTensor x (b i) (b i) :=
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b
  have hRicSq (a c : TangentSpace I x) :
      evalRicciStar I M ricSqExpr x a c =
        ∑ i, (leviCivitaConnection I M).ricciTensor x a (b i) *
          (leviCivitaConnection I M).ricciTensor x c (b i) := by
    have h1 : evalRicciStar I M ricSqExpr x a c =
        evalCov I M 1 (evalRicciStar I M ricSqExpr x) ![a, c] := by
      simp [evalCov_succ, evalCov_zero]
    rw [h1, ricSqExpr, evalRicciStar_trace, traceCov_eq_sum I M 1 b, evalCov_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcons : evalCov I M 1 (evalRicciStar I M (.perm (Equiv.swap 1 2) (.base 0 0)) x
        (b i) (b i)) ![a, c] =
        evalCov I M 3 (evalRicciStar I M (.perm (Equiv.swap 1 2) (.base 0 0)) x)
          ![b i, b i, a, c] := by simp [evalCov_succ, evalCov_zero]
    rw [hcons, evalRicciStar_perm, evalCov_permCov, evalRicciStar_base, evalCov_prodCov I M 1 1]
    simp only [evalCov_succ, evalCov_zero, Fin.tail, Function.comp_apply, iteratedRicci_zero]
    have h0 : (Equiv.swap (1 : Fin 4) 2) (Fin.castLE (by omega) (0 : Fin 2)) = 0 := by decide
    have h1' : (Equiv.swap (1 : Fin 4) 2) (Fin.castLE (by omega) (Fin.succ (0 : Fin 1))) = 2 := by
      decide
    have h2 : (Equiv.swap (1 : Fin 4) 2) ⟨1 + 1 + (0 : Fin 2).val, by omega⟩ = 1 := by decide
    have h3 : (Equiv.swap (1 : Fin 4) 2) ⟨1 + 1 + (Fin.succ (0 : Fin 1)).val, by omega⟩ = 3 := by
      decide
    rw [h0, h1', h2, h3]
    change ricciTensorCLM I M x (b i) a * ricciTensorCLM I M x (b i) c = _
    rw [ricciTensorCLM_apply, ricciTensorCLM_apply, hRic_symm (b i) a, hRic_symm (b i) c]
  have hScalRic (a c : TangentSpace I x) :
      evalRicciStar I M scalRicExpr x a c =
        (leviCivitaConnection I M).scalarCurvature x *
          (leviCivitaConnection I M).ricciTensor x a c := by
    have h1 : evalRicciStar I M scalRicExpr x a c =
        evalCov I M 1 (evalRicciStar I M scalRicExpr x) ![a, c] := by
      simp [evalCov_succ, evalCov_zero]
    rw [h1, scalRicExpr, evalRicciStar_trace, traceCov_eq_sum I M 1 b, evalCov_sum, hScal,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcons : evalCov I M 1 (evalRicciStar I M (.base 0 0) x (b i) (b i)) ![a, c] =
        evalCov I M 3 (evalRicciStar I M (.base 0 0) x) ![b i, b i, a, c] := by
      simp [evalCov_succ, evalCov_zero]
    rw [hcons, evalRicciStar_base, evalCov_prodCov I M 1 1]
    simp only [evalCov_succ, evalCov_zero, Fin.tail, iteratedRicci_zero]
    have h0 : Fin.castLE (by omega : 1 + 1 ≤ 1 + 1 + 1 + 1) (0 : Fin 2) = 0 := by decide
    have h1' : Fin.castLE (by omega : 1 + 1 ≤ 1 + 1 + 1 + 1) (Fin.succ (0 : Fin 1)) = 1 := by
      decide
    have h2 : (⟨1 + 1 + (0 : Fin 2).val, by omega⟩ : Fin 4) = 2 := by decide
    have h3 : (⟨1 + 1 + (Fin.succ (0 : Fin 1)).val, by omega⟩ : Fin 4) = 3 := by decide
    rw [h0, h1', h2, h3]
    change ricciTensorCLM I M x (b i) (b i) * ricciTensorCLM I M x a c = _
    rw [ricciTensorCLM_apply, ricciTensorCLM_apply]
  have htrMetric (e : RicciStarExpr 1 0) :
      evalRicciStar I M (.trace (.perm swapPairs4 (.metricProd e))) x v w =
        (∑ i, evalRicciStar I M e x (b i) (b i)) * ⟪v, w⟫ := by
    have h1 : evalRicciStar I M (.trace (.perm swapPairs4 (.metricProd e))) x v w =
        evalCov I M 1 (evalRicciStar I M (.trace (.perm swapPairs4 (.metricProd e))) x) ![v, w] :=
      by simp [evalCov_succ, evalCov_zero]
    rw [h1, evalRicciStar_trace, traceCov_eq_sum I M 1 b, evalCov_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcons : evalCov I M 1 (evalRicciStar I M (.perm swapPairs4 (.metricProd e)) x
        (b i) (b i)) ![v, w] =
        evalCov I M 3 (evalRicciStar I M (.perm swapPairs4 (.metricProd e)) x)
          ![b i, b i, v, w] := by simp [evalCov_succ, evalCov_zero]
    rw [hcons, evalRicciStar_perm, evalCov_permCov, evalRicciStar_metricProd,
      evalCov_metricProdCov I M 1]
    have hs0 : swapPairs4 0 = 2 := by decide
    have hs1 : swapPairs4 1 = 3 := by decide
    have hs2 : swapPairs4 2 = 0 := by decide
    have hs3 : swapPairs4 3 = 1 := by decide
    simp only [Function.comp_apply, evalCov_succ, evalCov_zero, Fin.tail]
    change ⟪![b i, b i, v, w] (swapPairs4 0), ![b i, b i, v, w] (swapPairs4 1)⟫ *
        evalRicciStar I M e x (![b i, b i, v, w] (swapPairs4 2))
          (![b i, b i, v, w] (swapPairs4 3)) = _
    rw [hs0, hs1, hs2, hs3]; simp [mul_comm]
  have hRicNorm : evalRicciStar I M ricNormSqMetricExpr x v w =
      bilinTensorNormSq I M (ricciTensorCLM I M x) * ⟪v, w⟫ := by
    rw [ricNormSqMetricExpr, htrMetric]; congr 1
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hRicSq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ricciTensorCLM_apply]
  have hScalSq : evalRicciStar I M scalSqMetricExpr x v w =
      ((leviCivitaConnection I M).scalarCurvature x) ^ 2 * ⟪v, w⟫ := by
    rw [scalSqMetricExpr, htrMetric]; congr 1
    simp_rw [hScalRic, ← Finset.mul_sum, ← hScal, sq]
  simp only [ricciReactionExpr, evalRicciStar_add, evalRicciStar_smul, add_apply, smul_apply,
    smul_eq_mul]
  rw [hScalRic, hRicSq, hRicNorm, hScalSq]; ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private theorem sum_inner_mul_evalCov_update {ι : Type*} [Fintype ι] (p : ℕ) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (T : CovForm I M p x)
    (v : Fin (p + 1) → TangentSpace I x) (l : Fin (p + 1)) (u : TangentSpace I x) :
    ∑ j : ι, ⟪u, b j⟫ * evalCov I M p T (Function.update v l (b j)) =
      evalCov I M p T (Function.update v l u) := by
  have hu : u = ∑ j : ι, ⟪u, b j⟫ • b j := by
    simpa only [real_inner_comm] using (b.sum_repr' u).symm
  conv_rhs => rw [hu]
  rw [evalCov_update_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (evalCov_update_smul I M p T l v _ _).symm

/-- Exact 3D curvature commutator evaluation:
`evalRicciStar (rmCommExpr m) = ∇² (∇^m Ric) - permCov swap01 (∇² (∇^m Ric))`. -/
theorem evalRicciStar_rmCommExpr (hdim : finrank ℝ E = 3) (m : ℕ) (x : M) :
    evalRicciStar I M (rmCommExpr m) x =
      iteratedRicci I M (m + 2) x -
        permCov I M (1 + m + 2) (swap01Perm (1 + m + 1)) (iteratedRicci I M (m + 2) x) := by
  classical
  let p := 1 + m
  let T := iteratedRicci I M m
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  refine covForm_ext I M (1 + m + 2) fun w ↦ ?_
  let a := w 0
  let c := w (Fin.succ 0)
  let v : Fin (p + 1) → TangentSpace I x := fun l ↦ w l.succ.succ
  have hRHS : evalCov I M (1 + m + 2)
      (iteratedRicci I M (m + 2) x -
        permCov I M (1 + m + 2) (swap01Perm (1 + m + 1)) (iteratedRicci I M (m + 2) x)) w =
      - ∑ l : Fin (p + 1),
          evalCov I M p (T x) (Function.update v l
            ((leviCivitaConnection I M).curvatureTensor x a c (v l))) := by
    rw [evalCov_sub, evalCov_permCov]
    have hsw : w ∘ (swap01Perm (1 + m + 1)) = Fin.cons c (Fin.cons a v) := by
      ext k; refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun k'' ↦ ?_) k') k
      · simp [swap01Perm, c]
      · simp [swap01Perm, a]
      · simp only [Function.comp_apply, swap01Perm_succ2, Fin.cons_succ, v]
    have hw : w = Fin.cons a (Fin.cons c v) := by
      ext k; refine Fin.cases rfl (fun k' ↦ Fin.cases rfl (fun _ ↦ rfl) k') k
    rw [hsw]; conv_lhs => rw [hw]
    simp only [iteratedRicci_succ, evalCov_cons]
    exact covFormDeriv_comm_apply I M p (contMDiff_iteratedRicci I M m) x a c v
  rw [hRHS, rmCommExpr, evalRicciStar_sumFin, evalCov_sum]
  have hsum_eq :
      ∑ l : Fin (m + 2), evalCov I M (1 + m + 2) (evalRicciStar I M (rmCommSlotExpr m l) x) w =
      - ∑ l : Fin (m + 2),
          evalCov I M p (T x) (Function.update v ⟨l.val, by omega⟩
            ((leviCivitaConnection I M).curvatureTensor x a c (v ⟨l.val, by omega⟩))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let l' : Fin (p + 1) := ⟨l.val, by omega⟩
    have hcurv :
        evalCov I M p (T x) (Function.update v l'
            ((leviCivitaConnection I M).curvatureTensor x a c (v l'))) =
        ∑ j, riemannTensorCLM I M x a c (v l') (b j) *
            evalCov I M p (T x) (Function.update v l' (b j)) := by
      rw [← sum_inner_mul_evalCov_update I M p b (T x) v l']
      exact Finset.sum_congr rfl fun j _ ↦ by rw [riemannTensorCLM_apply]
    have hkn :
        ∑ j, riemannTensorCLM I M x a c (v l') (b j) *
            evalCov I M p (T x) (Function.update v l' (b j)) =
          (⟪c, v l'⟫ * ∑ j, ricciTensorCLM I M x a (b j) *
              evalCov I M p (T x) (Function.update v l' (b j))) -
          ricciTensorCLM I M x a (v l') * evalCov I M p (T x) (Function.update v l' c) +
          ricciTensorCLM I M x c (v l') * evalCov I M p (T x) (Function.update v l' a) -
          (⟪a, v l'⟫ * ∑ j, ricciTensorCLM I M x c (b j) *
              evalCov I M p (T x) (Function.update v l' (b j))) -
          (1 / 2) * ((leviCivitaConnection I M).scalarCurvature x * ⟪c, v l'⟫ *
              evalCov I M p (T x) (Function.update v l' a)) +
          (1 / 2) * ((leviCivitaConnection I M).scalarCurvature x * ⟪a, v l'⟫ *
              evalCov I M p (T x) (Function.update v l' c)) := by
      have hterm_j (j) :
          riemannTensorCLM I M x a c (v l') (b j) *
              evalCov I M p (T x) (Function.update v l' (b j)) =
            ⟪c, v l'⟫ * (ricciTensorCLM I M x a (b j) *
                evalCov I M p (T x) (Function.update v l' (b j))) -
            ricciTensorCLM I M x a (v l') * (⟪c, b j⟫ *
                evalCov I M p (T x) (Function.update v l' (b j))) +
            ricciTensorCLM I M x c (v l') * (⟪a, b j⟫ *
                evalCov I M p (T x) (Function.update v l' (b j))) -
            ⟪a, v l'⟫ * (ricciTensorCLM I M x c (b j) *
                evalCov I M p (T x) (Function.update v l' (b j))) -
            ((1 / 2) * ((leviCivitaConnection I M).scalarCurvature x * ⟪c, v l'⟫)) *
                (⟪a, b j⟫ * evalCov I M p (T x) (Function.update v l' (b j))) +
            ((1 / 2) * ((leviCivitaConnection I M).scalarCurvature x * ⟪a, v l'⟫)) *
                (⟪c, b j⟫ * evalCov I M p (T x) (Function.update v l' (b j))) := by
        rw [riemannTensorCLM_dim_three I M hdim x a c (v l') (b j)]; ring
      simp only [hterm_j, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_inner_mul_evalCov_update I M p b (T x) v l']
      ring
    have hbase (z : Fin (1 + m + 2 + 1) → TangentSpace I x) :
        evalCov I M (1 + m + 2) (evalRicciStar I M (baseRicExpr m) x) z =
          ricciTensorCLM I M x (z 0) (z ⟨1, by omega⟩) *
            evalCov I M p (T x) (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) := by
      simp only [baseRicExpr, evalRicciStar_cast, evalCov_covFormCast, evalRicciStar_castWeight,
        evalRicciStar_base, evalCov_prodCov]
      congr 1
      · simp only [evalCov_succ, evalCov_zero, Fin.tail, iteratedRicci_zero]
        rfl
      · congr 1; ext r; exact congrArg z (Fin.ext (by dsimp; omega))
    have ht2_fn (z : Fin (1 + m + 2 + 1) → TangentSpace I x) :
        evalCov I M (1 + m + 2)
            (evalRicciStar I M (.perm (rmTerm2Perm m l) (baseRicExpr m)) x) z =
          ricciTensorCLM I M x (z 0) (z ⟨l.val + 2, by omega⟩) *
            evalCov I M p (T x)
              (Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l'
                (z ⟨1, by omega⟩)) := by
      rw [evalRicciStar_perm, evalCov_permCov, hbase]
      have hr : (fun r : Fin (p + 1) ↦ z (rmTerm2Perm m l ⟨r.val + 2, by omega⟩)) =
          Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l' (z ⟨1, by omega⟩) := by
        ext r; by_cases hrl : r = l'
        · subst hrl
          rw [show (⟨l'.val + 2, by omega⟩ : Fin (1 + m + 2 + 1)) = ⟨l.val + 2, by omega⟩ from rfl]
          simp [rmTerm2Perm]
        · have hne : r.val ≠ l.val := fun h ↦ hrl (Fin.ext (by dsimp [l']; omega))
          rw [rmTerm2Perm_add2_ne m l (by omega) hne, Function.update_of_ne hrl]
      simp only [Function.comp_apply, rmTerm2Perm_zero, rmTerm2Perm_one]; rw [hr]
    have ht1_fn (z : Fin (1 + m + 2 + 1) → TangentSpace I x) :
        evalCov I M (1 + m + 2)
            (evalRicciStar I M (.trace (.perm (rmTerm1Perm m l)
              (.metricProd (baseRicExpr m)))) x) z =
          ⟪z ⟨1, by omega⟩, z ⟨l.val + 2, by omega⟩⟫ *
            ∑ j, ricciTensorCLM I M x (z 0) (b j) *
              evalCov I M p (T x)
                (Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l' (b j)) := by
      rw [evalRicciStar_trace, traceCov_eq_sum I M (1 + m + 2) b, evalCov_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let u : Fin (1 + m + 4 + 1) → TangentSpace I x := Fin.cons (b j) (Fin.cons (b j) z)
      have hcons :
          evalCov I M (1 + m + 2)
              (evalRicciStar I M (.perm (rmTerm1Perm m l) (.metricProd (baseRicExpr m)))
                x (b j) (b j)) z =
          evalCov I M (1 + m + 4)
              (evalRicciStar I M (.perm (rmTerm1Perm m l) (.metricProd (baseRicExpr m))) x) u := by
        simp [u]
      rw [hcons, evalRicciStar_perm, evalCov_permCov, evalRicciStar_metricProd,
        evalCov_metricProdCov I M (1 + m + 2), hbase]
      have hu_r (r : Fin (p + 1)) :
          u (rmTerm1Perm m l ⟨r.val + 4, by omega⟩) =
            Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l' (b j) r := by
        by_cases hrl : r = l'
        · subst hrl
          rw [show (⟨l'.val + 4, by omega⟩ : Fin (1 + m + 4 + 1)) = ⟨l.val + 4, by omega⟩ from rfl,
            rmTerm1Perm_add4_self, Function.update_self,
            show (⟨1, by omega⟩ : Fin (1 + m + 4 + 1)) = (0 : Fin (1 + m + 3 + 1)).succ from rfl]
          simp [u]
        · have hne : r.val ≠ l.val := fun h ↦ hrl (Fin.ext (by dsimp [l']; omega))
          rw [rmTerm1Perm_add4_ne m l (by omega) hne, Function.update_of_ne hrl,
            show (⟨r.val + 4, by omega⟩ : Fin (1 + m + 4 + 1)) =
              (⟨r.val + 2, by omega⟩ : Fin (1 + m + 2 + 1)).succ.succ from Fin.ext (by simp)]
          simp only [u, Fin.cons_succ]
      have hu_0 : u (rmTerm1Perm m l 0) = z ⟨1, by omega⟩ := by
        rw [rmTerm1Perm_zero, show (⟨3, by omega⟩ : Fin (1 + m + 4 + 1)) =
          (⟨1, by omega⟩ : Fin (1 + m + 2 + 1)).succ.succ from Fin.ext rfl]
        simp only [u, Fin.cons_succ]
      have hu_1 : u (rmTerm1Perm m l 1) = z ⟨l.val + 2, by omega⟩ := by
        rw [rmTerm1Perm_one, show (⟨l.val + 4, by omega⟩ : Fin (1 + m + 4 + 1)) =
          (⟨l.val + 2, by omega⟩ : Fin (1 + m + 2 + 1)).succ.succ from Fin.ext (by simp)]
        simp only [u, Fin.cons_succ]
      have hu_2 : u (rmTerm1Perm m l (0 : Fin (1 + m + 2 + 1)).succ.succ) = z 0 := by
        rw [show (0 : Fin (1 + m + 2 + 1)).succ.succ = ⟨2, by omega⟩ from Fin.ext rfl,
          rmTerm1Perm_two, show (⟨2, by omega⟩ : Fin (1 + m + 4 + 1)) =
            (0 : Fin (1 + m + 2 + 1)).succ.succ from Fin.ext rfl]
        simp only [u, Fin.cons_succ]
      have hu_3 : u (rmTerm1Perm m l (⟨1, by omega⟩ : Fin (1 + m + 2 + 1)).succ.succ) = b j := by
        rw [show (⟨1, by omega⟩ : Fin (1 + m + 2 + 1)).succ.succ = ⟨3, by omega⟩ from Fin.ext rfl,
          rmTerm1Perm_three]; rfl
      have hu_r' : (fun r : Fin (p + 1) ↦
            u (rmTerm1Perm m l (⟨r.val + 2, by omega⟩ : Fin (1 + m + 2 + 1)).succ.succ)) =
          Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l' (b j) := by
        ext r
        rw [show (⟨r.val + 2, by omega⟩ : Fin (1 + m + 2 + 1)).succ.succ =
            ⟨r.val + 4, by omega⟩ from
          Fin.ext (by simp), hu_r r]
      simp only [Function.comp_apply, hu_0, hu_1, hu_2, hu_3]; rw [hu_r']
    have ht5_fn (z : Fin (1 + m + 2 + 1) → TangentSpace I x) :
        evalCov I M (1 + m + 2)
            (evalRicciStar I M (.perm (rmTerm5Perm m l)
              (.metricProd (.trace (baseRicExpr m)))) x) z =
          (leviCivitaConnection I M).scalarCurvature x *
            ⟪z ⟨1, by omega⟩, z ⟨l.val + 2, by omega⟩⟫ *
            evalCov I M p (T x)
              (Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l' (z 0)) := by
      rw [evalRicciStar_perm, evalCov_permCov, evalRicciStar_metricProd,
        evalCov_metricProdCov I M (1 + m), evalRicciStar_trace, traceCov_eq_sum I M (1 + m) b,
        evalCov_sum]
      have hr (r : Fin (p + 1)) :
          z (rmTerm5Perm m l r.succ.succ) =
            Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l' (z 0) r := by
        by_cases hrl : r = l'
        · subst hrl; rw [rmTerm5Perm_succ2_self, Function.update_self]
        · have hne : r.val ≠ l.val := fun h ↦ hrl (Fin.ext (by dsimp [l']; omega))
          rw [rmTerm5Perm_succ2_ne m l r hne, Function.update_of_ne hrl]
      have htr_eq :
          ∑ j, evalCov I M (1 + m) (evalRicciStar I M (baseRicExpr m) x (b j) (b j))
              (fun i : Fin (1 + m + 1) ↦ z (rmTerm5Perm m l i.succ.succ)) =
          (leviCivitaConnection I M).scalarCurvature x *
            evalCov I M p (T x)
              (Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l' (z 0)) := by
        rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        let g' : Fin (1 + m + 2 + 1) → TangentSpace I x :=
          Fin.cons (b j) (Fin.cons (b j)
            (fun i : Fin (1 + m + 1) ↦ z (rmTerm5Perm m l i.succ.succ)))
        have hc :
            evalCov I M (1 + m) (evalRicciStar I M (baseRicExpr m) x (b j) (b j))
                (fun i : Fin (1 + m + 1) ↦ z (rmTerm5Perm m l i.succ.succ)) =
            evalCov I M (1 + m + 2) (evalRicciStar I M (baseRicExpr m) x) g' := by simp [g']
        rw [hc, hbase]
        have hr' : (fun r : Fin (p + 1) ↦ g' ⟨r.val + 2, by omega⟩) =
            Function.update (fun r : Fin (p + 1) ↦ z ⟨r.val + 2, by omega⟩) l' (z 0) := by
          ext r
          rw [show (⟨r.val + 2, by omega⟩ : Fin (1 + m + 2 + 1)) =
              r.succ.succ from Fin.ext (by simp)]
          simp only [g', Fin.cons_succ, hr r]
        have hg0 : g' 0 = b j := rfl
        have hg1 : g' ⟨1, by omega⟩ = b j := by
          rw [show (⟨1, by omega⟩ : Fin (1 + m + 2 + 1)) = (0 : Fin (1 + m + 2)).succ from rfl]
          simp [g']
        rw [hg0, hg1, hr', ricciTensorCLM_apply]
      simp only [Function.comp_apply, rmTerm5Perm_zero, rmTerm5Perm_one]; rw [htr_eq]; ring
    have hsw_w : w ∘ swap01Perm (1 + m + 1) =
        fun k : Fin (1 + m + 2 + 1) ↦ if k.val = 0 then c else if k.val = 1 then a else w k := by
      ext k; refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun k'' ↦ ?_) k') k
      · simp [swap01Perm, c]
      · simp [swap01Perm, a]
      · simp [swap01Perm_succ2]
    have hsw0 : (w ∘ swap01Perm (1 + m + 1)) 0 = c := by rw [hsw_w]; simp
    have hsw1 : (w ∘ swap01Perm (1 + m + 1)) ⟨1, by omega⟩ = a := by rw [hsw_w]; simp
    have hsw_r (r : Fin (p + 1)) :
        (w ∘ swap01Perm (1 + m + 1)) ⟨r.val + 2, by omega⟩ = v r := by
      rw [hsw_w]; simp only [v, show ¬(r.val + 2 = 0) by omega, show ¬(r.val + 2 = 1) by omega,
        ↓reduceIte]
      exact congrArg w (Fin.ext (by simp))
    have hw_r : (fun r : Fin (p + 1) ↦ w ⟨r.val + 2, by omega⟩) = v := by
      ext r; exact congrArg w (Fin.ext (by simp))
    unfold rmCommSlotExpr; dsimp only
    rw [evalRicciStar_smul, evalRicciStar_add, evalRicciStar_add, evalRicciStar_add,
      evalRicciStar_add, evalRicciStar_add, evalRicciStar_smul, evalRicciStar_smul,
      evalRicciStar_smul, evalRicciStar_smul, evalCov_smul, evalCov_add, evalCov_add,
      evalCov_add, evalCov_add, evalCov_add, evalCov_smul, evalCov_smul, evalCov_smul,
      evalCov_smul, ht1_fn w, ht2_fn w, ht5_fn w,
      evalRicciStar_perm, evalCov_permCov, ht2_fn (w ∘ swap01Perm (1 + m + 1)),
      evalRicciStar_perm, evalCov_permCov, ht1_fn (w ∘ swap01Perm (1 + m + 1)),
      evalRicciStar_perm, evalCov_permCov, ht5_fn (w ∘ swap01Perm (1 + m + 1)),
      show w ⟨1, by omega⟩ = c from rfl,
      show w ⟨l.val + 2, by omega⟩ = v l' from congrArg w (Fin.ext (by simp [l'])),
      hsw0, hsw1, hsw_r l',
      show (fun r : Fin (p + 1) ↦ (w ∘ swap01Perm (1 + m + 1)) ⟨r.val + 2, by omega⟩) = v from
        funext hsw_r, hw_r, hcurv, hkn]
    ring
  rw [hsum_eq]; congr 1
  exact Fintype.sum_equiv (finCongr (by omega : m + 2 = p + 1)) _ _ fun _ ↦ rfl

private theorem commLap_term1 (hdim : finrank ℝ E = 3) (m : ℕ) (x : M)
    (u : TangentSpace I x) (w : Fin (1 + (m + 1) + 1) → TangentSpace I x) :
    evalCov I M (1 + (m + 1))
        (evalRicciStar I M (.perm (cycleThreePerm (1 + m))
          (.cast (by omega) (rmCommExpr (m + 1)))) x u u) w =
      evalCov I M (1 + m) (iteratedRicci I M (m + 3) x (w 0) u u) (Fin.tail w) -
        evalCov I M (1 + m) (iteratedRicci I M (m + 3) x u (w 0) u) (Fin.tail w) := by
  let vec : Fin (1 + m + 4) → TangentSpace I x := Fin.cons u (Fin.cons u w)
  have hcons :
      evalCov I M (1 + (m + 1))
          (evalRicciStar I M (.perm (cycleThreePerm (1 + m))
            (.cast (by omega) (rmCommExpr (m + 1)))) x u u) w =
      evalCov I M (1 + m + 3)
          (permCov I M (1 + m + 3) (cycleThreePerm (1 + m))
            (covFormCast I M (by omega) (evalRicciStar I M (rmCommExpr (m + 1)) x))) vec := by
    rw [evalRicciStar_perm, evalRicciStar_cast]
    change evalCov I M (1 + m + 1) _ w = _
    simp [vec]
  rw [hcons, evalCov_permCov, evalCov_covFormCast, evalRicciStar_rmCommExpr I M hdim (m + 1) x,
    evalCov_sub, evalCov_permCov]
  let vec1 : Fin (1 + (m + 1) + 2 + 1) → TangentSpace I x :=
    Fin.cons (w 0) (Fin.cons u (Fin.cons u (Fin.tail w)))
  have hcyc :
      (fun k : Fin (1 + (m + 1) + 2 + 1) ↦
        (vec ∘ cycleThreePerm (1 + m)) (Fin.cast (by omega) k)) = vec1 := by
    ext k
    refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun k'' ↦ Fin.cases ?_ (fun k''' ↦ ?_) k'') k') k
    · rw [Function.comp_apply, show Fin.cast (by omega : 1 + (m + 1) + 2 + 1 = 1 + m + 4) 0 = 0
        from Fin.ext rfl, cycleThreePerm_zero]
      simp only [vec, vec1, Fin.cons_zero, Fin.cons_succ]
    · rw [Function.comp_apply, show Fin.cast (by omega : 1 + (m + 1) + 2 + 1 = 1 + m + 4)
        (Fin.succ 0) = Fin.succ 0 from Fin.ext rfl, cycleThreePerm_succ_zero]
      simp only [vec, vec1, Fin.cons_zero, Fin.cons_succ]
    · rw [Function.comp_apply, show Fin.cast (by omega : 1 + (m + 1) + 2 + 1 = 1 + m + 4)
        (Fin.succ (Fin.succ 0)) = Fin.succ (Fin.succ 0) from Fin.ext rfl,
        cycleThreePerm_succ_succ_zero]
      simp only [vec, vec1, Fin.cons_zero, Fin.cons_succ]
    · have hcast : Fin.cast (by omega : 1 + (m + 1) + 2 + 1 = 1 + m + 4) k'''.succ.succ.succ =
          (Fin.cast (by omega) k''').succ.succ.succ := Fin.ext (by simp)
      simp only [Function.comp_apply, hcast, cycleThreePerm_succ3, vec, vec1, Fin.cons_succ,
        Fin.tail]
      exact congrArg w (Fin.ext (by simp))
  have hcyc_sw :
      (fun k : Fin (1 + (m + 1) + 2 + 1) ↦ vec1 (swap01Perm (1 + (m + 1) + 1) k)) =
      Fin.cons u (Fin.cons (w 0) (Fin.cons u (Fin.tail w))) := by
    ext k; refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun k'' ↦ ?_) k') k
    · simp only [swap01Perm, Equiv.swap_apply_left, vec1, Fin.cons_zero, Fin.cons_succ]
    · simp only [swap01Perm, Equiv.swap_apply_right, vec1, Fin.cons_zero, Fin.cons_succ]
    · simp only [swap01Perm_succ2, vec1, Fin.cons_succ]
  rw [hcyc]
  change evalCov I M (1 + (m + 1) + 2) (iteratedRicci I M (m + 1 + 2) x) vec1 -
    evalCov I M (1 + (m + 1) + 2) (iteratedRicci I M (m + 1 + 2) x)
      (fun k ↦ vec1 (swap01Perm (1 + (m + 1) + 1) k)) = _
  rw [hcyc_sw]
  simp only [vec1, evalCov_cons]
  change evalCov I M ((1 + m) + 1) (iteratedRicci I M (m + 3) x (w 0) u)
        (Fin.cons u (Fin.tail w)) -
      evalCov I M ((1 + m) + 1) (iteratedRicci I M (m + 3) x u (w 0))
        (Fin.cons u (Fin.tail w)) = _
  simp only [evalCov_cons]

private theorem commLap_term2 (hdim : finrank ℝ E = 3) (m : ℕ) (x : M)
    (u : TangentSpace I x) (w : Fin (1 + (m + 1) + 1) → TangentSpace I x) :
    evalCov I M (1 + (m + 1))
        (evalRicciStar I M (.perm (swap12Perm (1 + (m + 1)))
          (.cast (by omega) (rmCommExpr m).deriv)) x u u) w =
      evalCov I M (1 + m) (iteratedRicci I M (m + 3) x u (w 0) u) (Fin.tail w) -
        evalCov I M (1 + m) (iteratedRicci I M (m + 3) x u u (w 0)) (Fin.tail w) := by
  let vec : Fin (1 + (m + 1) + 2 + 1) → TangentSpace I x := Fin.cons u (Fin.cons u w)
  have hcons :
      evalCov I M (1 + (m + 1))
          (evalRicciStar I M (.perm (swap12Perm (1 + (m + 1)))
            (.cast (by omega) (rmCommExpr m).deriv)) x u u) w =
      evalCov I M (1 + (m + 1) + 2)
          (permCov I M (1 + (m + 1) + 2) (swap12Perm (1 + (m + 1)))
            (covFormCast I M (by omega) (evalRicciStar I M (rmCommExpr m).deriv x))) vec := by
    rw [evalRicciStar_perm, evalRicciStar_cast]; simp [vec]
  have hrm_eq : evalRicciStar I M (rmCommExpr m) =
      fun y ↦ iteratedRicci I M (m + 2) y -
        permCov I M (1 + m + 2) (swap01Perm (1 + m + 1)) (iteratedRicci I M (m + 2) y) :=
    funext (evalRicciStar_rmCommExpr I M hdim m)
  have hderiv_rm : evalRicciStar I M (rmCommExpr m).deriv x =
      iteratedRicci I M (m + 3) x -
        permCov I M (1 + m + 2 + 1) (liftPermZero (swap01Perm (1 + m + 1)))
          (iteratedRicci I M (m + 3) x) := by
    rw [← covFormDeriv_evalRicciStar I M (rmCommExpr m) x, hrm_eq,
      covFormDeriv_sub I M (1 + m + 2) (contMDiff_iteratedRicci I M (m + 2))
        (contMDiff_permCov I M (1 + m + 2) (swap01Perm (1 + m + 1))
          (contMDiff_iteratedRicci I M (m + 2))) x,
      covFormDeriv_permCov I M (1 + m + 2) (swap01Perm (1 + m + 1))
        (contMDiff_iteratedRicci I M (m + 2)) x]
    simp only [iteratedRicci_succ]; rfl
  rw [hcons, evalCov_permCov, evalCov_covFormCast, hderiv_rm, evalCov_sub, evalCov_permCov]
  let vec2 : Fin (1 + m + 2 + 1 + 1) → TangentSpace I x :=
    Fin.cons u (Fin.cons (w 0) (Fin.cons u (Fin.tail w)))
  have hsw12 :
      (fun k : Fin (1 + m + 2 + 1 + 1) ↦
        (vec ∘ swap12Perm (1 + (m + 1))) (Fin.cast (by omega) k)) = vec2 := by
    ext k
    refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun k'' ↦ Fin.cases ?_ (fun k''' ↦ ?_) k'') k') k
    · rw [Function.comp_apply, show Fin.cast (by omega : 1 + m + 2 + 1 + 1 = 1 + (m + 1) + 2 + 1)
        0 = 0 from Fin.ext rfl, swap12Perm_zero]
      simp only [vec, vec2, Fin.cons_zero]
    · have h1 : swap12Perm (1 + (m + 1)) (Fin.succ 0) = Fin.succ (Fin.succ 0) := by
        simp [swap12Perm]
      rw [Function.comp_apply, show Fin.cast (by omega : 1 + m + 2 + 1 + 1 = 1 + (m + 1) + 2 + 1)
        (Fin.succ 0) = Fin.succ 0 from Fin.ext rfl, h1]
      simp only [vec, vec2, Fin.cons_zero, Fin.cons_succ]
    · have h2 : swap12Perm (1 + (m + 1)) (Fin.succ (Fin.succ 0)) = Fin.succ 0 := by
        simp [swap12Perm]
      rw [Function.comp_apply, show Fin.cast (by omega : 1 + m + 2 + 1 + 1 = 1 + (m + 1) + 2 + 1)
        (Fin.succ (Fin.succ 0)) = Fin.succ (Fin.succ 0) from Fin.ext rfl, h2]
      simp only [vec, vec2, Fin.cons_zero, Fin.cons_succ]
    · have hcast : Fin.cast (by omega : 1 + m + 2 + 1 + 1 = 1 + (m + 1) + 2 + 1)
          k'''.succ.succ.succ = (Fin.cast (by omega) k''').succ.succ.succ := Fin.ext (by simp)
      simp only [Function.comp_apply, hcast, swap12Perm_succ3, vec, vec2, Fin.cons_succ, Fin.tail]
      exact congrArg w (Fin.ext (by simp))
  have hsw12_lift :
      (fun k : Fin (1 + m + 2 + 1 + 1) ↦ vec2 (liftPermZero (swap01Perm (1 + m + 1)) k)) =
      Fin.cons u (Fin.cons u (Fin.cons (w 0) (Fin.tail w))) := by
    ext k
    refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun k'' ↦ Fin.cases ?_ (fun k''' ↦ ?_) k'') k') k
    · simp only [liftPermZero_zero, vec2, Fin.cons_zero]
    · rw [liftPermZero_succ, swap01Perm, Equiv.swap_apply_left]
      simp only [vec2, Fin.cons_zero, Fin.cons_succ]
    · rw [liftPermZero_succ, swap01Perm, Equiv.swap_apply_right]
      simp only [vec2, Fin.cons_zero, Fin.cons_succ]
    · simp only [liftPermZero_succ, swap01Perm_succ2, vec2, Fin.cons_succ]
  rw [hsw12]
  change evalCov I M (1 + m + 2 + 1) (iteratedRicci I M (m + 3) x) vec2 -
    evalCov I M (1 + m + 2 + 1) (iteratedRicci I M (m + 3) x)
      (fun k ↦ vec2 (liftPermZero (swap01Perm (1 + m + 1)) k)) = _
  rw [hsw12_lift]; simp [vec2]

/-- Exact 3D Bochner–Ricci commutator identity:
`∇ (Δ (∇^m Ric)) - Δ (∇^{m+1} Ric) = evalRicciStar (commLapExpr m)`. -/
theorem evalRicciStar_commLapExpr (hdim : finrank ℝ E = 3) (m : ℕ) (x : M) :
    covFormDeriv I M (1 + m) (covFormLaplacian I M (1 + m) (iteratedRicci I M m)) x -
      covFormLaplacian I M (1 + (m + 1)) (iteratedRicci I M (m + 1)) x =
      evalRicciStar I M (commLapExpr m) x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  refine covForm_ext I M (1 + (m + 1)) fun w ↦ ?_
  rw [evalCov_sub]
  have hL1 :
      evalCov I M (1 + (m + 1))
        (covFormDeriv I M (1 + m) (covFormLaplacian I M (1 + m) (iteratedRicci I M m)) x) w =
      ∑ i, evalCov I M (1 + m)
        (iteratedRicci I M (m + 3) x (w 0) (b i) (b i)) (Fin.tail w) := by
    change evalCov I M ((1 + m) + 1)
      (covFormDeriv I M (1 + m) (covFormLaplacian I M (1 + m) (iteratedRicci I M m)) x) w = _
    rw [evalCov_succ,
      covFormDeriv_covFormLaplacian_eq_sum I M (1 + m) (contMDiff_iteratedRicci I M m) x b (w 0),
      evalCov_sum]
    simp only [iteratedRicci_succ]; rfl
  rw [hL1,
    covFormLaplacian_eq_sum_covFormDeriv I M (1 + (m + 1))
      (contMDiff_iteratedRicci I M (m + 1)) x b,
    evalCov_sum, ← Finset.sum_sub_distrib, commLapExpr, evalRicciStar_add, evalCov_add,
    evalRicciStar_trace, evalRicciStar_trace, traceCov_eq_sum I M (1 + (m + 1)) b,
    traceCov_eq_sum I M (1 + (m + 1)) b, evalCov_sum, evalCov_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [commLap_term1 I M hdim m x (b i) w, commLap_term2 I M hdim m x (b i) w]
  have hLHS :
      evalCov I M (1 + (m + 1)) (covFormDeriv I M (1 + (m + 1) + 1)
        (covFormDeriv I M (1 + (m + 1)) (iteratedRicci I M (m + 1))) x (b i) (b i)) w =
      evalCov I M (1 + m) (iteratedRicci I M (m + 3) x (b i) (b i) (w 0)) (Fin.tail w) := by
    change evalCov I M ((1 + m) + 1) (covFormDeriv I M (1 + (m + 1) + 1)
      (covFormDeriv I M (1 + (m + 1)) (iteratedRicci I M (m + 1))) x (b i) (b i)) w = _
    rw [evalCov_succ]; simp only [iteratedRicci_succ]; rfl
  rw [hLHS]; ring

/-- Exact evaluation of `connActExpr m`: matches the connection-variation action
`- ∑_l (∇^m Ric)(update v l (connVariation (-2 Ric) x u (v l)))`. -/
theorem evalRicciStar_connActExpr (m : ℕ) (x : M) (u : TangentSpace I x)
    (v : Fin (1 + m + 1) → TangentSpace I x) :
    evalCov I M (1 + (m + 1)) (evalRicciStar I M (connActExpr m) x) (Fin.cons u v) =
      - ∑ l : Fin (1 + m + 1),
          evalCov I M (1 + m) (iteratedRicci I M m x)
            (Function.update v l
              (connVariation (fun y ↦ (-2 : ℝ) • ricciTensorCLM I M y) x u (v l))) := by
  classical
  let p := 1 + m
  let T := iteratedRicci I M m
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (-2 : ℝ) • ricciTensorCLM I M y
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_covForm_const_smul I M 1 (-2 : ℝ) (contMDiff_ricciTensorCLM I M)
  have hconn_inner (a c d : TangentSpace I x) :
      ⟪connVariation h x a c, d⟫ =
        -(iteratedRicci I M 1 x a c d + iteratedRicci I M 1 x c a d -
          iteratedRicci I M 1 x d a c) := by
    have h2 := two_mul_inner_connVariation (I := I) (M := M) h x a c d
    have hderiv (z₁ z₂ z₃ : TangentSpace I x) :
        bilinTensorConn I M h x z₁ z₂ z₃ = -2 * iteratedRicci I M 1 x z₁ z₂ z₃ := by
      rw [← covFormConn_one_eq_bilinTensorConn_apply I M hh x z₁, ← covFormDeriv_apply I M 1 h x z₁,
        covFormDeriv_const_smul I M 1 (-2 : ℝ) (contMDiff_ricciTensorCLM I M) x]
      simp [smul_apply, smul_eq_mul]
    rw [hderiv a c d, hderiv c a d, hderiv d a c] at h2; linarith
  have hbase (z : Fin (1 + (m + 1) + 2 + 1) → TangentSpace I x) :
      evalCov I M (1 + (m + 1) + 2) (evalRicciStar I M (baseDRicExpr m) x) z =
        iteratedRicci I M 1 x (z 0) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩) *
          evalCov I M p (T x) (fun r : Fin (p + 1) ↦ z ⟨r.val + 3, by omega⟩) := by
    simp only [baseDRicExpr, evalRicciStar_cast, evalCov_covFormCast, evalRicciStar_castWeight,
      evalRicciStar_base, evalCov_prodCov]
    congr 1
    · simp only [evalCov_succ, evalCov_zero, Fin.tail]
      rfl
    · congr 1; ext r; exact congrArg z (Fin.ext (by dsimp; omega))
  rw [connActExpr, evalRicciStar_sumFin, evalCov_sum]
  have hsum_eq :
      ∑ l : Fin (m + 2),
          evalCov I M (1 + (m + 1)) (evalRicciStar I M (connActSlotExpr m l) x) (Fin.cons u v) =
      - ∑ l : Fin (m + 2),
          evalCov I M p (T x)
            (Function.update v ⟨l.val, by omega⟩ (connVariation h x u (v ⟨l.val, by omega⟩))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let l' : Fin (p + 1) := ⟨l.val, by omega⟩
    have hRHS_l :
        - evalCov I M p (T x) (Function.update v l' (connVariation h x u (v l'))) =
        ∑ j, (iteratedRicci I M 1 x u (v l') (b j) +
            iteratedRicci I M 1 x (v l') u (b j) -
            iteratedRicci I M 1 x (b j) u (v l')) *
          evalCov I M p (T x) (Function.update v l' (b j)) := by
      rw [← sum_inner_mul_evalCov_update I M p b (T x) v l', ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hconn_inner]; ring
    rw [hRHS_l]
    unfold connActSlotExpr
    rw [evalRicciStar_add, evalRicciStar_add, evalRicciStar_smul, evalRicciStar_trace,
      evalRicciStar_trace, evalRicciStar_trace, evalCov_add, evalCov_add, evalCov_smul,
      traceCov_eq_sum I M (1 + (m + 1)) b, traceCov_eq_sum I M (1 + (m + 1)) b,
      traceCov_eq_sum I M (1 + (m + 1)) b, evalCov_sum, evalCov_sum, evalCov_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let z : Fin (1 + (m + 1) + 2 + 1) → TangentSpace I x :=
      Fin.cons (b j) (Fin.cons (b j) (Fin.cons u v))
    have hz0 : z 0 = b j := rfl
    have hz1 : z ⟨1, by omega⟩ = b j := rfl
    have hz2 : z ⟨2, by omega⟩ = u := rfl
    have hzr (r : Fin (p + 1)) : z ⟨r.val + 3, by omega⟩ = v r := by
      rw [show (⟨r.val + 3, by omega⟩ : Fin (1 + (m + 1) + 2 + 1)) = r.succ.succ.succ from
        Fin.ext (by simp)]; simp [z]
    have hzl : z ⟨l.val + 3, by omega⟩ = v l' := hzr l'
    have hcons_perm (σ : Equiv.Perm (Fin (1 + (m + 1) + 2 + 1))) :
        evalCov I M (1 + (m + 1))
            (evalRicciStar I M (.perm σ (baseDRicExpr m)) x (b j) (b j)) (Fin.cons u v) =
        evalCov I M (1 + (m + 1) + 2) (evalRicciStar I M (baseDRicExpr m) x) (z ∘ σ) := by
      rw [show evalCov I M (1 + (m + 1))
          (evalRicciStar I M (.perm σ (baseDRicExpr m)) x (b j) (b j)) (Fin.cons u v) =
        evalCov I M (1 + (m + 1) + 2) (evalRicciStar I M (.perm σ (baseDRicExpr m)) x) z by
          simp [z], evalRicciStar_perm, evalCov_permCov]
    have hAr (r : Fin (p + 1)) :
        z (connTermAPerm m l ⟨r.val + 3, by omega⟩) = Function.update v l' (b j) r := by
      by_cases hrl : r = l'
      · subst hrl
        rw [show (⟨l'.val + 3, by omega⟩ : Fin (1 + (m + 1) + 2 + 1)) =
            ⟨l.val + 3, by omega⟩ from rfl,
          connTermAPerm_add3_self, hz1, Function.update_self]
      · have hne : r.val ≠ l.val := fun h ↦ hrl (Fin.ext (by dsimp [l']; omega))
        rw [connTermAPerm_add3_ne m l (by omega) hne, hzr r, Function.update_of_ne hrl]
    have hA_val :
        evalCov I M (1 + (m + 1) + 2) (evalRicciStar I M (baseDRicExpr m) x)
            (z ∘ connTermAPerm m l) =
        iteratedRicci I M 1 x u (v l') (b j) *
          evalCov I M p (T x) (Function.update v l' (b j)) := by
      rw [hbase]
      simp only [Function.comp_apply, connTermAPerm_zero, connTermAPerm_one, connTermAPerm_two,
        hz2, hzl, hz0, funext hAr]
    have hB_val :
        evalCov I M (1 + (m + 1) + 2) (evalRicciStar I M (baseDRicExpr m) x)
            (z ∘ connTermBPerm m l) =
        iteratedRicci I M 1 x (v l') u (b j) *
          evalCov I M p (T x) (Function.update v l' (b j)) := by
      rw [hbase]
      have hr : (fun r : Fin (p + 1) ↦ z (connTermBPerm m l ⟨r.val + 3, by omega⟩)) =
          Function.update v l' (b j) := by
        ext r; rw [connTermBPerm_add3 m l (by omega), hAr r]
      simp only [Function.comp_apply, connTermBPerm_zero, connTermBPerm_one, connTermBPerm_two,
        hzl, hz2, hz0]; rw [hr]
    have hC_val :
        evalCov I M (1 + (m + 1) + 2) (evalRicciStar I M (baseDRicExpr m) x)
            (z ∘ connTermCPerm m l) =
        iteratedRicci I M 1 x (b j) u (v l') *
          evalCov I M p (T x) (Function.update v l' (b j)) := by
      rw [hbase]
      have hr : (fun r : Fin (p + 1) ↦ z (connTermCPerm m l ⟨r.val + 3, by omega⟩)) =
          Function.update v l' (b j) := by
        ext r; by_cases hrl : r = l'
        · subst hrl
          rw [show (⟨l'.val + 3, by omega⟩ : Fin (1 + (m + 1) + 2 + 1)) =
              ⟨l.val + 3, by omega⟩ from rfl,
            connTermCPerm_add3_self, hz1, Function.update_self]
        · have hne : r.val ≠ l.val := fun h ↦ hrl (Fin.ext (by dsimp [l']; omega))
          rw [connTermCPerm_add3_ne m l (by omega) hne, hzr r, Function.update_of_ne hrl]
      simp only [Function.comp_apply, connTermCPerm_zero, connTermCPerm_one, connTermCPerm_two,
        hz0, hz2, hzl]; rw [hr]
    rw [hcons_perm (connTermAPerm m l), hcons_perm (connTermBPerm m l),
      hcons_perm (connTermCPerm m l), hA_val, hB_val, hC_val]
    ring
  rw [hsum_eq]; congr 1
  exact Fintype.sum_equiv (finCongr (by omega : m + 2 = p + 1)) _ _ fun _ ↦ rfl

end Verification

end TauCeti.Manifold
