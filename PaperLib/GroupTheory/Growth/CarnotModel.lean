module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.GroupTheory.Growth.HallModel
public import PaperLib.GroupTheory.Growth.TwoStepModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real Lie Group, Graded Carnot Group, Dilations, and Haar Measure

Given a `HallGroup G r`, this module constructs the real polynomial Lie group law (`mulReal`,
`invReal`), the graded Carnot group law (`carnotMul`, `carnotInv`), exact group dilations
(`dilate`), one-parameter Carnot rays (`carnotRay`), and proves:

1. Exact group axioms for `carnotMul` and `carnotInv` (via `topWeightedPart_bind₁`).
2. Exact homogeneity under `dilate`, exact 1-parameter subgroup law for `carnotRay g`, and
   agreement of `polyMul` and `carnotPoly` on all coordinates of weight at most $2$.
3. Preservation of Lebesgue measure under left Carnot translation (`volume_carnotMul_image`)
   and exact dilation volume scaling (`volume_dilate_image`).
4. Convergence of rescaled multiplication and rescaled discrete powers to `carnotMul` and
   `carnotRay` as $n \to \infty$.

## References

* P. Pansu, "Croissance des boules et des géodésiques fermées dans les nilvariétés",
  *Ergodic Theory Dynam. Systems* **3** (1983), no. 3, 415–445.
* E. Breuillard and E. Le Donne, "On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry", *Proc. Natl. Acad. Sci. USA* **110** (2013), no. 48,
  19220–19226.
-/

public section

namespace PaperLib.GroupTheory.Growth

section CarnotGroupLaws

variable {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)

private lemma eval_aeval_eq {σ τ : Type*} (x : τ → ℚ) (f : σ → MvPolynomial τ ℚ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval x (f s)) p := by
  rw [MvPolynomial.map_aeval]
  have hcomp : (MvPolynomial.eval x).comp (algebraMap ℚ (MvPolynomial τ ℚ)) = RingHom.id ℚ := by
    ext q
    simp [MvPolynomial.algebraMap_eq]
  rw [hcomp]
  rfl

private lemma aeval_ratCast_eq {σ : Type*} (v : σ → ℚ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval (fun i ↦ (v i : ℝ)) p = ((MvPolynomial.eval v p : ℚ) : ℝ) := by
  rw [MvPolynomial.aeval_def]
  change MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i ↦ (algebraMap ℚ ℝ) (v i)) p =
    (algebraMap ℚ ℝ) (MvPolynomial.eval₂ (RingHom.id ℚ) v p)
  rw [MvPolynomial.hom_eval₂]
  rfl

private lemma poly_eq_zero_of_nat_eval (p : Polynomial ℚ)
    (h : ∀ n : ℕ, p.eval (n : ℚ) = 0) : p = 0 := by
  by_contra hp
  have hinf : (Set.range (fun n : ℕ ↦ (n : ℚ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  exact hinf ((p.roots.toFinset.finite_toSet).subset fun x hx ↦ by
    obtain ⟨n, rfl⟩ := hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h n)))

/-- Real coordinates of a group element `g : G` in `Fin M.sys.dim → ℝ`. -/
@[expose] noncomputable def HallGroup.coordReal (g : G) : Fin M.sys.dim → ℝ :=
  fun l ↦ (M.sys.evalProd.symm g l : ℝ)

lemma HallGroup.coordReal_def (g : G) (l : Fin M.sys.dim) :
    M.coordReal g l = (M.sys.evalProd.symm g l : ℝ) := rfl

/-- Real polynomial Lie group multiplication on `ℝ^dim` extending `G`. -/
@[expose] noncomputable def HallGroup.mulReal (x y : Fin M.sys.dim → ℝ) : Fin M.sys.dim → ℝ :=
  fun l ↦ MvPolynomial.aeval (Sum.elim x y) (M.polyMul l)

lemma HallGroup.mulReal_def (x y : Fin M.sys.dim → ℝ) (l : Fin M.sys.dim) :
    M.mulReal x y l = MvPolynomial.aeval (Sum.elim x y) (M.polyMul l) := rfl

/-- Real polynomial Lie group inversion on `ℝ^dim` extending `G`. -/
@[expose] noncomputable def HallGroup.invReal (x : Fin M.sys.dim → ℝ) : Fin M.sys.dim → ℝ :=
  fun l ↦ MvPolynomial.aeval x (M.polyInv l)

/-- Graded Carnot group multiplication on `ℝ^dim` (top weighted-degree part of `polyMul`). -/
@[expose] noncomputable def HallGroup.carnotMul (x y : Fin M.sys.dim → ℝ) : Fin M.sys.dim → ℝ :=
  fun l ↦ MvPolynomial.aeval (Sum.elim x y) (M.carnotPoly l)

lemma HallGroup.carnotMul_def (x y : Fin M.sys.dim → ℝ) (l : Fin M.sys.dim) :
    M.carnotMul x y l = MvPolynomial.aeval (Sum.elim x y) (M.carnotPoly l) := rfl

/-- Graded Carnot group inversion on `ℝ^dim` (top weighted-degree part of `polyInv`). -/
@[expose] noncomputable def HallGroup.carnotInv (x : Fin M.sys.dim → ℝ) : Fin M.sys.dim → ℝ :=
  fun l ↦ MvPolynomial.aeval x (M.carnotInvPoly l)

/-- Graded Carnot dilation `δ_t(x)_l = t^{w_l} x_l`. -/
@[expose] def HallGroup.dilate (t : ℝ) (x : Fin M.sys.dim → ℝ) : Fin M.sys.dim → ℝ :=
  fun l ↦ t ^ (M.sys.wt l) * x l

lemma HallGroup.dilate_def (t : ℝ) (x : Fin M.sys.dim → ℝ) (l : Fin M.sys.dim) :
    M.dilate t x l = t ^ (M.sys.wt l) * x l := rfl

/-- One-parameter Carnot ray associated to `g : G`: leading coefficient of `powPoly g l`. -/
@[expose] noncomputable def HallGroup.carnotRay (g : G) (t : ℝ) : Fin M.sys.dim → ℝ :=
  fun l ↦ ((M.powPoly g l).coeff (M.sys.wt l) : ℝ) * t ^ (M.sys.wt l)

lemma HallGroup.carnotRay_def (g : G) (t : ℝ) (l : Fin M.sys.dim) :
    M.carnotRay g t l = ((M.powPoly g l).coeff (M.sys.wt l) : ℝ) * t ^ (M.sys.wt l) := rfl

/-- Rescaled Lie multiplication `δ_{1/t}(mulReal (δ_t x) (δ_t y))`. -/
@[expose] noncomputable def HallGroup.rescaledMul (t : ℝ) (x y : Fin M.sys.dim → ℝ) :
    Fin M.sys.dim → ℝ :=
  M.dilate (1 / t) (M.mulReal (M.dilate t x) (M.dilate t y))

lemma HallGroup.rescaledMul_def (t : ℝ) (x y : Fin M.sys.dim → ℝ) :
    M.rescaledMul t x y = M.dilate (1 / t) (M.mulReal (M.dilate t x) (M.dilate t y)) := rfl

@[simp] lemma HallGroup.coordReal_one : M.coordReal 1 = 0 := by
  have h1 : M.sys.evalProd.symm 1 = 0 := by
    apply M.sys.evalProd.injective
    rw [Equiv.apply_symm_apply, M.sys.evalProd_eq, evalOrdered_zero]
  funext l; simp [HallGroup.coordReal, h1]

lemma HallGroup.coordReal_mul (g h : G) :
    M.coordReal (g * h) = M.mulReal (M.coordReal g) (M.coordReal h) := by
  funext l
  have hq := M.polyMul_eval (M.sys.evalProd.symm g) (M.sys.evalProd.symm h) l
  simp only [Equiv.apply_symm_apply] at hq
  dsimp only [HallGroup.coordReal, HallGroup.mulReal]
  have hcast : ((M.sys.evalProd.symm (g * h) l : ℚ) : ℝ) =
      (M.sys.evalProd.symm (g * h) l : ℝ) := by norm_cast
  rw [← hcast, ← hq]
  have harg : Sum.elim (M.coordReal g) (M.coordReal h) =
      fun s ↦ ((Sum.elim (fun i ↦ (M.sys.evalProd.symm g i : ℚ))
        (fun j ↦ (M.sys.evalProd.symm h j : ℚ)) s : ℚ) : ℝ) := by
    funext s; cases s <;> simp [HallGroup.coordReal]
  rw [harg, aeval_ratCast_eq]

lemma HallGroup.coordReal_inv (g : G) :
    M.coordReal g⁻¹ = M.invReal (M.coordReal g) := by
  funext l
  have hq := M.polyInv_eval (M.sys.evalProd.symm g) l
  simp only [Equiv.apply_symm_apply] at hq
  dsimp only [HallGroup.coordReal, HallGroup.invReal]
  have hcast : ((M.sys.evalProd.symm g⁻¹ l : ℚ) : ℝ) =
      (M.sys.evalProd.symm g⁻¹ l : ℝ) := by norm_cast
  rw [← hcast, ← hq]
  have harg : M.coordReal g =
      fun i ↦ ((M.sys.evalProd.symm g i : ℚ) : ℝ) := by
    funext i; simp [HallGroup.coordReal]
  rw [harg, aeval_ratCast_eq]

/-- Polynomial associativity of `polyMul`, `carnotPoly`, and real laws. -/
lemma HallGroup.polyMul_assoc (l : Fin M.sys.dim) :
    MvPolynomial.aeval
      (Sum.elim (fun i ↦ MvPolynomial.rename (Sum.elim (fun a ↦ Sum.inl (Sum.inl a))
          (fun b ↦ Sum.inl (Sum.inr b))) (M.polyMul i))
        (fun j ↦ MvPolynomial.X (Sum.inr j))) (M.polyMul l) =
    MvPolynomial.aeval
      (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl (Sum.inl i)))
        (fun j ↦ MvPolynomial.rename (Sum.elim (fun b ↦ Sum.inl (Sum.inr b)) Sum.inr)
          (M.polyMul j))) (M.polyMul l) := by
  refine mvPoly_eq_of_nat_eval fun v ↦ ?_
  let x : Fin M.sys.dim → ℤ := fun i ↦ (v (Sum.inl (Sum.inl i)) : ℤ)
  let y : Fin M.sys.dim → ℤ := fun i ↦ (v (Sum.inl (Sum.inr i)) : ℤ)
  let z : Fin M.sys.dim → ℤ := fun i ↦ (v (Sum.inr i) : ℤ)
  rw [eval_aeval_eq, eval_aeval_eq]
  have hL : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.eval (fun u ↦ (v u : ℚ))
        (Sum.elim (fun i ↦ MvPolynomial.rename (Sum.elim (fun a ↦ Sum.inl (Sum.inl a))
            (fun b ↦ Sum.inl (Sum.inr b))) (M.polyMul i))
          (fun j ↦ MvPolynomial.X (Sum.inr j)) s)) =
      Sum.elim (fun i ↦ (M.sys.evalProd.symm (M.sys.evalProd x * M.sys.evalProd y) i : ℚ))
        (fun j ↦ (z j : ℚ)) := by
    funext s; cases s with
    | inl i =>
      simp only [Sum.elim_inl, MvPolynomial.eval_rename]
      have harg : (fun u ↦ (v u : ℚ)) ∘ Sum.elim (fun a ↦ Sum.inl (Sum.inl a))
          (fun b ↦ Sum.inl (Sum.inr b)) =
          Sum.elim (fun a ↦ (x a : ℚ)) (fun b ↦ (y b : ℚ)) := by
        funext u; cases u <;> simp [x, y]
      rw [harg, M.polyMul_eval]
    | inr j => simp [z]
  have hR : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.eval (fun u ↦ (v u : ℚ))
        (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl (Sum.inl i)))
          (fun j ↦ MvPolynomial.rename (Sum.elim (fun b ↦ Sum.inl (Sum.inr b)) Sum.inr)
            (M.polyMul j)) s)) =
      Sum.elim (fun i ↦ (x i : ℚ))
        (fun j ↦ (M.sys.evalProd.symm (M.sys.evalProd y * M.sys.evalProd z) j : ℚ)) := by
    funext s; cases s with
    | inl i => simp [x]
    | inr j =>
      simp only [Sum.elim_inr, MvPolynomial.eval_rename]
      have harg : (fun u ↦ (v u : ℚ)) ∘ Sum.elim (fun b ↦ Sum.inl (Sum.inr b)) Sum.inr =
          Sum.elim (fun b ↦ (y b : ℚ)) (fun c ↦ (z c : ℚ)) := by
        funext u; cases u <;> simp [y, z]
      rw [harg, M.polyMul_eval]
  rw [hL, hR, M.polyMul_eval, M.polyMul_eval]
  simp only [Equiv.apply_symm_apply, mul_assoc]

lemma HallGroup.mulReal_assoc (x y z : Fin M.sys.dim → ℝ) :
    M.mulReal (M.mulReal x y) z = M.mulReal x (M.mulReal y z) := by
  funext l
  have h := congrArg (MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)) (M.polyMul_assoc l)
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply] at h
  have hL : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)
        (Sum.elim (fun i ↦ MvPolynomial.rename (Sum.elim (fun a ↦ Sum.inl (Sum.inl a))
            (fun b ↦ Sum.inl (Sum.inr b))) (M.polyMul i))
          (fun j ↦ MvPolynomial.X (Sum.inr j)) s)) =
      Sum.elim (M.mulReal x y) z := by
    funext s; cases s with
    | inl i =>
      simp only [Sum.elim_inl, MvPolynomial.aeval_rename, HallGroup.mulReal]
      congr 2; funext u; cases u <;> rfl
    | inr j => simp
  have hR : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)
        (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl (Sum.inl i)))
          (fun j ↦ MvPolynomial.rename (Sum.elim (fun b ↦ Sum.inl (Sum.inr b)) Sum.inr)
            (M.polyMul j)) s)) =
      Sum.elim x (M.mulReal y z) := by
    funext s; cases s with
    | inl i => simp
    | inr j =>
      simp only [Sum.elim_inr, MvPolynomial.aeval_rename, HallGroup.mulReal]
      congr 2; funext u; cases u <;> rfl
  rw [hL, hR] at h
  exact h

/-- Helper: `topWeightedPart` commutes with weight-preserving `rename` when injective. -/
private lemma topWeightedPart_rename_of_injective {σ τ : Type*} {wt : σ → ℕ} {wt' : τ → ℕ}
    {D : ℕ} (f : σ → τ) (hf_inj : Function.Injective f) (hf_wt : ∀ i, wt' (f i) = wt i)
    (p : MvPolynomial σ ℚ) :
    topWeightedPart wt' D (MvPolynomial.rename f p) =
      MvPolynomial.rename f (topWeightedPart wt D p) := by
  classical
  rw [topWeightedPart_def, topWeightedPart_def]
  rw [map_sum]
  have hsupp : (MvPolynomial.rename f p).support =
      p.support.image (Finsupp.mapDomain f) := by
    ext m
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum] at hne
      obtain ⟨m', hm', hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial] at hterm
      split_ifs at hterm with heq
      · exact ⟨m', MvPolynomial.mem_support_iff.mp hm', heq.symm⟩
      · exact (hterm rfl).elim
    · rintro ⟨m', hm', rfl⟩
      rw [MvPolynomial.coeff_rename_mapDomain f hf_inj]
      exact hm'
  rw [hsupp, Finset.filter_image,
    Finset.sum_image (fun a _ b _ h ↦ Finsupp.mapDomain_injective hf_inj h)]
  refine Finset.sum_congr ?_ fun m _ ↦ ?_
  · ext m
    simp only [Finset.mem_filter]
    have hmw : monoWeight wt' (Finsupp.mapDomain f m) = monoWeight wt m := by
      simp only [monoWeight_def]
      rw [Finsupp.sum_mapDomain_index (by intro _; simp) (by intro _ _ _; ring)]
      rw [Finsupp.sum, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hf_wt]
    rw [hmw]
  · rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_rename_mapDomain f hf_inj]

lemma HallGroup.carnotMul_assoc (x y z : Fin M.sys.dim → ℝ) :
    M.carnotMul (M.carnotMul x y) z = M.carnotMul x (M.carnotMul y z) := by
  funext l
  let wt3 : (Fin M.sys.dim ⊕ Fin M.sys.dim) ⊕ Fin M.sys.dim → ℕ :=
    Sum.elim (Sum.elim M.sys.wt M.sys.wt) M.sys.wt
  let fL : Fin M.sys.dim ⊕ Fin M.sys.dim →
      MvPolynomial ((Fin M.sys.dim ⊕ Fin M.sys.dim) ⊕ Fin M.sys.dim) ℚ :=
    Sum.elim (fun i ↦ MvPolynomial.rename (Sum.elim (fun a ↦ Sum.inl (Sum.inl a))
        (fun b ↦ Sum.inl (Sum.inr b))) (M.polyMul i))
      (fun j ↦ MvPolynomial.X (Sum.inr j))
  let fR : Fin M.sys.dim ⊕ Fin M.sys.dim →
      MvPolynomial ((Fin M.sys.dim ⊕ Fin M.sys.dim) ⊕ Fin M.sys.dim) ℚ :=
    Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl (Sum.inl i)))
      (fun j ↦ MvPolynomial.rename (Sum.elim (fun b ↦ Sum.inl (Sum.inr b)) Sum.inr)
        (M.polyMul j))
  have hfL_deg : ∀ s, HasWeightedDeg wt3 (Sum.elim M.sys.wt M.sys.wt s) (fL s) := fun s ↦ by
    cases s with
    | inl i =>
      exact hasWeightedDeg_rename _ (fun u ↦ by cases u <;> exact le_rfl) (M.polyMul_wdeg i)
    | inr j => exact hasWeightedDeg_X wt3 (Sum.inr j)
  have hfR_deg : ∀ s, HasWeightedDeg wt3 (Sum.elim M.sys.wt M.sys.wt s) (fR s) := fun s ↦ by
    cases s with
    | inl i => exact hasWeightedDeg_X wt3 (Sum.inl (Sum.inl i))
    | inr j =>
      exact hasWeightedDeg_rename _ (fun u ↦ by cases u <;> exact le_rfl) (M.polyMul_wdeg j)
  have htop := congrArg (topWeightedPart wt3 (M.sys.wt l)) (M.polyMul_assoc l)
  rw [topWeightedPart_bind₁ hfL_deg (M.polyMul_wdeg l),
    topWeightedPart_bind₁ hfR_deg (M.polyMul_wdeg l)] at htop
  have hval := congrArg (MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)) htop
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply] at hval
  have hL : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)
        (topWeightedPart wt3 (Sum.elim M.sys.wt M.sys.wt s) (fL s))) =
      Sum.elim (M.carnotMul x y) z := by
    funext s; cases s with
    | inl i =>
      simp only [Sum.elim_inl, fL]
      rw [topWeightedPart_rename_of_injective (wt := Sum.elim M.sys.wt M.sys.wt) (wt' := wt3) _
        (fun a b h ↦ by cases a <;> cases b <;> simp_all) (fun u ↦ by cases u <;> rfl)]
      rw [MvPolynomial.aeval_rename]
      change MvPolynomial.aeval _ (M.carnotPoly i) = M.carnotMul x y i
      dsimp only [HallGroup.carnotMul]; congr 2; funext u; cases u <;> rfl
    | inr j =>
      simp only [Sum.elim_inr, fL]
      change MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)
        (topWeightedPart wt3 (wt3 (Sum.inr j)) (MvPolynomial.X (Sum.inr j))) = z j
      rw [topWeightedPart_X wt3 (Sum.inr j), MvPolynomial.aeval_X, Sum.elim_inr]
  have hR : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)
        (topWeightedPart wt3 (Sum.elim M.sys.wt M.sys.wt s) (fR s))) =
      Sum.elim x (M.carnotMul y z) := by
    funext s; cases s with
    | inl i =>
      simp only [Sum.elim_inl, fR]
      change MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)
        (topWeightedPart wt3 (wt3 (Sum.inl (Sum.inl i)))
          (MvPolynomial.X (Sum.inl (Sum.inl i)))) = x i
      rw [topWeightedPart_X wt3 (Sum.inl (Sum.inl i)), MvPolynomial.aeval_X, Sum.elim_inl,
        Sum.elim_inl]
    | inr j =>
      simp only [Sum.elim_inr, fR]
      rw [topWeightedPart_rename_of_injective (wt := Sum.elim M.sys.wt M.sys.wt) (wt' := wt3) _
        (fun a b h ↦ by cases a <;> cases b <;> simp_all) (fun u ↦ by cases u <;> rfl)]
      rw [MvPolynomial.aeval_rename]
      change MvPolynomial.aeval _ (M.carnotPoly j) = M.carnotMul y z j
      dsimp only [HallGroup.carnotMul]; congr 2; funext u; cases u <;> rfl
  rw [hL, hR] at hval
  exact hval

lemma HallGroup.carnotPoly_lower_tri (l : Fin M.sys.dim) :
    ∀ mon ∈ (M.carnotPoly l - MvPolynomial.X (Sum.inl l) -
      MvPolynomial.X (Sum.inr l)).support,
      (∀ i : Fin M.sys.dim, 0 < mon (Sum.inl i) → i < l) ∧
      (∀ j : Fin M.sys.dim, 0 < mon (Sum.inr j) → j < l) ∧
      (∃ i : Fin M.sys.dim, 0 < mon (Sum.inl i)) ∧
      (∃ j : Fin M.sys.dim, 0 < mon (Sum.inr j)) := by
  intro mon hmon
  have htop : M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l) =
      topWeightedPart (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)
        (M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by
    have hX1 : topWeightedPart (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)
        (MvPolynomial.X (Sum.inl l)) = MvPolynomial.X (Sum.inl l) :=
      topWeightedPart_X (Sum.elim M.sys.wt M.sys.wt) (Sum.inl l)
    have hX2 : topWeightedPart (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)
        (MvPolynomial.X (Sum.inr l)) = MvPolynomial.X (Sum.inr l) :=
      topWeightedPart_X (Sum.elim M.sys.wt M.sys.wt) (Sum.inr l)
    have hsp : M.polyMul l = (M.polyMul l - MvPolynomial.X (Sum.inl l) -
        MvPolynomial.X (Sum.inr l)) + MvPolynomial.X (Sum.inl l) +
        MvPolynomial.X (Sum.inr l) := by ring
    have hadd := congrArg (topWeightedPart (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)) hsp
    rw [topWeightedPart_add, topWeightedPart_add, hX1, hX2] at hadd
    dsimp only [HallGroup.carnotPoly_def]
    rw [hadd]; ring
  rw [htop] at hmon
  exact M.polyMul_lower_tri l mon (support_topWeightedPart_subset _ _ _ mon hmon).1

lemma HallGroup.mulReal_zero (x : Fin M.sys.dim → ℝ) : M.mulReal x 0 = x := by
  funext l
  dsimp only [HallGroup.mulReal]
  have hsp : M.polyMul l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
      (M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by ring
  rw [hsp, map_add, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, add_zero]
  set Q := M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
  have hQ0 : MvPolynomial.aeval (Sum.elim x (0 : Fin M.sys.dim → ℝ)) Q = 0 := by
    rw [MvPolynomial.as_sum Q, map_sum]
    refine Finset.sum_eq_zero fun mon hmon ↦ ?_
    obtain ⟨_, _, _, ⟨j, hj⟩⟩ := M.polyMul_lower_tri l mon hmon
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have h0 : ∏ s ∈ mon.support, Sum.elim x (0 : Fin M.sys.dim → ℝ) s ^ mon s = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj))
        (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hj)])
    rw [h0, mul_zero]
  rw [hQ0, add_zero]

lemma HallGroup.zero_mulReal (y : Fin M.sys.dim → ℝ) : M.mulReal 0 y = y := by
  funext l
  dsimp only [HallGroup.mulReal]
  have hsp : M.polyMul l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
      (M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by ring
  rw [hsp, map_add, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, zero_add]
  set Q := M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
  have hQ0 : MvPolynomial.aeval (Sum.elim (0 : Fin M.sys.dim → ℝ) y) Q = 0 := by
    rw [MvPolynomial.as_sum Q, map_sum]
    refine Finset.sum_eq_zero fun mon hmon ↦ ?_
    obtain ⟨_, _, ⟨i, hi⟩, _⟩ := M.polyMul_lower_tri l mon hmon
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have h0 : ∏ s ∈ mon.support, Sum.elim (0 : Fin M.sys.dim → ℝ) y s ^ mon s = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi))
        (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hi)])
    rw [h0, mul_zero]
  rw [hQ0, add_zero]

lemma HallGroup.carnotMul_zero (x : Fin M.sys.dim → ℝ) : M.carnotMul x 0 = x := by
  funext l
  dsimp only [HallGroup.carnotMul]
  have hsp : M.carnotPoly l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
      (M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by ring
  rw [hsp, map_add, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, add_zero]
  set Q := M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
  have hQ0 : MvPolynomial.aeval (Sum.elim x (0 : Fin M.sys.dim → ℝ)) Q = 0 := by
    rw [MvPolynomial.as_sum Q, map_sum]
    refine Finset.sum_eq_zero fun mon hmon ↦ ?_
    obtain ⟨_, _, _, ⟨j, hj⟩⟩ := M.carnotPoly_lower_tri l mon hmon
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have h0 : ∏ s ∈ mon.support, Sum.elim x (0 : Fin M.sys.dim → ℝ) s ^ mon s = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj))
        (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hj)])
    rw [h0, mul_zero]
  rw [hQ0, add_zero]

lemma HallGroup.zero_carnotMul (y : Fin M.sys.dim → ℝ) : M.carnotMul 0 y = y := by
  funext l
  dsimp only [HallGroup.carnotMul]
  have hsp : M.carnotPoly l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
      (M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by ring
  rw [hsp, map_add, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, zero_add]
  set Q := M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
  have hQ0 : MvPolynomial.aeval (Sum.elim (0 : Fin M.sys.dim → ℝ) y) Q = 0 := by
    rw [MvPolynomial.as_sum Q, map_sum]
    refine Finset.sum_eq_zero fun mon hmon ↦ ?_
    obtain ⟨_, _, ⟨i, hi⟩, _⟩ := M.carnotPoly_lower_tri l mon hmon
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have h0 : ∏ s ∈ mon.support, Sum.elim (0 : Fin M.sys.dim → ℝ) y s ^ mon s = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi))
        (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hi)])
    rw [h0, mul_zero]
  rw [hQ0, add_zero]

private lemma HallGroup.aeval_polyMul_inv_right (l : Fin M.sys.dim) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X M.polyInv) (M.polyMul l) = 0 := by
  refine mvPoly_eq_of_nat_eval fun v ↦ ?_
  rw [eval_aeval_eq, map_zero]
  let z : Fin M.sys.dim → ℤ := fun i ↦ (v i : ℤ)
  have harg : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.eval (fun i ↦ (v i : ℚ)) (Sum.elim MvPolynomial.X M.polyInv s)) =
      Sum.elim (fun i ↦ (z i : ℚ))
        (fun j ↦ (M.sys.evalProd.symm (M.sys.evalProd z)⁻¹ j : ℚ)) := by
    funext s; cases s with
    | inl i => simp [z]
    | inr j => simp only [Sum.elim_inr]; exact M.polyInv_eval z j
  rw [harg, M.polyMul_eval]
  have h1 : M.sys.evalProd.symm 1 = 0 := by
    apply M.sys.evalProd.injective
    rw [Equiv.apply_symm_apply, M.sys.evalProd_eq, evalOrdered_zero]
  simp [h1]

private lemma HallGroup.aeval_polyMul_inv_left (l : Fin M.sys.dim) :
    MvPolynomial.aeval (Sum.elim M.polyInv MvPolynomial.X) (M.polyMul l) = 0 := by
  refine mvPoly_eq_of_nat_eval fun v ↦ ?_
  rw [eval_aeval_eq, map_zero]
  let z : Fin M.sys.dim → ℤ := fun i ↦ (v i : ℤ)
  have harg : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.eval (fun i ↦ (v i : ℚ)) (Sum.elim M.polyInv MvPolynomial.X s)) =
      Sum.elim (fun i ↦ (M.sys.evalProd.symm (M.sys.evalProd z)⁻¹ i : ℚ))
        (fun j ↦ (z j : ℚ)) := by
    funext s; cases s with
    | inl i => simp only [Sum.elim_inl]; exact M.polyInv_eval z i
    | inr j => simp [z]
  rw [harg, M.polyMul_eval]
  have h1 : M.sys.evalProd.symm 1 = 0 := by
    apply M.sys.evalProd.injective
    rw [Equiv.apply_symm_apply, M.sys.evalProd_eq, evalOrdered_zero]
  simp [h1]

lemma HallGroup.mulReal_inv (x : Fin M.sys.dim → ℝ) : M.mulReal x (M.invReal x) = 0 := by
  funext l
  have hval := congrArg (MvPolynomial.aeval x) (M.aeval_polyMul_inv_right l)
  rw [MvPolynomial.comp_aeval_apply, map_zero] at hval
  have harg : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval x (Sum.elim MvPolynomial.X M.polyInv s)) =
      Sum.elim x (M.invReal x) := by
    funext s; cases s <;> simp [HallGroup.invReal]
  rw [harg] at hval
  exact hval

lemma HallGroup.inv_mulReal (x : Fin M.sys.dim → ℝ) : M.mulReal (M.invReal x) x = 0 := by
  funext l
  have hval := congrArg (MvPolynomial.aeval x) (M.aeval_polyMul_inv_left l)
  rw [MvPolynomial.comp_aeval_apply, map_zero] at hval
  have harg : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval x (Sum.elim M.polyInv MvPolynomial.X s)) =
      Sum.elim (M.invReal x) x := by
    funext s; cases s <;> simp [HallGroup.invReal]
  rw [harg] at hval
  exact hval

lemma HallGroup.carnotMul_inv (x : Fin M.sys.dim → ℝ) : M.carnotMul x (M.carnotInv x) = 0 := by
  funext l
  have htop := congrArg (topWeightedPart M.sys.wt (M.sys.wt l)) (M.aeval_polyMul_inv_right l)
  rw [topWeightedPart_zero, topWeightedPart_bind₁ (fun s ↦ by
    cases s with
    | inl i => exact hasWeightedDeg_X M.sys.wt i
    | inr j => exact M.polyInv_wdeg j) (M.polyMul_wdeg l)] at htop
  have hval := congrArg (MvPolynomial.aeval x) htop
  rw [MvPolynomial.comp_aeval_apply, map_zero] at hval
  have harg : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval x
        (topWeightedPart M.sys.wt (Sum.elim M.sys.wt M.sys.wt s)
          (Sum.elim MvPolynomial.X M.polyInv s))) =
      Sum.elim x (M.carnotInv x) := by
    funext s; cases s with
    | inl i => simp [topWeightedPart_X]
    | inr j => rfl
  rw [harg] at hval
  exact hval

lemma HallGroup.inv_carnotMul (x : Fin M.sys.dim → ℝ) : M.carnotMul (M.carnotInv x) x = 0 := by
  funext l
  have htop := congrArg (topWeightedPart M.sys.wt (M.sys.wt l)) (M.aeval_polyMul_inv_left l)
  rw [topWeightedPart_zero, topWeightedPart_bind₁ (fun s ↦ by
    cases s with
    | inl i => exact M.polyInv_wdeg i
    | inr j => exact hasWeightedDeg_X M.sys.wt j) (M.polyMul_wdeg l)] at htop
  have hval := congrArg (MvPolynomial.aeval x) htop
  rw [MvPolynomial.comp_aeval_apply, map_zero] at hval
  have harg : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval x
        (topWeightedPart M.sys.wt (Sum.elim M.sys.wt M.sys.wt s)
          (Sum.elim M.polyInv MvPolynomial.X s))) =
      Sum.elim (M.carnotInv x) x := by
    funext s; cases s with
    | inl i => rfl
    | inr j => simp [topWeightedPart_X]
  rw [harg] at hval
  exact hval

lemma HallGroup.carnotInv_zero : M.carnotInv 0 = 0 := by
  have h := M.carnotMul_inv 0
  rwa [M.zero_carnotMul] at h

lemma HallGroup.carnotInv_inv (x : Fin M.sys.dim → ℝ) : M.carnotInv (M.carnotInv x) = x := by
  calc M.carnotInv (M.carnotInv x)
      = M.carnotMul (M.carnotInv (M.carnotInv x)) 0 := (M.carnotMul_zero _).symm
    _ = M.carnotMul (M.carnotInv (M.carnotInv x)) (M.carnotMul (M.carnotInv x) x) := by
        rw [M.inv_carnotMul]
    _ = M.carnotMul (M.carnotMul (M.carnotInv (M.carnotInv x)) (M.carnotInv x)) x := by
        rw [M.carnotMul_assoc]
    _ = M.carnotMul 0 x := by rw [M.inv_carnotMul]
    _ = x := M.zero_carnotMul x

lemma HallGroup.carnotInv_mul (x y : Fin M.sys.dim → ℝ) :
    M.carnotInv (M.carnotMul x y) = M.carnotMul (M.carnotInv y) (M.carnotInv x) := by
  have hmul : M.carnotMul (M.carnotMul x y) (M.carnotMul (M.carnotInv y) (M.carnotInv x)) = 0 := by
    rw [M.carnotMul_assoc, ← M.carnotMul_assoc y, M.carnotMul_inv, M.zero_carnotMul,
      M.carnotMul_inv]
  calc M.carnotInv (M.carnotMul x y)
      = M.carnotMul (M.carnotInv (M.carnotMul x y)) 0 := (M.carnotMul_zero _).symm
    _ = M.carnotMul (M.carnotInv (M.carnotMul x y))
          (M.carnotMul (M.carnotMul x y) (M.carnotMul (M.carnotInv y) (M.carnotInv x))) := by
        rw [hmul]
    _ = M.carnotMul (M.carnotMul (M.carnotInv (M.carnotMul x y)) (M.carnotMul x y))
          (M.carnotMul (M.carnotInv y) (M.carnotInv x)) := by rw [← M.carnotMul_assoc]
    _ = M.carnotMul (M.carnotInv y) (M.carnotInv x) := by
        rw [M.inv_carnotMul, M.zero_carnotMul]

/-! ### Dilation and One-Parameter Carnot Rays -/

lemma HallGroup.dilate_carnotMul (t : ℝ) (x y : Fin M.sys.dim → ℝ) :
    M.dilate t (M.carnotMul x y) = M.carnotMul (M.dilate t x) (M.dilate t y) := by
  funext l
  dsimp only [HallGroup.dilate, HallGroup.carnotMul, HallGroup.carnotPoly_def]
  rw [← aeval_dilate_topWeightedPart (M.polyMul l) t (Sum.elim x y)]
  congr 2; funext s; cases s <;> rfl

lemma HallGroup.dilate_carnotInv (t : ℝ) (x : Fin M.sys.dim → ℝ) :
    M.dilate t (M.carnotInv x) = M.carnotInv (M.dilate t x) := by
  funext l
  dsimp only [HallGroup.dilate, HallGroup.carnotInv, HallGroup.carnotInvPoly_def]
  rw [← aeval_dilate_topWeightedPart (M.polyInv l) t x]
  rfl

lemma HallGroup.dilate_dilate (t₁ t₂ : ℝ) (x : Fin M.sys.dim → ℝ) :
    M.dilate t₁ (M.dilate t₂ x) = M.dilate (t₁ * t₂) x := by
  funext l; dsimp only [HallGroup.dilate]; rw [mul_pow]; ring

lemma HallGroup.dilate_one (x : Fin M.sys.dim → ℝ) : M.dilate 1 x = x := by
  funext l; simp [HallGroup.dilate]

lemma HallGroup.dilate_zero (x : Fin M.sys.dim → ℝ) : M.dilate 0 x = 0 := by
  funext l
  dsimp only [HallGroup.dilate]
  rw [zero_pow (Nat.pos_iff_ne_zero.mp (M.sys.wt_pos l)), zero_mul]
  rfl

lemma HallGroup.dilate_carnotRay (g : G) (s t : ℝ) :
    M.dilate s (M.carnotRay g t) = M.carnotRay g (s * t) := by
  funext l; dsimp only [HallGroup.dilate, HallGroup.carnotRay]; rw [mul_pow]; ring

lemma HallGroup.carnotRay_zero (g : G) : M.carnotRay g 0 = 0 := by
  funext l
  dsimp only [HallGroup.carnotRay]
  rw [zero_pow (Nat.pos_iff_ne_zero.mp (M.sys.wt_pos l)), mul_zero]
  rfl

/-- Exact 1-parameter subgroup law for `carnotRay g`. -/
lemma HallGroup.carnotRay_add (g : G) (t₁ t₂ : ℝ) :
    M.carnotMul (M.carnotRay g t₁) (M.carnotRay g t₂) = M.carnotRay g (t₁ + t₂) := by
  funext l
  let wt2 : Fin 2 → ℕ := fun _ ↦ 1
  let pL : MvPolynomial (Fin 2) ℚ :=
    (M.powPoly g l).eval₂ MvPolynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1)
  let f : Fin M.sys.dim ⊕ Fin M.sys.dim → MvPolynomial (Fin 2) ℚ :=
    Sum.elim (fun i ↦ (M.powPoly g i).eval₂ MvPolynomial.C (MvPolynomial.X 0))
      (fun j ↦ (M.powPoly g j).eval₂ MvPolynomial.C (MvPolynomial.X 1))
  let pR : MvPolynomial (Fin 2) ℚ := MvPolynomial.aeval f (M.polyMul l)
  have hp_eq : pL = pR := by
    refine mvPoly_eq_of_nat_eval fun ab ↦ ?_
    have hevL : MvPolynomial.eval (fun i : Fin 2 ↦ (ab i : ℚ)) pL =
        (M.powPoly g l).eval ((ab 0 + ab 1 : ℕ) : ℚ) := by
      dsimp only [pL]
      rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
      exact Finset.sum_congr rfl fun d _ ↦ by simp
    have hevR : MvPolynomial.eval (fun i : Fin 2 ↦ (ab i : ℚ)) pR =
        MvPolynomial.eval (Sum.elim (fun i ↦ (M.powPoly g i).eval (ab 0 : ℚ))
          (fun j ↦ (M.powPoly g j).eval (ab 1 : ℚ))) (M.polyMul l) := by
      dsimp only [pR]
      rw [eval_aeval_eq]
      congr 2; funext s; cases s with
      | inl i =>
        simp only [f, Sum.elim_inl]
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        exact Finset.sum_congr rfl fun d _ ↦ by simp
      | inr j =>
        simp only [f, Sum.elim_inr]
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        exact Finset.sum_congr rfl fun d _ ↦ by simp
    rw [hevL, hevR]
    have h1 := M.powPoly_eval g ((ab 0 + ab 1 : ℕ) : ℤ) l
    have h2 (i : Fin M.sys.dim) := M.powPoly_eval g (ab 0 : ℤ) i
    have h3 (j : Fin M.sys.dim) := M.powPoly_eval g (ab 1 : ℤ) j
    push_cast at h1 h2 h3 ⊢
    rw [h1]
    have harg : Sum.elim (fun i ↦ (M.powPoly g i).eval (ab 0 : ℚ))
        (fun j ↦ (M.powPoly g j).eval (ab 1 : ℚ)) =
        Sum.elim (fun i ↦ (M.sys.evalProd.symm (g ^ (ab 0 : ℤ)) i : ℚ))
          (fun j ↦ (M.sys.evalProd.symm (g ^ (ab 1 : ℤ)) j : ℚ)) := by
      funext s; cases s with
      | inl i => exact h2 i
      | inr j => exact h3 j
    rw [harg, M.polyMul_eval]
    simp only [Equiv.apply_symm_apply, ← zpow_add]
  have hpoly_deg (q : Polynomial ℚ) (D : ℕ) (hq : q.natDegree ≤ D) (x : MvPolynomial (Fin 2) ℚ)
      (hx : HasWeightedDeg wt2 1 x) : HasWeightedDeg wt2 D (q.eval₂ MvPolynomial.C x) := by
    rw [Polynomial.eval₂_eq_sum_range]
    refine hasWeightedDeg_sum _ _ fun d hd ↦ ?_
    have hd_le : d ≤ D := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans hq
    have h1 := hasWeightedDeg_mul (hasWeightedDeg_C wt2 0 (q.coeff d)) (hasWeightedDeg_pow hx d)
    rw [zero_add, mul_one] at h1
    exact h1.mono hd_le
  have htop_eval₂ (q : Polynomial ℚ) (D : ℕ) (hq : q.natDegree ≤ D) (x : MvPolynomial (Fin 2) ℚ)
      (hx : ∀ m ∈ x.support, monoWeight wt2 m = 1) :
      topWeightedPart wt2 D (q.eval₂ MvPolynomial.C x) = MvPolynomial.C (q.coeff D) * x ^ D := by
    have hsum : q.eval₂ MvPolynomial.C x =
        ∑ d ∈ Finset.range (D + 1), MvPolynomial.C (q.coeff d) * x ^ d := by
      rw [Polynomial.eval₂_eq_sum_range' (f := MvPolynomial.C) (x := x) (Nat.lt_succ_of_le hq)]
    rw [hsum]
    have htop_sum : ∀ s : Finset ℕ,
        topWeightedPart wt2 D (∑ d ∈ s, MvPolynomial.C (q.coeff d) * x ^ d) =
        ∑ d ∈ s, topWeightedPart wt2 D (MvPolynomial.C (q.coeff d) * x ^ d) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [topWeightedPart_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, topWeightedPart_add, ih]
    rw [htop_sum, Finset.sum_eq_single D]
    · have hhom : ∀ m ∈ (MvPolynomial.C (q.coeff D) * x ^ D).support, monoWeight wt2 m = D := by
        have hpow_hom : ∀ k : ℕ, ∀ m ∈ (x ^ k).support, monoWeight wt2 m = k := by
          intro k; induction k with
          | zero => intro m hm; simp only [pow_zero, MvPolynomial.support_one,
              Finset.mem_singleton] at hm; subst hm; exact monoWeight_zero _
          | succ k ihk =>
            intro m hm
            rw [pow_succ] at hm
            obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            rw [monoWeight_add, ihk m₁ hm₁, hx m₂ hm₂]
        intro m hm
        obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
        have hm₁0 : m₁ = 0 := by
          rw [MvPolynomial.C_apply] at hm₁
          exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
        subst hm₁0
        rw [zero_add]; exact hpow_hom D m₂ hm₂
      ext m; rw [coeff_topWeightedPart]
      by_cases hm : m ∈ (MvPolynomial.C (q.coeff D) * x ^ D).support
      · simp [hhom m hm]
      · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    · intro d hd hne
      have hd_lt : d < D := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) hne
      have hdeg : HasWeightedDeg wt2 d (MvPolynomial.C (q.coeff d) * x ^ d) := by
        have h1 := hasWeightedDeg_mul (hasWeightedDeg_C wt2 0 (q.coeff d))
          (hasWeightedDeg_pow (fun m hm ↦ (hx m hm).le) d)
        simpa using h1
      ext m; rw [coeff_topWeightedPart, AddMonoidAlgebra.coeff_zero]
      by_cases hm : m ∈ (MvPolynomial.C (q.coeff d) * x ^ d).support
      · have hlt := (hdeg m hm).trans_lt hd_lt
        simp [hlt.ne]
      · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    · intro hD; exact (hD (Finset.mem_range.mpr (Nat.lt_succ_self D))).elim
  have hf_deg : ∀ s, HasWeightedDeg wt2 (Sum.elim M.sys.wt M.sys.wt s) (f s) := by
    intro s
    cases s with
    | inl i =>
      exact hpoly_deg (M.powPoly g i) (M.sys.wt i) (M.powPoly_deg g i) _ (hasWeightedDeg_X wt2 0)
    | inr j =>
      exact hpoly_deg (M.powPoly g j) (M.sys.wt j) (M.powPoly_deg g j) _ (hasWeightedDeg_X wt2 1)
  have htop := congrArg (topWeightedPart wt2 (M.sys.wt l)) hp_eq
  rw [topWeightedPart_bind₁ hf_deg (M.polyMul_wdeg l)] at htop
  have hX01_hom : ∀ m ∈
      ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).support,
      monoWeight wt2 m = 1 := fun m hm ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h0 | h1
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at h0
      subst h0; simp [monoWeight_single, wt2]
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1
      subst h1; simp [monoWeight_single, wt2]
  have hX_hom (idx : Fin 2) : ∀ m ∈ (MvPolynomial.X idx : MvPolynomial (Fin 2) ℚ).support,
      monoWeight wt2 m = 1 := fun m hm ↦ by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp [monoWeight_single, wt2]
  have hL_top : topWeightedPart wt2 (M.sys.wt l) pL =
      MvPolynomial.C ((M.powPoly g l).coeff (M.sys.wt l)) *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ M.sys.wt l :=
    htop_eval₂ (M.powPoly g l) (M.sys.wt l) (M.powPoly_deg g l) _ hX01_hom
  rw [hL_top] at htop
  have hval := congrArg (MvPolynomial.aeval ![t₁, t₂]) htop
  rw [MvPolynomial.comp_aeval_apply] at hval
  have harg : (fun s : Fin M.sys.dim ⊕ Fin M.sys.dim ↦
      MvPolynomial.aeval ![t₁, t₂] (topWeightedPart wt2 (Sum.elim M.sys.wt M.sys.wt s) (f s))) =
      Sum.elim (M.carnotRay g t₁) (M.carnotRay g t₂) := by
    funext s; cases s with
    | inl i =>
      simp only [Sum.elim_inl, f]
      rw [htop_eval₂ (M.powPoly g i) (M.sys.wt i) (M.powPoly_deg g i) _ (hX_hom 0)]
      simp [HallGroup.carnotRay]
    | inr j =>
      simp only [Sum.elim_inr, f]
      rw [htop_eval₂ (M.powPoly g j) (M.sys.wt j) (M.powPoly_deg g j) _ (hX_hom 1)]
      simp [HallGroup.carnotRay]
  rw [harg] at hval
  simpa [HallGroup.carnotRay, HallGroup.carnotMul, HallGroup.carnotPoly_def] using hval.symm

lemma HallGroup.carnotRay_neg (g : G) (t : ℝ) :
    M.carnotRay g (-t) = M.carnotInv (M.carnotRay g t) := by
  have h := M.carnotRay_add g t (-t)
  rw [add_neg_cancel, M.carnotRay_zero] at h
  calc M.carnotRay g (-t)
      = M.carnotMul 0 (M.carnotRay g (-t)) := (M.zero_carnotMul _).symm
    _ = M.carnotMul (M.carnotMul (M.carnotInv (M.carnotRay g t)) (M.carnotRay g t))
          (M.carnotRay g (-t)) := by rw [M.inv_carnotMul]
    _ = M.carnotMul (M.carnotInv (M.carnotRay g t)) 0 := by rw [M.carnotMul_assoc, h]
    _ = M.carnotInv (M.carnotRay g t) := M.carnotMul_zero _

lemma HallGroup.carnotRay_inv (g : G) (t : ℝ) :
    M.carnotRay g⁻¹ t = M.carnotRay g (-t) := by
  have hq (l : Fin M.sys.dim) :
      M.powPoly g⁻¹ l = (M.powPoly g l).comp (-Polynomial.X) := by
    refine sub_eq_zero.mp (poly_eq_zero_of_nat_eval _ fun n ↦ ?_)
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    have h1 := M.powPoly_eval g⁻¹ (n : ℤ) l
    have h2 := M.powPoly_eval g (-(n : ℤ)) l
    push_cast at h1 h2 ⊢
    rw [h1, h2, inv_zpow, zpow_neg, sub_self]
  funext l
  dsimp only [HallGroup.carnotRay]
  rw [hq l]
  have hcoeff : ((M.powPoly g l).comp (-Polynomial.X)).coeff (M.sys.wt l) =
      (-1 : ℚ) ^ M.sys.wt l * (M.powPoly g l).coeff (M.sys.wt l) := by
    have hcomp : (M.powPoly g l).comp (-Polynomial.X) =
        ∑ d ∈ Finset.range (M.sys.wt l + 1),
          Polynomial.C ((M.powPoly g l).coeff d * (-1 : ℚ) ^ d) * Polynomial.X ^ d := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
      rw [Finset.sum_subset (fun d hd ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le
            ((Polynomial.le_natDegree_of_mem_supp d hd).trans (M.powPoly_deg g l))))
        (fun d _ hd ↦ by simp [Polynomial.notMem_support_iff.mp hd])]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X by simp,
        mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    rw [hcomp, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (M.sys.wt l)]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_comm]
    · intro d _ hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  rw [hcoeff]
  push_cast
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

/-! ### Weight-1 and Weight-2 Exact Structure -/

/-- For every coordinate of weight at most `2`, `carnotPoly l = polyMul l` identically! -/
lemma HallGroup.carnotPoly_eq_polyMul_of_wt_le_two (l : Fin M.sys.dim) (hl : M.sys.wt l ≤ 2) :
    M.carnotPoly l = M.polyMul l := by
  have hQ_hom : ∀ mon ∈ (M.polyMul l - MvPolynomial.X (Sum.inl l) -
      MvPolynomial.X (Sum.inr l)).support,
      monoWeight (Sum.elim M.sys.wt M.sys.wt) mon = M.sys.wt l := by
    intro mon hmon
    obtain ⟨_, _, ⟨i, hi⟩, ⟨j, hj⟩⟩ := M.polyMul_lower_tri l mon hmon
    have hle : monoWeight (Sum.elim M.sys.wt M.sys.wt) mon ≤ M.sys.wt l := by
      have hQdeg : HasWeightedDeg (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)
          (M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) :=
        hasWeightedDeg_sub (hasWeightedDeg_sub (M.polyMul_wdeg l) (hasWeightedDeg_X _ _))
          (hasWeightedDeg_X _ _)
      exact hQdeg mon hmon
    have hge2 : 2 ≤ monoWeight (Sum.elim M.sys.wt M.sys.wt) mon := by
      have hi_mem : Sum.inl i ∈ mon.support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi)
      have hj_mem : Sum.inr j ∈ mon.support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj)
      have hne : Sum.inl i ≠ Sum.inr j := Sum.inl_ne_inr
      simp only [monoWeight_def, Finsupp.sum]
      rw [← Finset.add_sum_erase _ _ hi_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hj_mem⟩)]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have h1 : 1 ≤ mon (Sum.inl i) * M.sys.wt i := Nat.mul_pos hi (M.sys.wt_pos i)
      have h2 : 1 ≤ mon (Sum.inr j) * M.sys.wt j := Nat.mul_pos hj (M.sys.wt_pos j)
      omega
    omega
  ext mon
  rw [HallGroup.carnotPoly_def, coeff_topWeightedPart]
  by_cases hmon : mon ∈ (M.polyMul l).support
  · by_cases h1 : mon = Finsupp.single (Sum.inl l) 1
    · subst h1; simp [monoWeight_single]
    · by_cases h2 : mon = Finsupp.single (Sum.inr l) 1
      · subst h2; simp [monoWeight_single]
      · have hQmem : mon ∈ (M.polyMul l - MvPolynomial.X (Sum.inl l) -
            MvPolynomial.X (Sum.inr l)).support := by
          rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, sub_apply,
            AddMonoidAlgebra.coeff_sub, sub_apply,
            MvPolynomial.coeff_X, MvPolynomial.coeff_X,
            ite_eq_right h1, ite_eq_right h2, sub_zero, sub_zero]
          exact MvPolynomial.mem_support_iff.mp hmon
        simp [hQ_hom mon hQmem]
  · rw [MvPolynomial.notMem_support_iff.mp hmon]; simp

lemma HallGroup.polyMul_wt_one (l : Fin M.sys.dim) (hl : M.sys.wt l = 1) :
    M.polyMul l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) := by
  have hQ0 : M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l) = 0 := by
    ext mon
    rw [AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have hmon := MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨_, _, ⟨i, hi⟩, ⟨j, hj⟩⟩ := M.polyMul_lower_tri l mon hmon
    have hQdeg : HasWeightedDeg (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)
        (M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) :=
      hasWeightedDeg_sub (hasWeightedDeg_sub (M.polyMul_wdeg l) (hasWeightedDeg_X _ _))
        (hasWeightedDeg_X _ _)
    have hle := hQdeg mon hmon
    have hi_mem : Sum.inl i ∈ mon.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi)
    have hj_mem : Sum.inr j ∈ mon.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj)
    have hge2 : 2 ≤ monoWeight (Sum.elim M.sys.wt M.sys.wt) mon := by
      simp only [monoWeight_def, Finsupp.sum]
      rw [← Finset.add_sum_erase _ _ hi_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, hj_mem⟩)]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have h1 : 1 ≤ mon (Sum.inl i) * M.sys.wt i := Nat.mul_pos hi (M.sys.wt_pos i)
      have h2 : 1 ≤ mon (Sum.inr j) * M.sys.wt j := Nat.mul_pos hj (M.sys.wt_pos j)
      omega
    omega
  exact sub_eq_zero.mp (by rw [sub_sub] at hQ0; exact hQ0)

lemma HallGroup.carnotMul_wt_one (l : Fin M.sys.dim) (hl : M.sys.wt l = 1)
    (x y : Fin M.sys.dim → ℝ) :
    M.carnotMul x y l = x l + y l := by
  dsimp only [HallGroup.carnotMul]
  rw [M.carnotPoly_eq_polyMul_of_wt_le_two l (by omega), M.polyMul_wt_one l hl]
  simp

lemma HallGroup.carnotRay_wt_one (g : G) (t : ℝ) (l : Fin M.sys.dim) (hl : M.sys.wt l = 1) :
    M.carnotRay g t l = (M.sys.evalProd.symm g l : ℝ) * t := by
  have hnat : ∀ n : ℕ, (M.sys.evalProd.symm (g ^ n) l : ℚ) =
      (M.sys.evalProd.symm g l : ℚ) * (n : ℚ) := by
    intro n
    induction n with
    | zero =>
      have hsymm1 : M.sys.evalProd.symm 1 = 0 := by
        apply M.sys.evalProd.injective
        rw [Equiv.apply_symm_apply, M.sys.evalProd_eq, evalOrdered_zero]
      simp [hsymm1]
    | succ n ihn =>
      have hm := M.polyMul_eval (M.sys.evalProd.symm (g ^ n)) (M.sys.evalProd.symm g) l
      simp only [Equiv.apply_symm_apply, ← pow_succ, M.polyMul_wt_one l hl, map_add,
        MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr] at hm
      push_cast; rw [← hm, ihn]; ring
  have hpow : M.powPoly g l = Polynomial.C (M.sys.evalProd.symm g l : ℚ) * Polynomial.X := by
    refine sub_eq_zero.mp (poly_eq_zero_of_nat_eval _ fun n ↦ ?_)
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h1 := M.powPoly_eval g (n : ℤ) l
    push_cast at h1 ⊢
    rw [h1, show g ^ (n : ℤ) = g ^ n from zpow_natCast g n, hnat n, sub_self]
  dsimp only [HallGroup.carnotRay]
  rw [hpow, hl, pow_one, Polynomial.coeff_C_mul_X]
  norm_cast

/-- For weight `2`, `polyMul l = carnotPoly l = X (inl l) + X (inr l) + B_l(x, y)`
where `B_l` is a bilinear form in the weight-`1` coordinates. -/
lemma HallGroup.polyMul_wt_two_bilinear (l : Fin M.sys.dim) (hl : M.sys.wt l = 2) :
    ∃ c : Fin M.sys.dim → Fin M.sys.dim → ℚ,
      (∀ i j, c i j ≠ 0 → M.sys.wt i = 1 ∧ M.sys.wt j = 1) ∧
      M.polyMul l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
        ∑ i : Fin M.sys.dim, ∑ j : Fin M.sys.dim,
          MvPolynomial.C (c i j) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) := by
  classical
  set Q := M.polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
  let c : Fin M.sys.dim → Fin M.sys.dim → ℚ := fun i j ↦
    Q.coeff (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1)
  have hQdeg : HasWeightedDeg (Sum.elim M.sys.wt M.sys.wt) 2 Q := by
    rw [← hl]
    exact hasWeightedDeg_sub (hasWeightedDeg_sub (M.polyMul_wdeg l) (hasWeightedDeg_X _ _))
      (hasWeightedDeg_X _ _)
  have hc_wt : ∀ i j, c i j ≠ 0 → M.sys.wt i = 1 ∧ M.sys.wt j = 1 := fun i j hne ↦ by
    have hmem : Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 ∈ Q.support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hle := hQdeg _ hmem
    rw [monoWeight_add, monoWeight_single, monoWeight_single] at hle
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul] at hle
    have hi := M.sys.wt_pos i
    have hj := M.sys.wt_pos j
    omega
  have hQ_eq : Q = ∑ i : Fin M.sys.dim, ∑ j : Fin M.sys.dim,
      MvPolynomial.C (c i j) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) := by
    ext mon
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum]
    by_cases hmon : mon ∈ Q.support
    · obtain ⟨_, _, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := M.polyMul_lower_tri l mon hmon
      have hle := hQdeg mon hmon
      have hi_mem : Sum.inl i₀ ∈ mon.support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi₀)
      have hj_mem : Sum.inr j₀ ∈ mon.support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj₀)
      have hmono_eq : mon = Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr j₀) 1 := by
        have htot : monoWeight (Sum.elim M.sys.wt M.sys.wt) mon =
            mon (Sum.inl i₀) * M.sys.wt i₀ + mon (Sum.inr j₀) * M.sys.wt j₀ +
              ∑ s ∈ (mon.support.erase (Sum.inl i₀)).erase (Sum.inr j₀),
                mon s * Sum.elim M.sys.wt M.sys.wt s := by
          simp only [monoWeight_def, Finsupp.sum]
          rw [← Finset.add_sum_erase _ _ hi_mem,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, hj_mem⟩)]
          simp only [Sum.elim_inl, Sum.elim_inr]; ring
        have h1 : 1 ≤ mon (Sum.inl i₀) * M.sys.wt i₀ := Nat.mul_pos hi₀ (M.sys.wt_pos i₀)
        have h2 : 1 ≤ mon (Sum.inr j₀) * M.sys.wt j₀ := Nat.mul_pos hj₀ (M.sys.wt_pos j₀)
        have hrem0 : ∑ s ∈ (mon.support.erase (Sum.inl i₀)).erase (Sum.inr j₀),
            mon s * Sum.elim M.sys.wt M.sys.wt s = 0 := by omega
        have hi1 : mon (Sum.inl i₀) = 1 := by
          have := M.sys.wt_pos i₀; nlinarith
        have hj1 : mon (Sum.inr j₀) = 1 := by
          have := M.sys.wt_pos j₀; nlinarith
        ext s
        simp only [add_apply, Finsupp.single_apply]
        by_cases hs1 : s = Sum.inl i₀
        · subst hs1; simp [hi1]
        · by_cases hs2 : s = Sum.inr j₀
          · subst hs2; simp [hj1]
          · simp only [hs1, hs2, ↓reduceIte, add_zero]
            by_contra hne0
            have hsmem : s ∈ (mon.support.erase (Sum.inl i₀)).erase (Sum.inr j₀) :=
              Finset.mem_erase.mpr ⟨hs2, Finset.mem_erase.mpr ⟨hs1,
                Finsupp.mem_support_iff.mpr hne0⟩⟩
            have hpos : 0 < mon s * Sum.elim M.sys.wt M.sys.wt s :=
              Nat.mul_pos (Nat.pos_of_ne_zero hne0)
                (by cases s with | inl a => exact M.sys.wt_pos a | inr b => exact M.sys.wt_pos b)
            have hle_sum := Finset.single_le_sum (f := fun s ↦ mon s * Sum.elim M.sys.wt M.sys.wt s)
              (fun _ _ ↦ Nat.zero_le _) hsmem
            omega
      rw [hmono_eq]
      symm
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            one_mul, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        · intro j _ hjne
          rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            one_mul, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
            ite_eq_right_iff.mpr]
          intro heq
          have := congrArg (fun f : Fin M.sys.dim ⊕ Fin M.sys.dim →₀ ℕ ↦ f (Sum.inr j)) heq
          simp [hjne] at this
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hine
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
        intro heq
        have := congrArg (fun f : Fin M.sys.dim ⊕ Fin M.sys.dim →₀ ℕ ↦ f (Sum.inl i)) heq
        simp [hine] at this
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmon]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; exact MvPolynomial.notMem_support_iff.mp hmon
      · rfl
  refine ⟨c, hc_wt, ?_⟩
  rw [← hQ_eq]; ring

/-! ### Continuity, Haar Measure Preservation, and Dilation Volume Scaling -/

lemma HallGroup.continuous_carnotMul :
    Continuous (fun p : (Fin M.sys.dim → ℝ) × (Fin M.sys.dim → ℝ) ↦ M.carnotMul p.1 p.2) := by
  refine continuous_pi fun l ↦ ?_
  dsimp only [HallGroup.carnotMul]
  rw [MvPolynomial.as_sum (M.carnotPoly l)]
  simp only [map_sum]
  refine continuous_finsetSum _ fun mon _ ↦ ?_
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod]
  refine continuous_const.mul (continuous_finsetProd _ fun s _ ↦ ?_)
  cases s with
  | inl i => exact ((continuous_apply i).comp continuous_fst).pow _
  | inr j => exact ((continuous_apply j).comp continuous_snd).pow _

lemma HallGroup.continuous_carnotInv : Continuous M.carnotInv := by
  refine continuous_pi fun l ↦ ?_
  dsimp only [HallGroup.carnotInv]
  rw [MvPolynomial.as_sum (M.carnotInvPoly l)]
  simp only [map_sum]
  refine continuous_finsetSum _ fun mon _ ↦ ?_
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod]
  refine continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
  exact (continuous_apply i).pow _

lemma HallGroup.continuous_carnotRay (g : G) : Continuous (M.carnotRay g) :=
  continuous_pi fun _l ↦ continuous_const.mul (continuous_id.pow _)

/-- Lower-triangular polynomial shear preserves Lebesgue measure on `Fin n → ℝ`. -/
private lemma volume_lowerTri_preimage :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (shift : (Fin n → ℝ) → (Fin n → ℝ)),
      Continuous shift →
      (∀ (x : Fin n → ℝ) (i : Fin n), f x i = x i + shift x i) →
      (∀ (x y : Fin n → ℝ) (i : Fin n),
        (∀ j : Fin n, j < i → x j = y j) → shift x i = shift y i) →
      ∀ (E : Set (Fin n → ℝ)), MeasurableSet E →
        MeasureTheory.volume (f ⁻¹' E) = MeasureTheory.volume E
  | 0, f, _, _, _, _, E, _ => by
    have hf : f = id := funext fun x ↦ funext fun i ↦ i.elim0
    rw [hf, Set.preimage_id]
  | n + 1, f, shift, hcont, hadd, hdep, E, hE => by
    -- Split `Fin (n + 1) → ℝ` into `(Fin n → ℝ) × ℝ` using `Fin.snoc`!
    let e : (Fin (n + 1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).trans
        (MeasurableEquiv.prodComm)
    have hmp_e : MeasureTheory.MeasurePreserving e MeasureTheory.volume
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).trans
        MeasureTheory.Measure.measurePreserving_swap
    let f_init : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦
      f (Fin.snoc (α := fun _ ↦ ℝ) u 0) i.castSucc
    let shift_init : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦
      shift (Fin.snoc (α := fun _ ↦ ℝ) u 0) i.castSucc
    have hsnoc_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) := by
      refine continuous_pi fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact continuous_snd
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
    have hshift_init_cont : Continuous shift_init :=
      continuous_pi fun i ↦ (continuous_apply i.castSucc).comp
        (hcont.comp (hsnoc_cont.comp (continuous_id.prodMk continuous_const)))
    have hadd_init : ∀ u i, f_init u i = u i + shift_init u i := fun u i ↦ by
      dsimp only [f_init, shift_init]
      rw [hadd (Fin.snoc (α := fun _ ↦ ℝ) u 0) i.castSucc, Fin.snoc_castSucc]
    have hdep_init : ∀ u v i, (∀ j < i, u j = v j) → shift_init u i = shift_init v i :=
      fun u v i huv ↦ hdep (Fin.snoc (α := fun _ ↦ ℝ) u 0) (Fin.snoc (α := fun _ ↦ ℝ) v 0)
        i.castSucc fun k hk ↦ by
          have hk_lt : k.val < n := lt_trans hk i.isLt
          have hk_eq : k = (⟨k.val, hk_lt⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hk_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact huv ⟨k.val, hk_lt⟩ (Fin.mk_lt_mk.mpr hk)
    let c_last : (Fin n → ℝ) → ℝ := fun u ↦ shift (Fin.snoc (α := fun _ ↦ ℝ) u 0) (Fin.last n)
    have hc_last_cont : Continuous c_last :=
      (continuous_apply (Fin.last n)).comp
        (hcont.comp (hsnoc_cont.comp (continuous_id.prodMk continuous_const)))
    have hfe : ∀ p : (Fin n → ℝ) × ℝ,
        e (f (e.symm p)) = (f_init p.1, p.2 + c_last p.1) := fun p ↦ by
      have hsymm : e.symm p = Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last n) p.2 p.1 (Fin.last n) =
            Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 (Fin.last n)
          rw [Fin.insertNth_apply_same, Fin.snoc_last]
        · change Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last n) p.2 p.1 j.castSucc =
            Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 j.castSucc
          rw [show j.castSucc = (Fin.last n).succAbove j by rw [Fin.succAbove_last],
            Fin.insertNth_apply_succAbove, Fin.succAbove_last, Fin.snoc_castSucc]
      rw [hsymm]
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · change f (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) ((Fin.last n).succAbove i) =
          f (Fin.snoc (α := fun _ ↦ ℝ) p.1 0) i.castSucc
        rw [Fin.succAbove_last, hadd, hadd, Fin.snoc_castSucc, Fin.snoc_castSucc]
        congr 1
        refine hdep _ _ i.castSucc fun k hk ↦ ?_
        have hk_lt : k.val < n := lt_trans hk i.isLt
        have hk_eq : k = (⟨k.val, hk_lt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hk_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · change f (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) (Fin.last n) =
          p.2 + shift (Fin.snoc (α := fun _ ↦ ℝ) p.1 0) (Fin.last n)
        rw [hadd, Fin.snoc_last]
        congr 1
        refine hdep _ _ (Fin.last n) fun k hk ↦ ?_
        have hk_lt : k.val < n := hk
        have hk_eq : k = (⟨k.val, hk_lt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hk_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
    -- Apply Tonelli on `e '' E`!
    set E' : Set ((Fin n → ℝ) × ℝ) := e.symm ⁻¹' E
    have hE' : MeasurableSet E' := e.symm.measurable hE
    have hf_cont : Continuous f :=
      continuous_pi fun i ↦ by
        have hfun : (fun x ↦ f x i) = fun x ↦ x i + shift x i := funext fun x ↦ hadd x i
        rw [hfun]; exact (continuous_apply i).add ((continuous_apply i).comp hcont)
    have hpre_eq : e.symm ⁻¹' (f ⁻¹' E) = (fun p ↦ (f_init p.1, p.2 + c_last p.1)) ⁻¹' E' := by
      ext p
      simp only [Set.mem_preimage, E', ← hfe p, MeasurableEquiv.symm_apply_apply]
    have hmeas_pre : MeasurableSet (e.symm ⁻¹' (f ⁻¹' E)) :=
      e.symm.measurable (hf_cont.measurable hE)
    rw [← hmp_e.symm.measure_preimage hE.nullMeasurableSet,
      ← hmp_e.symm.measure_preimage (hf_cont.measurable hE).nullMeasurableSet,
      MeasureTheory.Measure.prod_apply hmeas_pre, MeasureTheory.Measure.prod_apply hE']
    have hslice (u : Fin n → ℝ) :
        MeasureTheory.volume (Prod.mk u ⁻¹' (e.symm ⁻¹' (f ⁻¹' E))) =
          MeasureTheory.volume (Prod.mk (f_init u) ⁻¹' E') := by
      have hset : Prod.mk u ⁻¹' (e.symm ⁻¹' (f ⁻¹' E)) =
          (fun t : ℝ ↦ t + c_last u) ⁻¹' (Prod.mk (f_init u) ⁻¹' E') := by
        ext t; rw [Set.mem_preimage, hpre_eq]; rfl
      rw [hset]
      exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume (c_last u) _
    simp_rw [hslice]
    -- Change of variable `u ↦ f_init u` via the induction hypothesis!
    let g : (Fin n → ℝ) → ENNReal := fun v ↦ MeasureTheory.volume (Prod.mk v ⁻¹' E')
    have hg_meas : Measurable g := measurable_measure_prodMk_left hE'
    have hmp_init :
        MeasureTheory.MeasurePreserving f_init MeasureTheory.volume MeasureTheory.volume :=
      ⟨(continuous_pi fun i ↦ by
          have hfun : (fun u ↦ f_init u i) = fun u ↦ u i + shift_init u i :=
            funext fun u ↦ hadd_init u i
          rw [hfun]
          exact (continuous_apply i).add ((continuous_apply i).comp hshift_init_cont)).measurable,
        MeasureTheory.Measure.ext fun S hS ↦ by
          rw [MeasureTheory.Measure.map_apply (continuous_pi fun i ↦ by
            have hfun : (fun u ↦ f_init u i) = fun u ↦ u i + shift_init u i :=
              funext fun u ↦ hadd_init u i
            rw [hfun]
            exact (continuous_apply i).add
              ((continuous_apply i).comp hshift_init_cont)).measurable hS]
          exact volume_lowerTri_preimage n f_init shift_init
            hshift_init_cont hadd_init hdep_init S hS⟩
    exact hmp_init.lintegral_comp hg_meas

/-- Left Carnot translation preserves Lebesgue measure on `Fin M.sys.dim → ℝ`. -/
lemma HallGroup.volume_carnotMul_image (a : Fin M.sys.dim → ℝ) (E : Set (Fin M.sys.dim → ℝ))
    (hE : MeasurableSet E) :
    MeasureTheory.volume (M.carnotMul a '' E) = MeasureTheory.volume E := by
  have himg : M.carnotMul a '' E = (M.carnotMul (M.carnotInv a)) ⁻¹' E := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, ← M.carnotMul_assoc, M.inv_carnotMul, M.zero_carnotMul]
      exact hx
    · intro hy
      refine ⟨M.carnotMul (M.carnotInv a) y, hy, ?_⟩
      rw [← M.carnotMul_assoc, M.carnotMul_inv, M.zero_carnotMul]
  rw [himg]
  set b := M.carnotInv a
  let shift : (Fin M.sys.dim → ℝ) → (Fin M.sys.dim → ℝ) := fun x l ↦
    b l + MvPolynomial.aeval (Sum.elim b x)
      (M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l))
  refine volume_lowerTri_preimage M.sys.dim (M.carnotMul b) shift ?_ ?_ ?_ E hE
  · refine continuous_pi fun l ↦ continuous_const.add ?_
    set Q := M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
    have hfun : (fun x : Fin M.sys.dim → ℝ ↦ MvPolynomial.aeval (Sum.elim b x) Q) =
        fun x ↦ ∑ mon ∈ Q.support,
          (algebraMap ℚ ℝ) (Q.coeff mon) *
            ∏ s ∈ mon.support, Sum.elim b x s ^ mon s := by
      funext x
      conv_lhs => rw [MvPolynomial.as_sum Q]
      simp only [map_sum, MvPolynomial.aeval_monomial, Finsupp.prod]
    rw [hfun]
    refine continuous_finsetSum _ fun mon _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun s _ ↦ ?_)
    cases s with
    | inl i =>
      exact (continuous_const : Continuous (fun _ : Fin M.sys.dim → ℝ ↦ b i ^ mon (Sum.inl i)))
    | inr j => exact (continuous_apply j).pow _
  · intro x l
    dsimp only [HallGroup.carnotMul, shift]
    have hsp : M.carnotPoly l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
        (M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by
      rw [sub_sub, add_sub_cancel]
    conv_lhs => rw [hsp]
    rw [map_add, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Sum.elim_inl,
      Sum.elim_inr]
    ring
  · intro x y l hxy
    dsimp only [shift]
    congr 1
    set Q := M.carnotPoly l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
    rw [MvPolynomial.as_sum Q, map_sum, map_sum]
    refine Finset.sum_congr rfl fun mon hmon ↦ ?_
    obtain ⟨_, hright, _, _⟩ := M.carnotPoly_lower_tri l mon hmon
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    congr 1; rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
    cases s with
    | inl i => rfl
    | inr j => simp only [Sum.elim_inr]; rw [hxy j (hright j hspos)]

/-- Exact Lebesgue volume scaling under graded Carnot dilation `δ_t`. -/
lemma HallGroup.volume_dilate_image (t : ℝ) (E : Set (Fin M.sys.dim → ℝ)) :
    MeasureTheory.volume (M.dilate t '' E) =
      ENNReal.ofReal (|t| ^ (∑ i : Fin M.sys.dim, M.sys.wt i)) * MeasureTheory.volume E := by
  let L : (Fin M.sys.dim → ℝ) →ₗ[ℝ] (Fin M.sys.dim → ℝ) :=
    { toFun := M.dilate t
      map_add' := fun x y ↦ funext fun i ↦ by simp [HallGroup.dilate, mul_add]
      map_smul' := fun c x ↦ funext fun i ↦ by simp [HallGroup.dilate]; ring }
  have hL_eq : (L : (Fin M.sys.dim → ℝ) → (Fin M.sys.dim → ℝ)) = M.dilate t := rfl
  have hdet : LinearMap.det L = t ^ (∑ i : Fin M.sys.dim, M.sys.wt i) := by
    rw [← LinearMap.det_toMatrix' L]
    have hmat :
        LinearMap.toMatrix' L = Matrix.diagonal (fun i : Fin M.sys.dim ↦ t ^ M.sys.wt i) := by
      ext i j
      simp only [LinearMap.toMatrix'_apply, L, LinearMap.coe_mk, AddHom.coe_mk, HallGroup.dilate,
        Pi.single_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h; ring
      · simp
    rw [hmat, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  rw [← hL_eq, MeasureTheory.Measure.addHaar_image_linearMap, hdet, abs_pow]

/-! ### Rescaled Convergence to `carnotMul` and `carnotRay` -/

private lemma rescaled_remainder_tendsto_zero {σ : Type*} (wt : σ → ℕ) (D : ℕ)
    (R : MvPolynomial σ ℚ) (hR : ∀ mon ∈ R.support, monoWeight wt mon < D)
    (z : ℕ → σ → ℝ) (z₀ : σ → ℝ)
    (hz : ∀ s, Filter.Tendsto (fun n ↦ z n s) Filter.atTop (nhds (z₀ s))) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((1 / (n : ℝ)) ^ D) *
        MvPolynomial.aeval (fun s ↦ (n : ℝ) ^ wt s * z n s) R)
      Filter.atTop (nhds 0) := by
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      ((1 / (n : ℝ)) ^ D) * MvPolynomial.aeval (fun s ↦ (n : ℝ) ^ wt s * z n s) R =
        ∑ mon ∈ R.support,
          ((algebraMap ℚ ℝ (R.coeff mon) * ∏ s ∈ mon.support, z n s ^ mon s) *
            ((n : ℝ)⁻¹) ^ (D - monoWeight wt mon)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    conv_lhs => rw [MvPolynomial.as_sum R]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mon hmon ↦ ?_
    have hlt := hR mon hmon
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have hprod : (∏ s ∈ mon.support, ((n : ℝ) ^ wt s * z n s) ^ mon s) =
        (n : ℝ) ^ monoWeight wt mon * (∏ s ∈ mon.support, z n s ^ mon s) := by
      have hterm (s : σ) : ((n : ℝ) ^ wt s * z n s) ^ mon s =
          (n : ℝ) ^ (mon s * wt s) * z n s ^ mon s := by
        rw [mul_pow, ← pow_mul, mul_comm (wt s)]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprod, one_div, inv_pow]
    have hpow_sub :
        ((n : ℝ) ^ D)⁻¹ * (n : ℝ) ^ monoWeight wt mon =
          ((n : ℝ)⁻¹) ^ (D - monoWeight wt mon) := by
      rw [inv_pow]
      have hadd : D - monoWeight wt mon + monoWeight wt mon = D := Nat.sub_add_cancel hlt.le
      conv_lhs => rw [← hadd, pow_add, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hn0), mul_one]
    calc ((n : ℝ) ^ D)⁻¹ * (algebraMap ℚ ℝ (R.coeff mon) *
            ((n : ℝ) ^ monoWeight wt mon * ∏ s ∈ mon.support, z n s ^ mon s))
        = (algebraMap ℚ ℝ (R.coeff mon) * ∏ s ∈ mon.support, z n s ^ mon s) *
            (((n : ℝ) ^ D)⁻¹ * (n : ℝ) ^ monoWeight wt mon) := by ring
      _ = _ := by rw [hpow_sub]
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rw [show (0 : ℝ) = ∑ _ ∈ R.support, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun mon hmon ↦ ?_
  have hpos : 0 < D - monoWeight wt mon := Nat.sub_pos_of_lt (hR mon hmon)
  have hprod_t : Filter.Tendsto
      (fun n : ℕ ↦ algebraMap ℚ ℝ (R.coeff mon) * ∏ s ∈ mon.support, z n s ^ mon s)
      Filter.atTop (nhds (algebraMap ℚ ℝ (R.coeff mon) * ∏ s ∈ mon.support, z₀ s ^ mon s)) :=
    tendsto_const_nhds.mul (tendsto_finsetProd _ fun s _ ↦ (hz s).pow _)
  have hinv_t : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (D - monoWeight wt mon))
      Filter.atTop (nhds 0) := by
    rw [← zero_pow hpos.ne']
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow _
  simpa using hprod_t.mul hinv_t

lemma HallGroup.rescaledMul_tendsto_carnotMul (x y : ℕ → Fin M.sys.dim → ℝ)
    (x₀ y₀ : Fin M.sys.dim → ℝ)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀))
    (hy : Filter.Tendsto y Filter.atTop (nhds y₀)) :
    Filter.Tendsto (fun n : ℕ ↦ M.rescaledMul (n : ℝ) (x n) (y n))
      Filter.atTop (nhds (M.carnotMul x₀ y₀)) := by
  rw [tendsto_pi_nhds] at hx hy ⊢
  intro l
  have hsplit : M.polyMul l = M.carnotPoly l + (M.polyMul l - M.carnotPoly l) := by
    rw [add_comm, sub_add_cancel]
  have hR_deg : ∀ mon ∈ (M.polyMul l - M.carnotPoly l).support,
      monoWeight (Sum.elim M.sys.wt M.sys.wt) mon < M.sys.wt l :=
    fun mon hmon ↦ Nat.lt_of_le_of_lt
      (hasWeightedDeg_sub_topWeightedPart (M.polyMul_wdeg l) mon hmon)
      (Nat.sub_lt (M.sys.wt_pos l) Nat.one_pos)
  generalize hR_eq : M.polyMul l - M.carnotPoly l = R at hsplit hR_deg
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      M.rescaledMul (n : ℝ) (x n) (y n) l =
        M.carnotMul (x n) (y n) l +
          (1 / (n : ℝ)) ^ M.sys.wt l *
            MvPolynomial.aeval (fun s ↦ (n : ℝ) ^ Sum.elim M.sys.wt M.sys.wt s *
              Sum.elim (x n) (y n) s) R := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [HallGroup.rescaledMul, HallGroup.dilate, HallGroup.mulReal]
    have harg : Sum.elim (M.dilate (n : ℝ) (x n)) (M.dilate (n : ℝ) (y n)) =
        fun s ↦ (n : ℝ) ^ Sum.elim M.sys.wt M.sys.wt s * Sum.elim (x n) (y n) s := by
      funext s; cases s <;> rfl
    rw [harg, hsplit, map_add, mul_add]
    congr 1
    rw [HallGroup.carnotPoly_def, aeval_dilate_topWeightedPart]
    dsimp only [HallGroup.carnotMul, HallGroup.carnotPoly_def]
    rw [one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hn0), one_mul]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ M.carnotMul (x n) (y n) l)
      Filter.atTop (nhds (M.carnotMul x₀ y₀ l)) := by
    dsimp only [HallGroup.carnotMul]
    rw [MvPolynomial.as_sum (M.carnotPoly l)]
    simp only [map_sum]
    refine tendsto_finsetSum _ fun mon _ ↦ ?_
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod]
    refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun s _ ↦ ?_)
    cases s with
    | inl i => exact (hx i).pow _
    | inr j => exact (hy j).pow _
  have h2 := rescaled_remainder_tendsto_zero (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)
    R hR_deg (fun n ↦ Sum.elim (x n) (y n)) (Sum.elim x₀ y₀)
    (fun s ↦ by cases s with | inl i => exact hx i | inr j => exact hy j)
  have h12 : Filter.Tendsto (fun n : ℕ ↦ M.carnotMul (x n) (y n) l +
      (1 / (n : ℝ)) ^ M.sys.wt l *
        MvPolynomial.aeval (fun s ↦ (n : ℝ) ^ Sum.elim M.sys.wt M.sys.wt s *
          Sum.elim (x n) (y n) s) R)
      Filter.atTop (nhds (M.carnotMul x₀ y₀ l)) := by
    have h := h1.add h2
    rw [add_zero] at h
    exact h
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) h12

lemma HallGroup.dilate_coord_pow_tendsto_carnotRay (g : G) :
    Filter.Tendsto (fun n : ℕ ↦ M.dilate (1 / (n : ℝ)) (M.coordReal (g ^ n)))
      Filter.atTop (nhds (M.carnotRay g 1)) := by
  rw [tendsto_pi_nhds]
  intro l
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      M.dilate (1 / (n : ℝ)) (M.coordReal (g ^ n)) l =
        ((M.powPoly g l).coeff (M.sys.wt l) : ℝ) +
          ∑ d ∈ Finset.range (M.sys.wt l),
            ((M.powPoly g l).coeff d : ℝ) * ((n : ℝ)⁻¹) ^ (M.sys.wt l - d) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [HallGroup.dilate, HallGroup.coordReal]
    have hq := M.powPoly_eval g (n : ℤ) l
    rw [zpow_natCast, Int.cast_natCast] at hq
    have hreal : (M.sys.evalProd.symm (g ^ n) l : ℝ) =
        ∑ d ∈ Finset.range (M.sys.wt l + 1),
          ((M.powPoly g l).coeff d : ℝ) * (n : ℝ) ^ d := by
      have hcast : (M.sys.evalProd.symm (g ^ n) l : ℝ) =
          (((M.powPoly g l).eval (n : ℚ) : ℚ) : ℝ) := by
        rw [hq]; norm_cast
      rw [hcast, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (M.powPoly_deg g l))]
      push_cast; rfl
    rw [hreal, Finset.sum_range_succ, mul_add, one_div, inv_pow]
    have htop : ((n : ℝ) ^ M.sys.wt l)⁻¹ * (((M.powPoly g l).coeff (M.sys.wt l) : ℝ) *
        (n : ℝ) ^ M.sys.wt l) = ((M.powPoly g l).coeff (M.sys.wt l) : ℝ) := by
      rw [mul_comm (((M.powPoly g l).coeff (M.sys.wt l) : ℝ)), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hn0), one_mul]
    rw [htop, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_lt : d < M.sys.wt l := Finset.mem_range.mp hd
    have hadd : M.sys.wt l - d + d = M.sys.wt l := Nat.sub_add_cancel hd_lt.le
    rw [inv_pow]
    calc ((n : ℝ) ^ M.sys.wt l)⁻¹ * (((M.powPoly g l).coeff d : ℝ) * (n : ℝ) ^ d)
        = ((M.powPoly g l).coeff d : ℝ) * (((n : ℝ) ^ M.sys.wt l)⁻¹ * (n : ℝ) ^ d) := by ring
      _ = ((M.powPoly g l).coeff d : ℝ) * (((n : ℝ) ^ (M.sys.wt l - d))⁻¹) := by
          congr 1
          conv_lhs => rw [← hadd, pow_add, mul_inv]
          rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hn0), mul_one]
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hsum0 : Filter.Tendsto (fun n : ℕ ↦ ∑ d ∈ Finset.range (M.sys.wt l),
      ((M.powPoly g l).coeff d : ℝ) * ((n : ℝ)⁻¹) ^ (M.sys.wt l - d))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.range (M.sys.wt l), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun d hd ↦ ?_
    have hd_lt : d < M.sys.wt l := Finset.mem_range.mp hd
    have hpos : 0 < M.sys.wt l - d := by omega
    have hinv_t : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (M.sys.wt l - d))
        Filter.atTop (nhds 0) := by
      rw [← zero_pow hpos.ne']
      exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow _
    simpa using tendsto_const_nhds.mul hinv_t
  simpa [HallGroup.carnotRay] using tendsto_const_nhds.add hsum0

end CarnotGroupLaws

end PaperLib.GroupTheory.Growth
