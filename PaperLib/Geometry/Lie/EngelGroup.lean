module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.Homeomorph.TransferInstance
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Manifold.Algebra.Quotient

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The Four-Dimensional Engel and Oscillator Lie Groups

Two four-dimensional connected smooth real Lie groups with discrete quotients, covering maps,
Lie-algebraic structure, and involutions:
1. `EngelGroup`: simply connected 4D 3-step nilpotent Engel group on `EuclideanSpace ℝ (Fin 4)`
   with faithful `4 × 4` matrix representation, center `{⟨0, 0, 0, t⟩}`, torsion-freeness, discrete
   central lattices `centralLattice t`, 2-sheeted covering homomorphisms `doubleCoverHom t`, smooth
   scaling isomorphisms `scaleEquiv t ht`, centrality of torsion in central quotients, and
   left-invariant vector fields realizing the filiform Lie algebra `A_{4,1}`.
2. `OscillatorGroup`: connected 4D solvable oscillator group `H₃ ⋊ S¹` on
   `ℝ × ℝ × ℝ × AddCircle (2 * Real.pi)` with non-central involution `involutionElem` (adjoint
   differential `diag(-1, -1, 1, 1)` at `1`) whose order-2 subgroup `involutionSubgroup` is
   discrete, non-normal, and has trivial normal core.

## Main declarations
* `EngelGroup`, `EngelGroup.instLieGroup`, `EngelGroup.upperCentralSeries_three_eq_top`,
  `EngelGroup.instIsNilpotent`, `EngelGroup.pow_eq_one_mem_center_of_le_center`,
  `EngelGroup.doubleCoverHom`, `EngelGroup.scaleEquiv`, `EngelGroup.bracket_apply`.
* `OscillatorGroup`, `OscillatorGroup.instLieGroup`, `OscillatorGroup.involutionElem`,
  `OscillatorGroup.involutionSubgroup`, `OscillatorGroup.normalCore_involutionSubgroup`.
-/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff

private theorem natCard_subgroup_eq_two {G : Type*} [Group G] (H : Subgroup G) {a : G}
    (ha : a ≠ 1) (hmem : ∀ x, x ∈ H ↔ x = 1 ∨ x = a) : Nat.card H = 2 := by
  classical
  refine (Nat.card_congr ⟨fun x ↦ decide (x.val = a),
    fun b ↦ if b then ⟨a, (hmem a).mpr (Or.inr rfl)⟩ else ⟨1, H.one_mem⟩,
    fun ⟨x, hx⟩ ↦ by rcases (hmem x).mp hx with rfl | rfl <;> simp [ha.symm],
    fun b ↦ by cases b <;> simp [ha.symm]⟩).trans (by simp)

private theorem mem_zpowers_of_sq_eq_one_iff {G : Type*} [Group G] {a : G} (ha : a ^ 2 = 1)
    (x : G) : x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, by simp⟩, ⟨1, by simp⟩]⟩
  subst hk; rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [show (m + m : ℤ) = 2 * m by ring, zpow_mul, zpow_two, ← sq, ha, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_two, ← sq, ha, one_zpow, one_mul, zpow_one]

private theorem hasMFDerivAt_pullback_fwd {E H M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace H N] (e : M ≃ₜ N) (x : M) :
    let := e.pullbackChartedSpace (H := H)
    HasMFDerivAt I I e x (ContinuousLinearMap.id ℝ E) := by
  let := e.pullbackChartedSpace (H := H); refine ⟨e.continuous.continuousAt, ?_⟩
  convert (hasMFDerivAt_id (I := I) (x := e x)).2 using 1
  exacts [by simp [writtenInExtChartAt, Function.comp_def], by ext; rfl, by simp]

private theorem hasMFDerivAt_pullback_symm {E H M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace H N] (e : M ≃ₜ N) (x : M) :
    let := e.pullbackChartedSpace (H := H)
    HasMFDerivAt I I e.symm (e x) (ContinuousLinearMap.id ℝ E) := by
  let := e.pullbackChartedSpace (H := H); refine ⟨e.symm.continuous.continuousAt, ?_⟩
  convert (hasMFDerivAt_id (I := I) (x := e x)).2 using 1
  exacts [by simp [writtenInExtChartAt, Function.comp_def], by ext; rfl]

/-! ### Part 1: The Four-Dimensional Engel Lie Group -/

/-- The simply connected four-dimensional Engel Lie group `EngelGroup`, with global coordinates
`(a, b, c, d) ∈ ℝ⁴` and group law
`(a, b, c, d) * (a', b', c', d') = (a + a', b + b', c + c' + a b', d + d' + a c' + a² b' / 2)`. -/
@[ext] structure EngelGroup where
  /-- Coordinates `(a, b, c, d)` of an element of `EngelGroup`. -/
  (a b c d : ℝ)

namespace EngelGroup
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-- Multiplication on `EngelGroup`. -/
instance instMul : Mul EngelGroup where
  mul g h := ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b,
    g.d + h.d + g.a * h.c + (1 / 2 : ℝ) * g.a ^ 2 * h.b⟩

/-- Identity element `(0, 0, 0, 0)` of `EngelGroup`. -/
instance instOne : One EngelGroup where one := ⟨0, 0, 0, 0⟩

/-- Inversion on `EngelGroup`. -/
instance instInv : Inv EngelGroup where
  inv g := ⟨-g.a, -g.b, -g.c + g.a * g.b, -g.d + g.a * g.c - (1 / 2 : ℝ) * g.a ^ 2 * g.b⟩

@[simp] theorem mul_a (g h : EngelGroup) : (g * h).a = g.a + h.a := rfl

@[simp] theorem mul_b (g h : EngelGroup) : (g * h).b = g.b + h.b := rfl

@[simp] theorem mul_c (g h : EngelGroup) : (g * h).c = g.c + h.c + g.a * h.b := rfl

@[simp] theorem mul_d (g h : EngelGroup) :
    (g * h).d = g.d + h.d + g.a * h.c + (1 / 2 : ℝ) * g.a ^ 2 * h.b := rfl

@[simp] theorem one_a : (1 : EngelGroup).a = 0 := rfl

@[simp] theorem one_b : (1 : EngelGroup).b = 0 := rfl

@[simp] theorem one_c : (1 : EngelGroup).c = 0 := rfl

@[simp] theorem one_d : (1 : EngelGroup).d = 0 := rfl

@[simp] theorem inv_a (g : EngelGroup) : g⁻¹.a = -g.a := rfl

@[simp] theorem inv_b (g : EngelGroup) : g⁻¹.b = -g.b := rfl

@[simp] theorem inv_c (g : EngelGroup) : g⁻¹.c = -g.c + g.a * g.b := rfl

@[simp] theorem inv_d (g : EngelGroup) :
    g⁻¹.d = -g.d + g.a * g.c - (1 / 2 : ℝ) * g.a ^ 2 * g.b := rfl

/-- The group structure on `EngelGroup`. -/
instance instGroup : Group EngelGroup where
  mul_assoc _ _ _ := by ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  inv_mul_cancel _ := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, inv_a, inv_b, inv_c, inv_d,
      one_a, one_b, one_c, one_d] <;> ring

/-- The `4 × 4` upper-unitriangular real matrix representation of `EngelGroup`. -/
def toMatrix (g : EngelGroup) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![1, g.a, (1 / 2 : ℝ) * g.a ^ 2, g.d],
    ![0, 1, g.a, g.c],
    ![0, 0, 1, g.b],
    ![0, 0, 0, 1]]

theorem toMatrix_def (g : EngelGroup) : toMatrix g =
    Matrix.of ![
      ![1, g.a, (1 / 2 : ℝ) * g.a ^ 2, g.d],
      ![0, 1, g.a, g.c],
      ![0, 0, 1, g.b],
      ![0, 0, 0, 1]] := rfl

@[simp] theorem toMatrix_01 (g : EngelGroup) : toMatrix g 0 1 = g.a := rfl

@[simp] theorem toMatrix_23 (g : EngelGroup) : toMatrix g 2 3 = g.b := rfl

@[simp] theorem toMatrix_13 (g : EngelGroup) : toMatrix g 1 3 = g.c := rfl

@[simp] theorem toMatrix_03 (g : EngelGroup) : toMatrix g 0 3 = g.d := rfl

/-- The faithful group homomorphism from `EngelGroup` into `4 × 4` real matrices. -/
def toMatrixHom : EngelGroup →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun := toMatrix
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix]
  map_mul' g h := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

@[simp] theorem toMatrixHom_apply (g : EngelGroup) : toMatrixHom g = toMatrix g := rfl

/-- The upper-unitriangular matrix representation of `EngelGroup` is faithful. -/
theorem toMatrixHom_injective : Function.Injective toMatrixHom := fun _ _ h ↦
  EngelGroup.ext (congrFun (congrFun h 0) 1) (congrFun (congrFun h 2) 3)
    (congrFun (congrFun h 1) 3) (congrFun (congrFun h 0) 3)

/-! #### Smooth Manifold and Lie Group Structure on `EngelGroup` -/

/-- Global coordinate equivalence `EngelGroup ≃ EuclideanSpace ℝ (Fin 4)`. -/
def equivEuclidean : EngelGroup ≃ E4 where
  toFun g := WithLp.toLp 2 ![g.a, g.b, g.c, g.d]; invFun x := ⟨x 0, x 1, x 2, x 3⟩
  left_inv _ := rfl; right_inv x := by ext i; fin_cases i <;> rfl

/-- Topology on `EngelGroup`, transported from `EuclideanSpace ℝ (Fin 4)`. -/
instance instTopologicalSpace : TopologicalSpace EngelGroup := equivEuclidean.topologicalSpace

/-- Global coordinate homeomorphism `EngelGroup ≃ₜ EuclideanSpace ℝ (Fin 4)`. -/
def homeomorphEuclidean : EngelGroup ≃ₜ E4 := equivEuclidean.homeomorph

@[simp] theorem homeomorphEuclidean_apply (g : EngelGroup) :
    homeomorphEuclidean g = WithLp.toLp 2 ![g.a, g.b, g.c, g.d] := rfl

@[simp] theorem homeomorphEuclidean_symm_apply (x : E4) :
    homeomorphEuclidean.symm x = ⟨x 0, x 1, x 2, x 3⟩ := rfl

/-- `EngelGroup` is Hausdorff. -/
instance instT2Space : T2Space EngelGroup := homeomorphEuclidean.symm.t2Space

/-- `EngelGroup` is connected. -/
instance instConnectedSpace : ConnectedSpace EngelGroup :=
  homeomorphEuclidean.symm.surjective.connectedSpace homeomorphEuclidean.symm.continuous

/-- `EngelGroup` is simply connected, being homeomorphic to `ℝ⁴`. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace EngelGroup := by
  have : SimplyConnectedSpace E4 := SimplyConnectedSpace.ofContractible _
  exact homeomorphEuclidean.toHomotopyEquiv.simplyConnectedSpace

/-- Smooth chart atlas on `EngelGroup`, pulled back from `EuclideanSpace ℝ (Fin 4)`. -/
instance instChartedSpace : ChartedSpace E4 EngelGroup := homeomorphEuclidean.pullbackChartedSpace

/-- `EngelGroup` is a smooth (and analytic) manifold modelled on `EuclideanSpace ℝ (Fin 4)`. -/
instance instIsManifold {n : ℕ∞ω} : IsManifold I4 n EngelGroup :=
  homeomorphEuclidean.pullback_isManifold I4 n

/-- Global coordinate diffeomorphism `EngelGroup ≃ₘ^n EuclideanSpace ℝ (Fin 4)`. -/
def diffeomorphEuclidean (n : ℕ∞ω) : EngelGroup ≃ₘ^n⟮I4, I4⟯ E4 :=
  homeomorphEuclidean.pullbackDiffeomorph I4 n

@[simp] theorem coe_diffeomorphEuclidean (n : ℕ∞ω) :
    ⇑(diffeomorphEuclidean n) = homeomorphEuclidean :=
  homeomorphEuclidean.coe_pullbackDiffeomorph I4 n

@[simp] theorem coe_diffeomorphEuclidean_symm (n : ℕ∞ω) :
    ⇑(diffeomorphEuclidean n).symm = homeomorphEuclidean.symm :=
  homeomorphEuclidean.coe_pullbackDiffeomorph_symm I4 n

private theorem contMDiff_engel_mk {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} {fa fb fc fd : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) n fa) (hb : ContMDiff I 𝓘(ℝ) n fb)
    (hc : ContMDiff I 𝓘(ℝ) n fc) (hd : ContMDiff I 𝓘(ℝ) n fd) :
    ContMDiff I I4 n (fun x ↦ (⟨fa x, fb x, fc x, fd x⟩ : EngelGroup)) := by
  have hcomp : (fun x ↦ (⟨fa x, fb x, fc x, fd x⟩ : EngelGroup)) =
      (diffeomorphEuclidean n).symm ∘ (EuclideanSpace.equiv (Fin 4) ℝ).symm ∘
        fun x ↦ ![fa x, fb x, fc x, fd x] := by ext x <;> simp
  rw [hcomp]
  exact (diffeomorphEuclidean n).symm.contMDiff.comp <|
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contMDiff.comp <|
      contMDiff_pi_module_iff.mpr fun i ↦ by fin_cases i <;> assumption

private theorem contMDiff_coord_engel {n : ℕ∞ω} (i : Fin 4) :
    ContMDiff I4 𝓘(ℝ) n (fun g : EngelGroup ↦ homeomorphEuclidean g i) := by
  simpa [Function.comp_def] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp (diffeomorphEuclidean n).contMDiff

/-- `EngelGroup` is a `C^n` Lie group for every regularity order `n : ℕ∞ω`. -/
instance instLieGroup {n : ℕ∞ω} : LieGroup I4 n EngelGroup := by
  have ha : ContMDiff I4 𝓘(ℝ) n a := contMDiff_coord_engel 0
  have hb : ContMDiff I4 𝓘(ℝ) n b := contMDiff_coord_engel 1
  have hc : ContMDiff I4 𝓘(ℝ) n c := contMDiff_coord_engel 2
  have hd : ContMDiff I4 𝓘(ℝ) n d := contMDiff_coord_engel 3
  exact
    { contMDiff_mul := contMDiff_engel_mk ((ha.comp contMDiff_fst).add (ha.comp contMDiff_snd))
        ((hb.comp contMDiff_fst).add (hb.comp contMDiff_snd))
        (((hc.comp contMDiff_fst).add (hc.comp contMDiff_snd)).add
          ((ha.comp contMDiff_fst).mul (hb.comp contMDiff_snd)))
        ((((hd.comp contMDiff_fst).add (hd.comp contMDiff_snd)).add
          ((ha.comp contMDiff_fst).mul (hc.comp contMDiff_snd))).add
          ((contMDiff_const.mul ((ha.comp contMDiff_fst).pow 2)).mul (hb.comp contMDiff_snd)))
      contMDiff_inv := contMDiff_engel_mk ha.neg hb.neg (hc.neg.add (ha.mul hb))
        ((hd.neg.add (ha.mul hc)).sub ((contMDiff_const.mul (ha.pow 2)).mul hb)) }

/-- `EngelGroup` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup EngelGroup :=
  topologicalGroup_of_lieGroup I4 ∞

/-! #### Center, Torsion-Freeness, and Centrality of Torsion in Central Quotients -/

/-- The central element `(0, 0, 0, t)` of `EngelGroup`. -/
def centralElem (t : ℝ) : EngelGroup := ⟨0, 0, 0, t⟩

theorem centralElem_def (t : ℝ) : centralElem t = ⟨0, 0, 0, t⟩ := rfl

@[simp] theorem centralElem_a (t : ℝ) : (centralElem t).a = 0 := rfl

@[simp] theorem centralElem_b (t : ℝ) : (centralElem t).b = 0 := rfl

@[simp] theorem centralElem_c (t : ℝ) : (centralElem t).c = 0 := rfl

@[simp] theorem centralElem_d (t : ℝ) : (centralElem t).d = t := rfl

@[simp] theorem centralElem_zero : centralElem 0 = 1 := rfl

@[simp] theorem centralElem_add (s t : ℝ) :
    centralElem (s + t) = centralElem s * centralElem t := by ext <;> simp

@[simp] theorem centralElem_neg (t : ℝ) : centralElem (-t) = (centralElem t)⁻¹ := by ext <;> simp

theorem centralElem_injective : Function.Injective centralElem := fun _ _ h ↦ congrArg d h

@[simp] theorem centralElem_pow (t : ℝ) (n : ℕ) : centralElem t ^ n = centralElem (n * t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← centralElem_add]; congr 1; push_cast; ring

@[simp] theorem centralElem_zpow (t : ℝ) (k : ℤ) : centralElem t ^ k = centralElem (k * t) := by
  cases k with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, centralElem_pow, ← centralElem_neg]; congr 1; push_cast; ring

/-- The center of `EngelGroup` consists precisely of the elements with `a = b = c = 0`. -/
theorem mem_center_iff (g : EngelGroup) :
    g ∈ Subgroup.center EngelGroup ↔ g.a = 0 ∧ g.b = 0 ∧ g.c = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hg ↦ ?_, fun ⟨ha, hb, hc⟩ h ↦ by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, ha, hb, hc] <;> ring⟩
  have h1 := hg ⟨1, 0, 0, 0⟩; have h2 := hg ⟨0, 1, 0, 0⟩
  have hb : g.b = 0 := by have := congrArg c h1; simp only [mul_c] at this; linarith
  have hc : g.c = 0 := by have := congrArg d h1; simp only [mul_d, hb] at this; linarith
  exact ⟨by have := congrArg c h2; simp only [mul_c] at this; linarith, hb, hc⟩

@[simp] theorem centralElem_mem_center (t : ℝ) : centralElem t ∈ Subgroup.center EngelGroup :=
  (mem_center_iff (centralElem t)).mpr ⟨rfl, rfl, rfl⟩

/-- The third term of the upper central series of `EngelGroup` is the whole group. -/
theorem upperCentralSeries_three_eq_top : Subgroup.upperCentralSeries EngelGroup 3 = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [Subgroup.mem_upperCentralSeries_succ_iff]; intro h
  rw [Subgroup.mem_upperCentralSeries_succ_iff]; intro k
  rw [Subgroup.upperCentralSeries_one, mem_center_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [commutatorElement_def, mul_a, mul_b, mul_c, inv_a, inv_b, inv_c] <;> ring

/-- `EngelGroup` is a 3-step nilpotent group. -/
instance instIsNilpotent : Group.IsNilpotent EngelGroup := ⟨3, upperCentralSeries_three_eq_top⟩

@[simp] theorem pow_a (g : EngelGroup) (n : ℕ) : (g ^ n).a = n * g.a := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, mul_a, ih]; push_cast; ring

@[simp] theorem pow_b (g : EngelGroup) (n : ℕ) : (g ^ n).b = n * g.b := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, mul_b, ih]; push_cast; ring

private theorem pow_c_of_a_zero {g : EngelGroup} (ha : g.a = 0) (n : ℕ) : (g ^ n).c = n * g.c := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_c, pow_a, ha, mul_zero, zero_mul, add_zero, ih]; push_cast; ring

private theorem pow_d_of_a_zero {g : EngelGroup} (ha : g.a = 0) (n : ℕ) : (g ^ n).d = n * g.d := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_d, pow_a, ha, mul_zero]; simp [ih]; ring

/-- `EngelGroup` is torsion-free: if `g ^ n = 1` with `n ≠ 0`, then `g = 1`. -/
theorem eq_one_of_pow_eq_one {g : EngelGroup} {n : ℕ} (hn : n ≠ 0) (h : g ^ n = 1) : g = 1 := by
  have h0 {x : ℝ} (hx : (n : ℝ) * x = 0) : x = 0 :=
    (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hn)
  have ha : g.a = 0 := h0 (by simpa [pow_a] using congrArg a h)
  exact EngelGroup.ext ha (h0 (by simpa [pow_b] using congrArg b h))
    (h0 (by simpa [pow_c_of_a_zero ha] using congrArg c h))
    (h0 (by simpa [pow_d_of_a_zero ha] using congrArg d h))

/-- `EngelGroup` has no nontrivial elements of order two. -/
theorem eq_one_of_sq_eq_one {g : EngelGroup} (h : g ^ 2 = 1) : g = 1 :=
  eq_one_of_pow_eq_one two_ne_zero h

/-- For every central subgroup `N ≤ Subgroup.center EngelGroup` and every `n ≠ 0`, any element
`q : EngelGroup ⧸ N` with `q ^ n = 1` lies in the center of `EngelGroup ⧸ N`. -/
theorem pow_eq_one_mem_center_of_le_center {N : Subgroup EngelGroup}
    (hN : N ≤ Subgroup.center EngelGroup) [N.Normal] {n : ℕ} (hn : n ≠ 0)
    {q : EngelGroup ⧸ N} (hq : q ^ n = 1) : q ∈ Subgroup.center (EngelGroup ⧸ N) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hgn : g ^ n ∈ N := by rw [← QuotientGroup.eq_one_iff]; simpa [QuotientGroup.mk_pow] using hq
  obtain ⟨hca, hcb, hcc⟩ := (mem_center_iff (g ^ n)).mp (hN hgn)
  have h0 {x : ℝ} (hx : (n : ℝ) * x = 0) : x = 0 :=
    (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hn)
  have ha : g.a = 0 := h0 (by rwa [pow_a] at hca)
  have hg : g ∈ Subgroup.center EngelGroup :=
    (mem_center_iff g).mpr ⟨ha, h0 (by rwa [pow_b] at hcb), h0 (by rwa [pow_c_of_a_zero ha] at hcc)⟩
  rw [Subgroup.mem_center_iff]; intro y; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp hg h]

/-- For every central subgroup `N ≤ Subgroup.center EngelGroup`, every element `q : EngelGroup ⧸ N`
satisfying `q ^ 2 = 1` lies in the center of `EngelGroup ⧸ N`. -/
theorem orderTwo_mem_center_of_le_center {N : Subgroup EngelGroup}
    (hN : N ≤ Subgroup.center EngelGroup) [N.Normal] {q : EngelGroup ⧸ N} (hq : q ^ 2 = 1) :
    q ∈ Subgroup.center (EngelGroup ⧸ N) :=
  pow_eq_one_mem_center_of_le_center hN two_ne_zero hq

/-! #### Discrete Central Lattices, Two-Sheeted Coverings, and Scaling Isomorphisms -/

/-- The central lattice `N_t = {⟨0, 0, 0, k * t⟩ : k ∈ ℤ}` generated by `centralElem t`. -/
def centralLattice (t : ℝ) : Subgroup EngelGroup := Subgroup.zpowers (centralElem t)

theorem centralLattice_def (t : ℝ) : centralLattice t = Subgroup.zpowers (centralElem t) := rfl

@[simp] theorem mem_centralLattice_iff (t : ℝ) (g : EngelGroup) :
    g ∈ centralLattice t ↔ ∃ k : ℤ, g = centralElem (k * t) := by
  simp only [centralLattice, Subgroup.mem_zpowers_iff, centralElem_zpow, eq_comm]

/-- Every central lattice is contained in the center of `EngelGroup`. -/
theorem centralLattice_le_center (t : ℝ) : centralLattice t ≤ Subgroup.center EngelGroup := by
  intro _ hg; obtain ⟨_, rfl⟩ := (mem_centralLattice_iff t _).mp hg; exact centralElem_mem_center _

/-- Every central lattice is a normal subgroup of `EngelGroup`. -/
instance instNormalCentralLattice (t : ℝ) : (centralLattice t).Normal where
  conj_mem _ hn g := by
    rwa [Subgroup.mem_center_iff.mp (centralLattice_le_center t hn) g, mul_inv_cancel_right]

/-- For `t ≠ 0`, the central lattice `centralLattice t` is discrete in `EngelGroup`. -/
theorem discreteTopology_centralLattice {t : ℝ} (ht : t ≠ 0) :
    DiscreteTopology (centralLattice t) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨g, hg⟩; obtain ⟨k, rfl⟩ := (mem_centralLattice_iff t g).mp hg
  have hcont : Continuous (fun x : EngelGroup ↦ x.d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp homeomorphEuclidean.continuous
  have hopen : IsOpen {x : EngelGroup | |x.d - k * t| < |t|} := by
    simpa only [Set.preimage, Metric.mem_ball, Real.dist_eq] using
      (Metric.isOpen_ball (x := k * t) (ε := |t|)).preimage hcont
  rw [isOpen_induced_iff]; refine ⟨_, hopen, ?_⟩; ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
  refine ⟨fun hlt ↦ ?_, fun h ↦ by subst h; simp [abs_pos.mpr ht]⟩
  obtain ⟨m, rfl⟩ := (mem_centralLattice_iff t x).mp hx
  have hdiff : |(m - k : ℤ) * t| < |t| := by
    simpa only [centralElem_d, Int.cast_sub, sub_mul] using hlt
  rw [abs_mul] at hdiff
  have hmk : |m - k| < 1 := by
    exact_mod_cast (mul_lt_iff_lt_one_left (abs_pos.mpr ht)).mp hdiff
  rw [sub_eq_zero.mp (Int.abs_lt_one_iff.mp hmk)]

/-- Typeclass witness for discreteness of `centralLattice t` when `t ≠ 0`. -/
instance instDiscreteTopologyCentralLattice (t : ℝ) [Fact (t ≠ 0)] :
    DiscreteTopology (centralLattice t) := discreteTopology_centralLattice Fact.out

/-- The double-period lattice `centralLattice (2 * t)` is contained in `centralLattice t`. -/
theorem centralLattice_two_mul_le (t : ℝ) : centralLattice (2 * t) ≤ centralLattice t := by
  intro _ hg; obtain ⟨k, rfl⟩ := (mem_centralLattice_iff (2 * t) _).mp hg
  exact (mem_centralLattice_iff t _).mpr ⟨2 * k, by congr 1; push_cast; ring⟩

/-- Quotient homomorphism `EngelGroup ⧸ centralLattice (2 * t) →* EngelGroup ⧸ centralLattice t`. -/
def doubleCoverHom (t : ℝ) :
    EngelGroup ⧸ centralLattice (2 * t) →* EngelGroup ⧸ centralLattice t :=
  QuotientGroup.map (centralLattice (2 * t)) (centralLattice t) (MonoidHom.id EngelGroup)
    (by simpa using centralLattice_two_mul_le t)

theorem doubleCoverHom_def (t : ℝ) : doubleCoverHom t = QuotientGroup.map (centralLattice (2 * t))
    (centralLattice t) (MonoidHom.id EngelGroup) (by simpa using centralLattice_two_mul_le t) := rfl

@[simp] theorem doubleCoverHom_mk (t : ℝ) (g : EngelGroup) :
    doubleCoverHom t (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

/-- The double cover homomorphism is surjective. -/
theorem doubleCoverHom_surjective (t : ℝ) : Function.Surjective (doubleCoverHom t) := fun y ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨QuotientGroup.mk g, rfl⟩

/-- The nontrivial central involution in the kernel of `doubleCoverHom t`. -/
def doubleCoverInvolution (t : ℝ) : EngelGroup ⧸ centralLattice (2 * t) :=
  QuotientGroup.mk (centralElem t)

theorem doubleCoverInvolution_def (t : ℝ) :
    doubleCoverInvolution t = QuotientGroup.mk (centralElem t) := rfl

/-- The central involution `doubleCoverInvolution t` is nontrivial whenever `t ≠ 0`. -/
theorem doubleCoverInvolution_ne_one {t : ℝ} (ht : t ≠ 0) : doubleCoverInvolution t ≠ 1 := by
  intro h; rw [doubleCoverInvolution, QuotientGroup.eq_one_iff, mem_centralLattice_iff] at h
  obtain ⟨k, hk⟩ := h; have hd : t = k * (2 * t) := congrArg d hk
  have h2 : (1 : ℤ) = 2 * k := by
    exact_mod_cast mul_right_cancel₀ ht (show 1 * t = (2 * k) * t by linarith)
  omega

/-- The central involution `doubleCoverInvolution t` squares to `1`. -/
@[simp] theorem doubleCoverInvolution_sq (t : ℝ) : doubleCoverInvolution t ^ 2 = 1 := by
  rw [doubleCoverInvolution, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    mem_centralLattice_iff]; exact ⟨1, by simp⟩

/-- The central involution `doubleCoverInvolution t` lies in the center of the quotient. -/
theorem doubleCoverInvolution_mem_center (t : ℝ) :
    doubleCoverInvolution t ∈ Subgroup.center (EngelGroup ⧸ centralLattice (2 * t)) :=
  orderTwo_mem_center_of_le_center (centralLattice_le_center (2 * t)) (doubleCoverInvolution_sq t)

/-- The kernel of `doubleCoverHom t` consists precisely of `1` and `doubleCoverInvolution t`. -/
theorem mem_ker_doubleCoverHom_iff (t : ℝ) (q : EngelGroup ⧸ centralLattice (2 * t)) :
    q ∈ (doubleCoverHom t).ker ↔ q = 1 ∨ q = doubleCoverInvolution t := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker, doubleCoverHom_mk, QuotientGroup.eq_one_iff, mem_centralLattice_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hk; rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [QuotientGroup.eq_one_iff, mem_centralLattice_iff]
      exact ⟨m, by congr 1; push_cast; ring⟩
    · right; rw [doubleCoverInvolution, QuotientGroup.eq, mem_centralLattice_iff]
      exact ⟨-m, by rw [← centralElem_neg, ← centralElem_add]; congr 1; push_cast; ring⟩
  · rcases h with h1 | h2
    · rw [QuotientGroup.eq_one_iff, mem_centralLattice_iff] at h1
      obtain ⟨m, rfl⟩ := h1; exact ⟨2 * m, by congr 1; push_cast; ring⟩
    · rw [doubleCoverInvolution, QuotientGroup.eq, mem_centralLattice_iff] at h2
      obtain ⟨m, hm⟩ := h2
      rw [eq_mul_inv_of_mul_eq (inv_mul_eq_iff_eq_mul.mp hm).symm, ← centralElem_neg,
        ← centralElem_add]; exact ⟨1 - 2 * m, by congr 1; push_cast; ring⟩

/-- The kernel of `doubleCoverHom t` is generated by `doubleCoverInvolution t`. -/
theorem ker_doubleCoverHom (t : ℝ) :
    (doubleCoverHom t).ker = Subgroup.zpowers (doubleCoverInvolution t) := by
  ext q; rw [mem_ker_doubleCoverHom_iff, mem_zpowers_of_sq_eq_one_iff (doubleCoverInvolution_sq t)]

/-- For `t ≠ 0`, the kernel of `doubleCoverHom t` has cardinality `2`. -/
theorem card_ker_doubleCoverHom {t : ℝ} (ht : t ≠ 0) : Nat.card (doubleCoverHom t).ker = 2 :=
  natCard_subgroup_eq_two (doubleCoverHom t).ker (doubleCoverInvolution_ne_one ht)
    (mem_ker_doubleCoverHom_iff t)

/-- For `t ≠ 0`, `doubleCoverHom t` is a smooth Lie group homomorphism. -/
theorem contMDiff_doubleCoverHom {t : ℝ} (ht : t ≠ 0) {n : ℕ∞ω} :
    let _ := discreteTopology_centralLattice ht
    let _ := discreteTopology_centralLattice (mul_ne_zero two_ne_zero ht)
    ContMDiff I4 I4 n (doubleCoverHom t) := by
  let _ := discreteTopology_centralLattice ht
  let _ := discreteTopology_centralLattice (mul_ne_zero two_ne_zero ht)
  rw [Subgroup.contMDiff_quotient_iff (N := centralLattice (2 * t)) (I := I4) (n := n) le_rfl]
  exact (Subgroup.isLocalDiffeomorph_quotientMk (centralLattice t) (I := I4) (n := n)).contMDiff

/-- For `t ≠ 0`, `doubleCoverHom t` is a connected two-sheeted covering map. -/
theorem isCoveringMap_doubleCoverHom {t : ℝ} (ht : t ≠ 0) : IsCoveringMap (doubleCoverHom t) := by
  let _ := discreteTopology_centralLattice ht
  let _ := discreteTopology_centralLattice (mul_ne_zero two_ne_zero ht)
  have hq : Topology.IsQuotientMap (doubleCoverHom t) :=
    ((centralLattice (2 * t)).isQuotientCoveringMap (SetLike.isDiscrete_iff_discreteTopology.mpr
      inferInstance)).toIsQuotientMap.of_comp_isQuotientMap
      ((centralLattice t).isQuotientCoveringMap (SetLike.isDiscrete_iff_discreteTopology.mpr
        inferInstance)).toIsQuotientMap
  have _ : T1Space (EngelGroup ⧸ centralLattice (2 * t)) :=
    QuotientGroup.t1Space_iff.mpr (centralLattice (2 * t)).isClosed_of_discreteTopology
  have hfin : ((doubleCoverHom t).ker : Set (EngelGroup ⧸ centralLattice (2 * t))).Finite := by
    rw [show ((doubleCoverHom t).ker : Set (EngelGroup ⧸ centralLattice (2 * t))) =
      {1, doubleCoverInvolution t} from Set.ext (mem_ker_doubleCoverHom_iff t)]
    exact Set.toFinite _
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hfin.isDiscrete).isCoveringMap

/-- Scaling group automorphism `(a, b, c, d) ↦ (a, t b, t c, t d)` of `EngelGroup` (`t ≠ 0`). -/
def scaleEquiv (t : ℝ) (ht : t ≠ 0) : EngelGroup ≃* EngelGroup where
  toFun g := ⟨g.a, t * g.b, t * g.c, t * g.d⟩
  invFun g := ⟨g.a, t⁻¹ * g.b, t⁻¹ * g.c, t⁻¹ * g.d⟩
  left_inv g := by ext <;> simp [ht]
  right_inv g := by ext <;> simp [ht]
  map_mul' g h := by ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> ring

@[simp] theorem scaleEquiv_apply (t : ℝ) (ht : t ≠ 0) (g : EngelGroup) :
    scaleEquiv t ht g = ⟨g.a, t * g.b, t * g.c, t * g.d⟩ := rfl

@[simp] theorem scaleEquiv_symm_apply (t : ℝ) (ht : t ≠ 0) (g : EngelGroup) :
    (scaleEquiv t ht).symm g = ⟨g.a, t⁻¹ * g.b, t⁻¹ * g.c, t⁻¹ * g.d⟩ := rfl

/-- The scaling automorphism carries `centralLattice 1` onto `centralLattice t`. -/
theorem scaleEquiv_map_centralLattice (t : ℝ) (ht : t ≠ 0) :
    (centralLattice 1).map (scaleEquiv t ht).toMonoidHom = centralLattice t := by
  ext g; simp only [Subgroup.mem_map, mem_centralLattice_iff, MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, by subst h; ext <;> simp [mul_comm]⟩,
    fun ⟨k, h⟩ ↦ ⟨centralElem (k * 1), ⟨k, rfl⟩, by subst h; ext <;> simp [mul_comm]⟩⟩

/-- The scaling automorphism `scaleEquiv t ht` is `C^n` for every `n : ℕ∞ω`. -/
theorem contMDiff_scaleEquiv (t : ℝ) (ht : t ≠ 0) (n : ℕ∞ω) :
    ContMDiff I4 I4 n (scaleEquiv t ht) :=
  contMDiff_engel_mk (contMDiff_coord_engel 0) (contMDiff_const.mul (contMDiff_coord_engel 1))
    (contMDiff_const.mul (contMDiff_coord_engel 2)) (contMDiff_const.mul (contMDiff_coord_engel 3))

/-- The scaling automorphism `scaleEquiv t ht` as a `C^n` diffeomorphism of `EngelGroup`. -/
def scaleDiffeomorph (t : ℝ) (ht : t ≠ 0) (n : ℕ∞ω) : EngelGroup ≃ₘ^n⟮I4, I4⟯ EngelGroup where
  toEquiv := (scaleEquiv t ht).toEquiv
  contMDiff_toFun := contMDiff_scaleEquiv t ht n
  contMDiff_invFun := contMDiff_scaleEquiv t⁻¹ (inv_ne_zero ht) n

@[simp] theorem coe_scaleDiffeomorph (t : ℝ) (ht : t ≠ 0) (n : ℕ∞ω) :
    ⇑(scaleDiffeomorph t ht n) = scaleEquiv t ht := rfl

@[simp] theorem coe_scaleDiffeomorph_symm (t : ℝ) (ht : t ≠ 0) (n : ℕ∞ω) :
    ⇑(scaleDiffeomorph t ht n).symm = (scaleEquiv t ht).symm := rfl

/-! #### Left-Invariant Vector Fields and the `A_{4,1}` Lie Algebra -/

/-- Identification of `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) g` with `ℝ⁴`. -/
def tangentEuc {g : EngelGroup} (v : TangentSpace I4 g) : E4 := v

/-- Basis vector `E₁ = (0, 0, 0, 1)` of the `A_{4,1}` frame on `EngelGroup`. -/
def basisE1 : GroupLieAlgebra I4 EngelGroup := WithLp.toLp 2 ![0, 0, 0, 1]

/-- Basis vector `E₂ = (0, 0, 1, 0)` of the `A_{4,1}` frame on `EngelGroup`. -/
def basisE2 : GroupLieAlgebra I4 EngelGroup := WithLp.toLp 2 ![0, 0, 1, 0]

/-- Basis vector `E₃ = (0, 1, 0, 0)` of the `A_{4,1}` frame on `EngelGroup`. -/
def basisE3 : GroupLieAlgebra I4 EngelGroup := WithLp.toLp 2 ![0, 1, 0, 0]

/-- Basis vector `E₄ = (-1, 0, 0, 0)` of the `A_{4,1}` frame on `EngelGroup`. -/
def basisE4 : GroupLieAlgebra I4 EngelGroup := WithLp.toLp 2 ![-1, 0, 0, 0]

private theorem tangent_ext {g : EngelGroup} {x y : TangentSpace I4 g}
    (h : ∀ i : Fin 4, tangentEuc x i = tangentEuc y i) : x = y := PiLp.ext h

/-- Explicit coordinate formula for the left-invariant vector field `mulInvariantVectorField v`. -/
theorem mulInvariantVectorField_apply (v : GroupLieAlgebra I4 EngelGroup) (g : EngelGroup) :
    mulInvariantVectorField (I := I4) v g =
      WithLp.toLp 2 ![tangentEuc v 0, tangentEuc v 1, tangentEuc v 2 + g.a * tangentEuc v 1,
        tangentEuc v 3 + g.a * tangentEuc v 2 + (1 / 2 : ℝ) * g.a ^ 2 * tangentEuc v 1] := by
  let Llin : E4 →ₗ[ℝ] E4 :=
    { toFun x := WithLp.toLp 2 ![x 0, x 1, x 2 + g.a * x 1,
        x 3 + g.a * x 2 + (1 / 2 : ℝ) * g.a ^ 2 * x 1]
      map_add' x y := by ext i; fin_cases i <;> simp <;> ring
      map_smul' r x := by ext i; fin_cases i <;> simp <;> ring }
  let L := Llin.toContinuousLinearMap
  have hmul : HasMFDerivAt I4 I4 (g * ·) (1 : EngelGroup) L := by
    refine ⟨(contMDiff_mul_left (I := I4) (n := ∞) (a := g)).continuous.continuousAt, ?_⟩
    have hfun : writtenInExtChartAt I4 I4 (1 : EngelGroup) (g * ·) =
        fun x ↦ homeomorphEuclidean g + L x := by
      ext x i; fin_cases i <;> simp [writtenInExtChartAt, L, Llin] <;> ring
    have hf := (L.hasFDerivAt (x := extChartAt I4 (1 : EngelGroup) 1)).const_add
      (homeomorphEuclidean g)
    rw [← hfun] at hf; exact hf.hasFDerivWithinAt
  rw [mulInvariantVectorField, hmul.mfderiv]; rfl

private theorem miv_ext (v : GroupLieAlgebra I4 EngelGroup) (g : EngelGroup) (w : E4)
    (h : ∀ i : Fin 4, tangentEuc (mulInvariantVectorField (I := I4) v g) i = w i) :
    mulInvariantVectorField (I := I4) v g = w := PiLp.ext h

@[simp] theorem mulInvariantVectorField_basisE1 (g : EngelGroup) :
    mulInvariantVectorField (I := I4) basisE1 g = WithLp.toLp 2 ![0, 0, 0, 1] := miv_ext _ _ _
  fun i ↦ by
    rw [tangentEuc, mulInvariantVectorField_apply]; fin_cases i <;> simp [basisE1, tangentEuc]

@[simp] theorem mulInvariantVectorField_basisE2 (g : EngelGroup) :
    mulInvariantVectorField (I := I4) basisE2 g = WithLp.toLp 2 ![0, 0, 1, g.a] := miv_ext _ _ _
  fun i ↦ by
    rw [tangentEuc, mulInvariantVectorField_apply]; fin_cases i <;> simp [basisE2, tangentEuc]

@[simp] theorem mulInvariantVectorField_basisE3 (g : EngelGroup) :
    mulInvariantVectorField (I := I4) basisE3 g =
      WithLp.toLp 2 ![0, 1, g.a, (1 / 2 : ℝ) * g.a ^ 2] := miv_ext _ _ _
  fun i ↦ by
    rw [tangentEuc, mulInvariantVectorField_apply]; fin_cases i <;> simp [basisE3, tangentEuc]

@[simp] theorem mulInvariantVectorField_basisE4 (g : EngelGroup) :
    mulInvariantVectorField (I := I4) basisE4 g = WithLp.toLp 2 ![-1, 0, 0, 0] := miv_ext _ _ _
  fun i ↦ by
    rw [tangentEuc, mulInvariantVectorField_apply]; fin_cases i <;> simp [basisE4, tangentEuc]

private theorem bracket_eq_lieBracket (v w : GroupLieAlgebra I4 EngelGroup) :
    tangentEuc ⁅v, w⁆ = VectorField.lieBracket ℝ
      (fun x : E4 ↦ tangentEuc (mulInvariantVectorField (I := I4) v (homeomorphEuclidean.symm x)))
      (fun x : E4 ↦ tangentEuc (mulInvariantVectorField (I := I4) w (homeomorphEuclidean.symm x)))
      (homeomorphEuclidean (1 : EngelGroup)) := by
  have hbr : ⁅v, w⁆ = VectorField.mlieBracketWithin I4 (mulInvariantVectorField v)
      (mulInvariantVectorField w) Set.univ (1 : EngelGroup) := by
    rw [VectorField.mlieBracketWithin_univ]; rfl
  rw [tangentEuc, hbr, VectorField.mlieBracketWithin_apply]
  have hmf : mfderiv I4 I4 (extChartAt I4 (1 : EngelGroup)) (1 : EngelGroup) =
      ContinuousLinearMap.id ℝ E4 := (hasMFDerivAt_pullback_fwd I4 homeomorphEuclidean 1).mfderiv
  have hmfsymm (x : E4) : mfderivWithin I4 I4 (extChartAt I4 (1 : EngelGroup)).symm Set.univ x =
      ContinuousLinearMap.id ℝ E4 := by
    rw [mfderivWithin_univ]
    have hfun : (⇑(extChartAt I4 (1 : EngelGroup)).symm : E4 → EngelGroup) =
        homeomorphEuclidean.symm := rfl
    have h := (hasMFDerivAt_pullback_symm I4 homeomorphEuclidean
      (homeomorphEuclidean.symm x)).mfderiv
    rw [hfun]; rwa [Homeomorph.apply_symm_apply] at h
  have hmp (u : GroupLieAlgebra I4 EngelGroup) : VectorField.mpullbackWithin I4 I4
      (extChartAt I4 (1 : EngelGroup)).symm (mulInvariantVectorField u) Set.univ =
      fun x ↦ tangentEuc (mulInvariantVectorField u (homeomorphEuclidean.symm x)) := by
    funext x; rw [VectorField.mpullbackWithin_apply]
    have hinv : (mfderivWithin I4 I4 (extChartAt I4 (1 : EngelGroup)).symm Set.univ x).inverse =
        ContinuousLinearMap.id ℝ E4 :=
      ContinuousLinearMap.inverse_eq (by rw [hmfsymm x]; rfl) (by rw [hmfsymm x]; rfl)
    rw [hinv]; rfl
  have hinv1 (y : E4) :
      (mfderiv I4 I4 (extChartAt I4 (1 : EngelGroup)) (1 : EngelGroup)).inverse y = y :=
    congrArg (fun L ↦ L y) <| ContinuousLinearMap.inverse_eq (g := ContinuousLinearMap.id ℝ E4)
      (by rw [hmf]; rfl) (by rw [hmf]; rfl)
  simp only [Set.preimage_univ, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ,
    VectorField.lieBracketWithin_univ, hmp]
  exact hinv1 _

/-- Explicit Lie bracket formula in `GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) EngelGroup`. -/
theorem bracket_apply (v w : GroupLieAlgebra I4 EngelGroup) :
    ⁅v, w⁆ = WithLp.toLp 2 ![0, 0,
      tangentEuc v 0 * tangentEuc w 1 - tangentEuc w 0 * tangentEuc v 1,
      tangentEuc v 0 * tangentEuc w 2 - tangentEuc w 0 * tangentEuc v 2] := by
  change tangentEuc ⁅v, w⁆ = _
  rw [bracket_eq_lieBracket, VectorField.lieBracket_eq]; dsimp only
  let x0 : E4 := homeomorphEuclidean (1 : EngelGroup)
  let Dlin (u : GroupLieAlgebra I4 EngelGroup) : E4 →ₗ[ℝ] E4 :=
    { toFun dx := WithLp.toLp 2 ![0, 0, tangentEuc u 1 * dx 0, tangentEuc u 2 * dx 0]
      map_add' x y := by ext i; fin_cases i <;> simp <;> ring
      map_smul' r x := by ext i; fin_cases i <;> simp <;> ring }
  let D (u : GroupLieAlgebra I4 EngelGroup) := (Dlin u).toContinuousLinearMap
  have hderiv (u : GroupLieAlgebra I4 EngelGroup) : HasFDerivAt (fun x : E4 ↦ tangentEuc
      (mulInvariantVectorField (I := I4) u (homeomorphEuclidean.symm x))) (D u) x0 := by
    have hfun : (fun x : E4 ↦ tangentEuc (mulInvariantVectorField (I := I4) u
        (homeomorphEuclidean.symm x))) = (fun x ↦ tangentEuc u + D u x) + fun x ↦
          ((1 / 2 : ℝ) * (x 0 * x 0) * tangentEuc u 1) • (WithLp.toLp 2 ![0, 0, 0, 1] : E4) := by
      ext x i; rw [tangentEuc, mulInvariantVectorField_apply]
      fin_cases i <;> simp [D, Dlin, sq] <;> ring
    rw [hfun]
    have hp : HasFDerivAt (fun x : E4 ↦ x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
    have hsq : HasFDerivAt (fun x : E4 ↦ (1 / 2 : ℝ) * (x 0 * x 0) * tangentEuc u 1)
        (0 : E4 →L[ℝ] ℝ) x0 := by
      have h0 : x0 0 = 0 := rfl
      simpa [h0] using ((hp.mul hp).const_mul (1 / 2 : ℝ)).mul_const (tangentEuc u 1)
    have h1 := ((D u).hasFDerivAt (x := x0)).const_add (tangentEuc u)
    have hzero : D u + (0 : E4 →L[ℝ] ℝ).smulRight (WithLp.toLp 2 ![0, 0, 0, 1] : E4) = D u := by
      ext; simp
    simpa only [hzero] using h1.add (hsq.smul_const (WithLp.toLp 2 ![0, 0, 0, 1] : E4))
  rw [(hderiv w).fderiv, (hderiv v).fderiv]
  have heval (u : GroupLieAlgebra I4 EngelGroup) : tangentEuc (mulInvariantVectorField (I := I4) u
      (homeomorphEuclidean.symm x0)) = tangentEuc u := by
    rw [Homeomorph.symm_apply_apply, tangentEuc, mulInvariantVectorField_apply]
    ext i; fin_cases i <;> simp [tangentEuc]
  rw [heval v, heval w]; ext i; fin_cases i <;> simp [D, Dlin] <;> ring

private theorem bracket_eq_zero_of {v w : GroupLieAlgebra I4 EngelGroup}
    (h1 : tangentEuc v 0 * tangentEuc w 1 = tangentEuc w 0 * tangentEuc v 1)
    (h2 : tangentEuc v 0 * tangentEuc w 2 = tangentEuc w 0 * tangentEuc v 2) : ⁅v, w⁆ = 0 :=
  tangent_ext fun i ↦ by
    rw [bracket_apply]
    fin_cases i
    · rfl
    · rfl
    · exact sub_eq_zero.mpr h1
    · exact sub_eq_zero.mpr h2

/-- `[E₂, E₄] = E₁` in the Engel Lie algebra `A_{4,1}`. -/
@[simp] theorem bracket_basisE2_basisE4 : ⁅basisE2, basisE4⁆ = basisE1 := tangent_ext fun i ↦ by
  rw [bracket_apply]; fin_cases i <;> simp [basisE1, basisE2, basisE4, tangentEuc]

/-- `[E₃, E₄] = E₂` in the Engel Lie algebra `A_{4,1}`. -/
@[simp] theorem bracket_basisE3_basisE4 : ⁅basisE3, basisE4⁆ = basisE2 := tangent_ext fun i ↦ by
  rw [bracket_apply]; fin_cases i <;> simp [basisE2, basisE3, basisE4, tangentEuc]

@[simp] theorem bracket_basisE1_basisE2 : ⁅basisE1, basisE2⁆ = 0 := bracket_eq_zero_of
  (by simp [basisE1, basisE2, tangentEuc]) (by simp [basisE1, basisE2, tangentEuc])

@[simp] theorem bracket_basisE1_basisE3 : ⁅basisE1, basisE3⁆ = 0 := bracket_eq_zero_of
  (by simp [basisE1, basisE3, tangentEuc]) (by simp [basisE1, basisE3, tangentEuc])

@[simp] theorem bracket_basisE1_basisE4 : ⁅basisE1, basisE4⁆ = 0 := bracket_eq_zero_of
  (by simp [basisE1, basisE4, tangentEuc]) (by simp [basisE1, basisE4, tangentEuc])

@[simp] theorem bracket_basisE2_basisE3 : ⁅basisE2, basisE3⁆ = 0 := bracket_eq_zero_of
  (by simp [basisE2, basisE3, tangentEuc]) (by simp [basisE2, basisE3, tangentEuc])

end EngelGroup

/-! ### Part 2: The Four-Dimensional Connected Solvable Oscillator Lie Group -/

/-- The four-dimensional connected solvable oscillator Lie group `OscillatorGroup` (`H₃ ⋊ S¹`),
with coordinates `(u₁, u₂, z) ∈ ℝ³` and angle `θ ∈ AddCircle (2 * Real.pi)`. -/
@[ext] structure OscillatorGroup where
  /-- Horizontal Heisenberg coordinates `(u₁, u₂)` and central Heisenberg coordinate `z`. -/
  (u1 u2 z : ℝ)
  /-- Circle rotation angle `θ ∈ ℝ / 2πℤ`. -/
  θ : AddCircle (2 * Real.pi)

namespace OscillatorGroup
local notation "S1" => AddCircle (2 * Real.pi)

private theorem eq_add_int_mul_two_pi {x y : ℝ}
    (h : (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi))) x y) :
    ∃ k : ℤ, y = x + k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp h)
  have hk' : (k : ℝ) * (2 * Real.pi) = -x + y := by simpa [zsmul_eq_mul] using hk
  exact ⟨k, by linarith⟩

/-- Cosine descended to `AddCircle (2 * Real.pi)`. -/
def cosCircle (θ : S1) : ℝ := Quotient.liftOn' θ Real.cos fun _ _ h ↦ by
  obtain ⟨k, rfl⟩ := eq_add_int_mul_two_pi h; exact (Real.cos_add_int_mul_two_pi _ k).symm

/-- Sine descended to `AddCircle (2 * Real.pi)`. -/
def sinCircle (θ : S1) : ℝ := Quotient.liftOn' θ Real.sin fun _ _ h ↦ by
  obtain ⟨k, rfl⟩ := eq_add_int_mul_two_pi h; exact (Real.sin_add_int_mul_two_pi _ k).symm

@[simp] theorem cosCircle_coe (t : ℝ) : cosCircle (t : S1) = Real.cos t := rfl

@[simp] theorem sinCircle_coe (t : ℝ) : sinCircle (t : S1) = Real.sin t := rfl

@[simp] theorem cosCircle_zero : cosCircle 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero]; exact Real.cos_zero

@[simp] theorem sinCircle_zero : sinCircle 0 = 0 := by
  rw [← QuotientAddGroup.mk_zero]; exact Real.sin_zero

theorem cosCircle_add (θ φ : S1) :
    cosCircle (θ + φ) = cosCircle θ * cosCircle φ - sinCircle θ * sinCircle φ :=
  QuotientAddGroup.induction_on θ fun t ↦ QuotientAddGroup.induction_on φ fun s ↦ by
    rw [← QuotientAddGroup.mk_add]; exact Real.cos_add t s

theorem sinCircle_add (θ φ : S1) :
    sinCircle (θ + φ) = sinCircle θ * cosCircle φ + cosCircle θ * sinCircle φ :=
  QuotientAddGroup.induction_on θ fun t ↦ QuotientAddGroup.induction_on φ fun s ↦ by
    rw [← QuotientAddGroup.mk_add]; exact Real.sin_add t s

@[simp] theorem cosCircle_neg (θ : S1) : cosCircle (-θ) = cosCircle θ :=
  QuotientAddGroup.induction_on θ fun t ↦ by rw [← QuotientAddGroup.mk_neg]; exact Real.cos_neg t

@[simp] theorem sinCircle_neg (θ : S1) : sinCircle (-θ) = -sinCircle θ :=
  QuotientAddGroup.induction_on θ fun t ↦ by rw [← QuotientAddGroup.mk_neg]; exact Real.sin_neg t

theorem cosCircle_sq_add_sinCircle_sq (θ : S1) : cosCircle θ ^ 2 + sinCircle θ ^ 2 = 1 :=
  QuotientAddGroup.induction_on θ Real.cos_sq_add_sin_sq

/-- Smoothness of `cosCircle` for every regularity order `n : ℕ∞ω`. -/
theorem contMDiff_cosCircle {n : ℕ∞ω} : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n cosCircle := by
  rw [AddSubgroup.contMDiff_quotient_iff (N := AddSubgroup.zmultiples (2 * Real.pi))
    (I := 𝓘(ℝ)) (n := n) le_rfl]; exact Real.contDiff_cos.contMDiff

/-- Smoothness of `sinCircle` for every regularity order `n : ℕ∞ω`. -/
theorem contMDiff_sinCircle {n : ℕ∞ω} : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n sinCircle := by
  rw [AddSubgroup.contMDiff_quotient_iff (N := AddSubgroup.zmultiples (2 * Real.pi))
    (I := 𝓘(ℝ)) (n := n) le_rfl]; exact Real.contDiff_sin.contMDiff

/-- Multiplication on the oscillator group `H₃ ⋊ S¹`. -/
instance instMul : Mul OscillatorGroup where
  mul g h :=
    let c := cosCircle g.θ; let s := sinCircle g.θ
    let rv1 := c * h.u1 - s * h.u2; let rv2 := s * h.u1 + c * h.u2
    ⟨g.u1 + rv1, g.u2 + rv2, g.z + h.z + (1 / 2 : ℝ) * (g.u1 * rv2 - g.u2 * rv1), g.θ + h.θ⟩

/-- Identity element `(0, 0, 0, 0)` of `OscillatorGroup`. -/
instance instOne : One OscillatorGroup where one := ⟨0, 0, 0, 0⟩

/-- Inversion on `OscillatorGroup`. -/
instance instInv : Inv OscillatorGroup where
  inv g := ⟨-cosCircle g.θ * g.u1 - sinCircle g.θ * g.u2,
    sinCircle g.θ * g.u1 - cosCircle g.θ * g.u2, -g.z, -g.θ⟩

@[simp] theorem mul_u1 (g h : OscillatorGroup) :
    (g * h).u1 = g.u1 + cosCircle g.θ * h.u1 - sinCircle g.θ * h.u2 := by
  change g.u1 + (cosCircle g.θ * h.u1 - sinCircle g.θ * h.u2) = _; ring

@[simp] theorem mul_u2 (g h : OscillatorGroup) :
    (g * h).u2 = g.u2 + sinCircle g.θ * h.u1 + cosCircle g.θ * h.u2 := by
  change g.u2 + (sinCircle g.θ * h.u1 + cosCircle g.θ * h.u2) = _; ring

@[simp] theorem mul_z (g h : OscillatorGroup) :
    (g * h).z = g.z + h.z + (1 / 2 : ℝ) *
      (g.u1 * (sinCircle g.θ * h.u1 + cosCircle g.θ * h.u2) -
        g.u2 * (cosCircle g.θ * h.u1 - sinCircle g.θ * h.u2)) := rfl

@[simp] theorem mul_θ (g h : OscillatorGroup) : (g * h).θ = g.θ + h.θ := rfl

@[simp] theorem one_u1 : (1 : OscillatorGroup).u1 = 0 := rfl

@[simp] theorem one_u2 : (1 : OscillatorGroup).u2 = 0 := rfl

@[simp] theorem one_z : (1 : OscillatorGroup).z = 0 := rfl

@[simp] theorem one_θ : (1 : OscillatorGroup).θ = 0 := rfl

@[simp] theorem inv_u1 (g : OscillatorGroup) :
    g⁻¹.u1 = -cosCircle g.θ * g.u1 - sinCircle g.θ * g.u2 := rfl

@[simp] theorem inv_u2 (g : OscillatorGroup) :
    g⁻¹.u2 = sinCircle g.θ * g.u1 - cosCircle g.θ * g.u2 := rfl

@[simp] theorem inv_z (g : OscillatorGroup) : g⁻¹.z = -g.z := rfl

@[simp] theorem inv_θ (g : OscillatorGroup) : g⁻¹.θ = -g.θ := rfl

/-- The group structure on `OscillatorGroup`. -/
instance instGroup : Group OscillatorGroup where
  mul_assoc g h k := by
    have hcs := cosCircle_sq_add_sinCircle_sq g.θ
    ext
    · simp only [mul_u1, mul_u2, mul_θ, cosCircle_add, sinCircle_add]; ring
    · simp only [mul_u1, mul_u2, mul_θ, cosCircle_add, sinCircle_add]; ring
    · simp only [mul_u1, mul_u2, mul_z, mul_θ, cosCircle_add, sinCircle_add]
      linear_combination (1 / 2 : ℝ) * (h.u1 * (sinCircle h.θ * k.u1 + cosCircle h.θ * k.u2) -
        h.u2 * (cosCircle h.θ * k.u1 - sinCircle h.θ * k.u2)) * hcs
    · simp only [mul_θ, add_assoc]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  inv_mul_cancel g := by
    have hcs := cosCircle_sq_add_sinCircle_sq g.θ
    ext
    · simp only [mul_u1, inv_u1, inv_θ, one_u1, cosCircle_neg, sinCircle_neg]; ring
    · simp only [mul_u2, inv_u2, inv_θ, one_u2, cosCircle_neg, sinCircle_neg]; ring
    · simp only [mul_z, inv_u1, inv_u2, inv_z, inv_θ, one_z, cosCircle_neg, sinCircle_neg]
      linear_combination (1 / 2 : ℝ) * (g.u1 * g.u2 - g.u2 * g.u1) * hcs
    · simp

/-! #### Smooth Manifold and Lie Group Structure on `OscillatorGroup` -/

/-- Coordinate equivalence `OscillatorGroup ≃ ℝ × ℝ × ℝ × AddCircle (2 * Real.pi)`. -/
def equivProd : OscillatorGroup ≃ ℝ × ℝ × ℝ × S1 where
  toFun g := (g.u1, g.u2, g.z, g.θ); invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Product topology on `OscillatorGroup`. -/
instance instTopologicalSpace : TopologicalSpace OscillatorGroup := equivProd.topologicalSpace

/-- Coordinate homeomorphism `OscillatorGroup ≃ₜ ℝ × ℝ × ℝ × AddCircle (2 * Real.pi)`. -/
def homeomorphProd : OscillatorGroup ≃ₜ ℝ × ℝ × ℝ × S1 := equivProd.homeomorph

@[simp] theorem homeomorphProd_apply (g : OscillatorGroup) :
    homeomorphProd g = (g.u1, g.u2, g.z, g.θ) := rfl

@[simp] theorem homeomorphProd_symm_apply (p : ℝ × ℝ × ℝ × S1) :
    homeomorphProd.symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- `OscillatorGroup` is Hausdorff. -/
instance instT2Space : T2Space OscillatorGroup := homeomorphProd.symm.t2Space

/-- `OscillatorGroup` is connected. -/
instance instConnectedSpace : ConnectedSpace OscillatorGroup :=
  homeomorphProd.symm.surjective.connectedSpace homeomorphProd.symm.continuous

/-- Four-dimensional product model with corners for `OscillatorGroup`. -/
abbrev modelWithCorners :
    ModelWithCorners ℝ (ℝ × ℝ × ℝ × ℝ) (ModelProd ℝ (ModelProd ℝ (ModelProd ℝ ℝ))) :=
  𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))

/-- Smooth atlas on `OscillatorGroup`, pulled back from `ℝ × ℝ × ℝ × AddCircle (2 * Real.pi)`. -/
instance instChartedSpace :
    ChartedSpace (ModelProd ℝ (ModelProd ℝ (ModelProd ℝ ℝ))) OscillatorGroup :=
  homeomorphProd.pullbackChartedSpace

/-- `OscillatorGroup` is a smooth (and analytic) four-dimensional manifold. -/
instance instIsManifold {n : ℕ∞ω} : IsManifold modelWithCorners n OscillatorGroup :=
  homeomorphProd.pullback_isManifold modelWithCorners n

/-- Coordinate diffeomorphism `OscillatorGroup ≃ₘ^n ℝ × ℝ × ℝ × AddCircle (2 * Real.pi)`. -/
def diffeomorphProd (n : ℕ∞ω) :
    OscillatorGroup ≃ₘ^n⟮modelWithCorners, modelWithCorners⟯ (ℝ × ℝ × ℝ × S1) :=
  homeomorphProd.pullbackDiffeomorph modelWithCorners n

@[simp] theorem coe_diffeomorphProd (n : ℕ∞ω) : ⇑(diffeomorphProd n) = homeomorphProd :=
  homeomorphProd.coe_pullbackDiffeomorph modelWithCorners n

@[simp] theorem coe_diffeomorphProd_symm (n : ℕ∞ω) :
    ⇑(diffeomorphProd n).symm = homeomorphProd.symm :=
  homeomorphProd.coe_pullbackDiffeomorph_symm modelWithCorners n

/-- `OscillatorGroup` is a `C^n` Lie group for every regularity order `n : ℕ∞ω`. -/
instance instLieGroup {n : ℕ∞ω} : LieGroup modelWithCorners n OscillatorGroup := by
  let φ := diffeomorphProd n; let I4 := modelWithCorners
  have hu1 : ContMDiff I4 𝓘(ℝ) n u1 := by
    simpa [φ, Function.comp_def] using contMDiff_fst.comp φ.contMDiff
  have hu2 : ContMDiff I4 𝓘(ℝ) n u2 := by
    simpa [φ, Function.comp_def] using (contMDiff_fst.comp contMDiff_snd).comp φ.contMDiff
  have hz : ContMDiff I4 𝓘(ℝ) n z := by
    simpa [φ, Function.comp_def] using
      (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).comp φ.contMDiff
  have hθ : ContMDiff I4 𝓘(ℝ) n θ := by
    simpa [φ, Function.comp_def] using
      (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)).comp φ.contMDiff
  have hcos := contMDiff_cosCircle.comp hθ; have hsin := contMDiff_sinCircle.comp hθ
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have hfst : ContMDiff (I4.prod I4) I4 n (Prod.fst : OscillatorGroup × OscillatorGroup → _) :=
      contMDiff_fst
    have hsnd : ContMDiff (I4.prod I4) I4 n (Prod.snd : OscillatorGroup × OscillatorGroup → _) :=
      contMDiff_snd
    have gu1 := hu1.comp hfst; have gu2 := hu2.comp hfst
    have gz := hz.comp hfst; have gθ := hθ.comp hfst
    have gc := hcos.comp hfst; have gs := hsin.comp hfst
    have hu1' := hu1.comp hsnd; have hu2' := hu2.comp hsnd
    have hz' := hz.comp hsnd; have hθ' := hθ.comp hsnd
    have hrv1 := (gc.mul hu1').sub (gs.mul hu2'); have hrv2 := (gs.mul hu1').add (gc.mul hu2')
    have hmul := φ.symm.contMDiff.comp <| (gu1.add hrv1).prodMk <| (gu2.add hrv2).prodMk <|
      ((gz.add hz').add ((contMDiff_const (c := (1 / 2 : ℝ))).mul
        ((gu1.mul hrv2).sub (gu2.mul hrv1)))).prodMk (gθ.add hθ')
    convert hmul using 1; ext p <;> simp [φ, mul_u1, mul_u2, mul_z, add_sub_assoc, add_assoc]
  · have hinv := φ.symm.contMDiff.comp <| ((hcos.neg.mul hu1).sub (hsin.mul hu2)).prodMk <|
      ((hsin.mul hu1).sub (hcos.mul hu2)).prodMk (hz.neg.prodMk hθ.neg)
    convert hinv using 1; ext g <;> simp [φ]

/-- `OscillatorGroup` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup OscillatorGroup :=
  topologicalGroup_of_lieGroup modelWithCorners ∞

/-! #### The Non-Central Involution, Quotient Manifold, and Adjoint Action -/

/-- The non-central order-two element `(0, 0, 0, π)` of `OscillatorGroup`. -/
def involutionElem : OscillatorGroup := ⟨0, 0, 0, (Real.pi : S1)⟩

theorem involutionElem_def : involutionElem = ⟨0, 0, 0, (Real.pi : S1)⟩ := rfl

@[simp] theorem involutionElem_u1 : involutionElem.u1 = 0 := rfl

@[simp] theorem involutionElem_u2 : involutionElem.u2 = 0 := rfl

@[simp] theorem involutionElem_z : involutionElem.z = 0 := rfl

@[simp] theorem involutionElem_θ : involutionElem.θ = (Real.pi : S1) := rfl

/-- `involutionElem` is not the identity. -/
theorem involutionElem_ne_one : involutionElem ≠ 1 := by
  intro h; have hθ : (Real.pi : S1) = 0 := congrArg OscillatorGroup.θ h
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hθ
  obtain ⟨k, hk⟩ := hθ
  have hk' : (k : ℝ) * (2 * Real.pi) = Real.pi := by simpa [zsmul_eq_mul] using hk
  have h2 : (2 * k : ℤ) = 1 := by
    have hr : ((2 * k : ℤ) : ℝ) = (1 : ℤ) :=
      mul_right_cancel₀ Real.pi_ne_zero (by push_cast; linarith)
    exact_mod_cast hr
  omega

/-- `involutionElem` has order two. -/
@[simp] theorem involutionElem_sq : involutionElem ^ 2 = 1 := by
  rw [sq]; ext
  · simp [involutionElem]
  · simp [involutionElem]
  · simp [involutionElem]
  · simp only [mul_θ, involutionElem_θ, one_θ, ← QuotientAddGroup.mk_add, ← two_mul]
    rw [QuotientAddGroup.eq_zero_iff]; exact AddSubgroup.mem_zmultiples (2 * Real.pi)

@[simp] theorem involutionElem_inv : involutionElem⁻¹ = involutionElem :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using involutionElem_sq)

/-- Conjugation by `involutionElem` negates `(u₁, u₂)` and fixes `(z, θ)`. -/
theorem conj_involutionElem (g : OscillatorGroup) :
    involutionElem * g * involutionElem⁻¹ = ⟨-g.u1, -g.u2, g.z, g.θ⟩ := by
  rw [involutionElem_inv]
  have hadd : (Real.pi : S1) + (Real.pi : S1) = 0 := by
    simpa [sq] using congrArg OscillatorGroup.θ involutionElem_sq
  ext
  · simp [involutionElem, Real.cos_pi, Real.sin_pi]
  · simp [involutionElem, Real.cos_pi, Real.sin_pi]
  · simp [involutionElem, Real.cos_pi, Real.sin_pi]
  · simp only [mul_θ, involutionElem_θ]; rw [add_comm _ g.θ, add_assoc, hadd, add_zero]

/-- The order-two subgroup generated by `involutionElem`. -/
def involutionSubgroup : Subgroup OscillatorGroup := Subgroup.zpowers involutionElem

theorem involutionSubgroup_def : involutionSubgroup = Subgroup.zpowers involutionElem := rfl

@[simp] theorem mem_involutionSubgroup_iff (g : OscillatorGroup) :
    g ∈ involutionSubgroup ↔ g = 1 ∨ g = involutionElem :=
  mem_zpowers_of_sq_eq_one_iff involutionElem_sq g

/-- The subgroup `involutionSubgroup` has cardinality `2`. -/
theorem card_involutionSubgroup : Nat.card involutionSubgroup = 2 :=
  natCard_subgroup_eq_two involutionSubgroup involutionElem_ne_one mem_involutionSubgroup_iff

/-- `involutionSubgroup` is finite. -/
instance instFiniteInvolutionSubgroup : Finite involutionSubgroup :=
  Nat.finite_of_card_ne_zero (by rw [card_involutionSubgroup]; decide)

/-- `involutionSubgroup` is discrete in `OscillatorGroup`. -/
instance instDiscreteTopologyInvolutionSubgroup : DiscreteTopology involutionSubgroup :=
  Finite.instDiscreteTopology

private theorem conj_unit_involutionElem_not_mem :
    (⟨1, 0, 0, 0⟩ : OscillatorGroup) * involutionElem * (⟨1, 0, 0, 0⟩ : OscillatorGroup)⁻¹ ∉
      involutionSubgroup := by
  intro hmem
  have hu1 : ((⟨1, 0, 0, 0⟩ : OscillatorGroup) * involutionElem *
      (⟨1, 0, 0, 0⟩ : OscillatorGroup)⁻¹).u1 = 2 := by
    simp [involutionElem, Real.cos_pi, Real.sin_pi]; norm_num
  rcases (mem_involutionSubgroup_iff _).mp hmem with h | h <;>
    rw [h] at hu1 <;> norm_num [involutionElem] at hu1

/-- `involutionSubgroup` is not normal in `OscillatorGroup`. -/
theorem not_normal_involutionSubgroup : ¬ involutionSubgroup.Normal := fun hnorm ↦
  conj_unit_involutionElem_not_mem <|
    hnorm.conj_mem involutionElem ((mem_involutionSubgroup_iff _).mpr (Or.inr rfl)) ⟨1, 0, 0, 0⟩

/-- The normal core of `involutionSubgroup` in `OscillatorGroup` is trivial. -/
theorem normalCore_involutionSubgroup : involutionSubgroup.normalCore = ⊥ := by
  rw [eq_bot_iff]; intro h hh
  rcases (mem_involutionSubgroup_iff h).mp (involutionSubgroup.normalCore_le hh) with rfl | rfl
  · exact Subgroup.one_mem _
  · exact (conj_unit_involutionElem_not_mem <| involutionSubgroup.normalCore_le <|
      involutionSubgroup.normalCore_normal.conj_mem _ hh ⟨1, 0, 0, 0⟩).elim

/-- `OscillatorGroup` acts faithfully on `OscillatorGroup ⧸ involutionSubgroup`. -/
instance faithfulSMul_quotient_involutionSubgroup :
    FaithfulSMul OscillatorGroup (OscillatorGroup ⧸ involutionSubgroup) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    have hker : g₂⁻¹ * g₁ ∈ (MulAction.toPermHom OscillatorGroup
        (OscillatorGroup ⧸ involutionSubgroup)).ker := by
      rw [MonoidHom.mem_ker]; ext x
      simp only [MulAction.toPermHom_apply, Equiv.Perm.coe_one, id_eq, MulAction.toPerm_apply,
        mul_smul, h x, inv_smul_smul]
    rw [← Subgroup.normalCore_eq_ker, normalCore_involutionSubgroup, Subgroup.mem_bot] at hker
    exact (inv_mul_eq_one.mp hker).symm

/-- The coset projection `OscillatorGroup → OscillatorGroup ⧸ involutionSubgroup` is a smooth
two-sheeted covering map onto a connected four-dimensional smooth manifold. -/
theorem isCoveringMap_quotientMk_involutionSubgroup :
    IsCoveringMap (QuotientGroup.mk (s := involutionSubgroup)) :=
  (involutionSubgroup.isQuotientCoveringMap
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap

/-- The adjoint action (differential of conjugation at `1`) of `involutionElem` on the tangent Lie
algebra `ℝ × ℝ × ℝ × ℝ` of `OscillatorGroup` is the diagonal involution `diag(-1, -1, 1, 1)`. -/
theorem adjointContinuousLinearMap_involutionElem
    (v : GroupLieAlgebra modelWithCorners OscillatorGroup) :
    TauCeti.Lie.adjointContinuousLinearMap (I := modelWithCorners) involutionElem v =
      (-v.1, -v.2.1, v.2.2.1, v.2.2.2) := by
  rw [TauCeti.Lie.adjointContinuousLinearMap_apply]
  let f : ℝ × ℝ × ℝ × S1 → ℝ × ℝ × ℝ × S1 := Prod.map (-id) (Prod.map (-id) id)
  have hconj : (TauCeti.Lie.conjDiffeomorph (I := modelWithCorners) (n := 1) involutionElem :
      OscillatorGroup → OscillatorGroup) = homeomorphProd.symm ∘ f ∘ homeomorphProd := by
    funext g; simp only [Function.comp_apply, TauCeti.Lie.conjDiffeomorph_apply,
      conj_involutionElem, homeomorphProd_apply, f, Prod.map_apply, Pi.neg_apply, id_eq]; rfl
  have hneg := (hasMFDerivAt_id (I := 𝓘(ℝ)) (x := (0 : ℝ))).neg
  have hid34 := hasMFDerivAt_id (I := 𝓘(ℝ).prod 𝓘(ℝ)) (x := ((0 : ℝ), (0 : S1)))
  have h234 := hneg.prodMap (p := ((0 : ℝ), ((0 : ℝ), (0 : S1)))) hid34
  have hf_deriv := hneg.prodMap (p := ((0 : ℝ), ((0 : ℝ), ((0 : ℝ), (0 : S1))))) h234
  have hφs_deriv : HasMFDerivAt modelWithCorners modelWithCorners homeomorphProd.symm
      (f (homeomorphProd 1)) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ × ℝ)) := by
    rw [show f (homeomorphProd 1) = homeomorphProd 1 by simp [f]]
    exact hasMFDerivAt_pullback_symm modelWithCorners homeomorphProd 1
  have hcomp : HasMFDerivAt modelWithCorners modelWithCorners
      (TauCeti.Lie.conjDiffeomorph (I := modelWithCorners) (n := 1) involutionElem) 1
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ × ℝ)).comp
        (((mfderiv 𝓘(ℝ) 𝓘(ℝ) (-id) (0 : ℝ)).prodMap
          (mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
            (Prod.map (-id) id) ((0 : ℝ), ((0 : ℝ), (0 : S1))))).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ × ℝ)))) := by
    have h0 := hφs_deriv.comp 1
      (hf_deriv.comp 1 (hasMFDerivAt_pullback_fwd modelWithCorners homeomorphProd 1))
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun g ↦ congrFun hconj g)
  rw [hcomp.mfderiv]
  simp [hneg.mfderiv, hid34.mfderiv, h234.mfderiv]; rfl

end OscillatorGroup
