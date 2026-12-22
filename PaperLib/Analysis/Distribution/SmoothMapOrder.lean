module

public import PaperLib.Algebra.Order.DimensionGroup
public import PaperLib.Analysis.Distribution.SmoothMap
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pointwise Order, Countable Domination, and Completeness Dichotomy on `SmoothMap`

This module equips `SmoothMap Ω F` with its pointwise partial order and develops the ordered
topological vector space structure, together with quantitative countable symmetric domination and
order-convergence witnesses on Euclidean space:

1. **Ordered locally convex space structure**: pointwise partial order, translation-invariant
   addition, monotone scalar actions, continuity of point evaluations, order-closed topology,
   directedness, generating positive cone (`f = (1 + f²) - (1 + f² - f)`), and the Archimedean
   property on `SmoothMap Ω ℝ`.
2. **Countable symmetric domination on `SmoothMap ⊤ ℝ`**: for every sequence
   `y : ℕ → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ`, an explicit smooth cutoff
   partition yields `u : SmoothMap ⊤ ℝ` and scalars `λ_m > 0` satisfying `-(λ_m • y_m) ≤ u` and
   `λ_m • y_m ≤ u` for all `m`.
3. **Dimension `k = 0` vs `1 ≤ k` dichotomy**:
   - When `k = 0`, `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ` is order-isomorphic and
     linearly equivalent to `ℝ`, hence `ru`-complete.
   - When `1 ≤ k`, the constant function `1` is not an order unit, and the sequence
     `f_m(x) = √(x₀² + (m + 1)⁻²)` is `1`-relatively-uniformly Cauchy yet admits no
     relatively-uniform limit in `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ` for any
     regulator `w`.

## Main declarations

* `SmoothMap.instPartialOrder`, `SmoothMap.le_def`, `SmoothMap.lt_def`,
  `SmoothMap.instIsOrderedAddMonoid`, `SmoothMap.instPosSMulMono`,
  `SmoothMap.continuous_eval`, `SmoothMap.instOrderClosedTopology`: pointwise order and
  order-closed topology on `SmoothMap Ω F`.
* `SmoothMap.instIsDirectedOrder`, `SmoothMap.isGeneratingCone`,
  `SmoothMap.le_zero_of_forall_pos_nsmul_le`: directedness, generating positive cone, and
  Archimedean axiom on `SmoothMap Ω ℝ`.
* `SmoothMap.exists_pos_smul_le_smoothMap_top`: countable symmetric domination on
  `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ`.
* `SmoothMap.equivRealOfZero`, `SmoothMap.equivRealOfZero_le_iff`,
  `SmoothMap.ruCauchy_converges_dim_zero`: `k = 0` identification with `ℝ` and `ru`-completeness.
* `SmoothMap.not_isOrderUnit_one_top`, `SmoothMap.absApproxTop`,
  `SmoothMap.absApproxTop_sub_bound`, `SmoothMap.absApproxTop_ruCauchy`,
  `SmoothMap.not_exists_ruLimit_absApproxTop`: `1 ≤ k` failure of order unit `1` and failure of
  `ru`-completeness.

## References

* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Relatively uniformly continuous
  semigroups on ordered vector spaces*, arXiv:2412.21074 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace Topology
open scoped ContDiff NNReal

namespace SmoothMap

/-! ### Pointwise order and ordered locally convex structure -/

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise partial order on `SmoothMap Ω F`. -/
instance instPartialOrder [PartialOrder F] : PartialOrder (SmoothMap Ω F) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Pointwise characterization of `≤` on `SmoothMap Ω F`. -/
@[simp, grind =]
theorem le_def [PartialOrder F] {f g : SmoothMap Ω F} : f ≤ g ↔ ∀ x : Ω, f x ≤ g x :=
  Pi.le_def

/-- Pointwise characterization of `<` on `SmoothMap Ω F`. -/
theorem lt_def [PartialOrder F] {f g : SmoothMap Ω F} :
    f < g ↔ (∀ x : Ω, f x ≤ g x) ∧ ∃ x, f x < g x :=
  Pi.lt_def

/-- Translation-invariant ordered additive monoid structure on `SmoothMap Ω F`. -/
instance instIsOrderedAddMonoid [PartialOrder F] [IsOrderedAddMonoid F] :
    IsOrderedAddMonoid (SmoothMap Ω F) where
  add_le_add_left _ _ hfg c x := add_le_add_left (hfg x) (c x)

/-- Pointwise `PosSMulMono` instance on `SmoothMap Ω F`. -/
instance instPosSMulMono {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [PartialOrder 𝕜] [PartialOrder F] [PosSMulMono 𝕜 F] :
    PosSMulMono 𝕜 (SmoothMap Ω F) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := smul_le_smul_of_nonneg_left (hfg x) hc

/-- Pointwise `SMulPosMono` instance on `SmoothMap Ω F`. -/
instance instSMulPosMono {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [PartialOrder 𝕜] [PartialOrder F] [SMulPosMono 𝕜 F] :
    SMulPosMono 𝕜 (SmoothMap Ω F) where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd x := smul_le_smul_of_nonneg_right hcd (hf x)

/-- Point evaluation `f ↦ f x` is continuous on `SmoothMap Ω F`. -/
@[continuity, fun_prop]
theorem continuous_eval (x : Ω) : Continuous (fun f : SmoothMap Ω F ↦ f x) := by
  let L : SmoothMap Ω F →ₗ[ℝ] F :=
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let K : Compacts Ω := ⟨{x}, isCompact_singleton⟩
  refine WithSeminorms.continuous_normedSpace_rng F
    (SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ) L ⟨{(K, 0)}, 1, fun f ↦ ?_⟩
  change ‖f x‖ ≤ ((1 : ℝ≥0) • ({(K, 0)} : Finset (Compacts Ω × ℕ)).sup
    (SmoothMap.seminormFamily ℝ Ω F)) f
  simp only [one_smul, Finset.sup_singleton, seminormFamily_apply]
  exact SmoothMap.norm_apply_le_seminorm ℝ K f (Set.mem_singleton x)

/-- `SmoothMap Ω F` has an order-closed topology whenever `F` does. -/
instance instOrderClosedTopology [PartialOrder F] [OrderClosedTopology F] :
    OrderClosedTopology (SmoothMap Ω F) where
  isClosed_le' := by
    have heq : {p : SmoothMap Ω F × SmoothMap Ω F | p.1 ≤ p.2} =
        ⋂ x : Ω, {p : SmoothMap Ω F × SmoothMap Ω F | p.1 x ≤ p.2 x} := by
      ext p
      simp [le_def]
    rw [heq]
    exact isClosed_iInter fun x ↦
      isClosed_le ((continuous_eval x).comp continuous_fst)
        ((continuous_eval x).comp continuous_snd)

/-- Nonnegativity of `1 : SmoothMap Ω ℝ`. -/
instance instZeroLEOneClass : ZeroLEOneClass (SmoothMap Ω ℝ) where
  zero_le_one _ := zero_le_one

/-- `SmoothMap Ω ℝ` is directed via `h = 1 + f² + g²`. -/
instance instIsDirectedOrder : IsDirectedOrder (SmoothMap Ω ℝ) where
  directed f g := by
    refine ⟨1 + f ^ 2 + g ^ 2, fun x ↦ ?_, fun x ↦ ?_⟩
    · change f x ≤ 1 + f x ^ 2 + g x ^ 2
      nlinarith [sq_nonneg (f x - 1 / 2), sq_nonneg (g x)]
    · change g x ≤ 1 + f x ^ 2 + g x ^ 2
      nlinarith [sq_nonneg (g x - 1 / 2), sq_nonneg (f x)]

/-- The positive cone of `SmoothMap Ω ℝ` is generating via `f = (1 + f²) - (1 + f² - f)`. -/
theorem isGeneratingCone : IsGeneratingCone (SmoothMap Ω ℝ) := fun f ↦ by
  refine ⟨1 + f ^ 2, 1 + f ^ 2 - f, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · change 0 ≤ 1 + f x ^ 2
    positivity
  · change 0 ≤ 1 + f x ^ 2 - f x
    nlinarith [sq_nonneg (f x - 1 / 2)]
  · ring

/-- Archimedean axiom on `SmoothMap Ω ℝ`: if `n • f ≤ g` for all `n > 0`, then `f ≤ 0`. -/
theorem le_zero_of_forall_pos_nsmul_le {f g : SmoothMap Ω ℝ}
    (h : ∀ n : ℕ, 0 < n → n • f ≤ g) : f ≤ 0 := by
  intro x
  by_contra! hfx
  obtain ⟨n, hn⟩ := exists_nat_gt (g x / f x)
  have hlt : g x < ((n + 1 : ℕ) : ℝ) * f x := by
    rw [← div_lt_iff₀ hfx]
    push_cast
    linarith
  have hx := h (n + 1) (Nat.succ_pos n) x
  change (n + 1) • f x ≤ g x at hx
  rw [nsmul_eq_mul] at hx
  linarith

end Order

/-! ### Countable symmetric domination on `SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ` -/

section CountableDomination

/-- **Countable symmetric domination on `C^∞(ℝ^k, ℝ)`**: every sequence `y : ℕ → SmoothMap ⊤ ℝ`
is dominated up to positive scalars `λ_m > 0` by a single smooth function `u : SmoothMap ⊤ ℝ`,
i.e., `-(λ_m • y_m) ≤ u` and `λ_m • y_m ≤ u` for every `m : ℕ`. -/
theorem exists_pos_smul_le_smoothMap_top {k : ℕ}
    (y : ℕ → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ) :
    ∃ u : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ, ∃ lam : ℕ → ℝ,
      (∀ m : ℕ, 0 < lam m) ∧ ∀ m : ℕ, -(lam m • y m) ≤ u ∧ lam m • y m ≤ u := by
  let E := EuclideanSpace ℝ (Fin k)
  let χ : ℕ → E → ℝ := fun j x ↦ Real.smoothTransition (‖x‖ ^ 2 - (j : ℝ) ^ 2)
  have hχ_smooth : ∀ j : ℕ, ContDiff ℝ ∞ (χ j) := fun j ↦
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hχ_nonneg : ∀ (j : ℕ) (x : E), 0 ≤ χ j x := fun j x ↦ Real.smoothTransition.nonneg _
  have hχ_zero : ∀ (j : ℕ) (x : E), ‖x‖ ≤ (j : ℝ) → χ j x = 0 := fun j x hx ↦
    Real.smoothTransition.zero_of_nonpos <| by
      have hsq : ‖x‖ ^ 2 ≤ (j : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg x, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hx
      linarith
  have hχ_one : ∀ (j : ℕ) (x : E), (j : ℝ) + 1 ≤ ‖x‖ → χ j x = 1 := fun j x hx ↦
    Real.smoothTransition.one_of_one_le <| by
      have hsq : ((j : ℝ) + 1) ^ 2 ≤ ‖x‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg x, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hx
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
  let toOpen : E ≃ₜ (⊤ : Opens E) := (Homeomorph.Set.univ E).symm
  let K : ℕ → Compacts (⊤ : Opens E) := fun j ↦
    ⟨toOpen '' Metric.closedBall (0 : E) ((j : ℝ) + 2),
      (isCompact_closedBall (0 : E) ((j : ℝ) + 2)).image toOpen.continuous⟩
  have hK_mem : ∀ (j : ℕ) (x : E),
      ‖x‖ ≤ (j : ℝ) + 2 → (⟨x, Set.mem_univ x⟩ : (⊤ : Opens E)) ∈ K j :=
    fun j x hx ↦ ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩
  let M : ℕ → ℝ := fun j ↦
    1 + ∑ i ∈ Finset.range (j + 1), SmoothMap.seminorm ℝ (K j) 0 (y i)
  have hM_ge_one : ∀ j : ℕ, 1 ≤ M j := fun j ↦ by
    dsimp [M]
    have hsum : 0 ≤ ∑ i ∈ Finset.range (j + 1), SmoothMap.seminorm ℝ (K j) 0 (y i) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
    linarith
  have hM_pos : ∀ j : ℕ, 0 < M j := fun j ↦ zero_lt_one.trans_le (hM_ge_one j)
  have hy_le_M : ∀ (m j : ℕ), m ≤ j → ∀ x : E, ‖x‖ ≤ (j : ℝ) + 2 →
      |y m ⟨x, Set.mem_univ x⟩| ≤ M j := fun m j hmj x hx ↦ by
    have h1 : |y m ⟨x, Set.mem_univ x⟩| ≤ SmoothMap.seminorm ℝ (K j) 0 (y m) := by
      simpa only [Real.norm_eq_abs] using
        SmoothMap.norm_apply_le_seminorm ℝ (K j) (y m) (hK_mem j x hx)
    have h2 : SmoothMap.seminorm ℝ (K j) 0 (y m) ≤
        ∑ i ∈ Finset.range (j + 1), SmoothMap.seminorm ℝ (K j) 0 (y i) :=
      Finset.single_le_sum (fun i _ ↦ apply_nonneg _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hmj))
    dsimp [M]
    linarith
  let uFun : E → ℝ := fun x ↦ 1 + ∑' j : ℕ, M j * χ j x
  have hterm_nonneg : ∀ (j : ℕ) (x : E), 0 ≤ M j * χ j x := fun j x ↦
    mul_nonneg (hM_pos j).le (hχ_nonneg j x)
  have hterm_zero : ∀ (N : ℕ) (x : E), ‖x‖ < (N : ℝ) → ∀ j ≥ N, M j * χ j x = 0 :=
    fun N x hx j hj ↦ by
      rw [hχ_zero j x (hx.le.trans (Nat.cast_le.mpr hj)), mul_zero]
  have hsummable : ∀ x : E, Summable (fun j : ℕ ↦ M j * χ j x) := fun x ↦ by
    let N : ℕ := Nat.ceil ‖x‖ + 1
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    have hjN : N ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    have hxN : ‖x‖ < (N : ℝ) := by
      have : ‖x‖ ≤ Nat.ceil ‖x‖ := Nat.le_ceil ‖x‖
      push_cast [N]
      linarith
    exact hterm_zero N x hxN j hjN
  have hu_smooth : ContDiff ℝ ∞ uFun := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    let N : ℕ := Nat.ceil ‖x‖ + 1
    have hxN : ‖x‖ < (N : ℝ) := by
      have : ‖x‖ ≤ Nat.ceil ‖x‖ := Nat.le_ceil ‖x‖
      push_cast [N]
      linarith
    have hball : Metric.ball (0 : E) (N : ℝ) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hxN)
    have hev : uFun =ᶠ[𝓝 x] fun z : E ↦ 1 + ∑ j ∈ Finset.range N, M j * χ j z := by
      filter_upwards [hball] with z hz
      have hzN : ‖z‖ < (N : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
      dsimp [uFun]
      rw [tsum_eq_sum fun j hj ↦ hterm_zero N z hzN j (not_lt.mp (Finset.mem_range.not.mp hj))]
    have hfin_cd : ContDiff ℝ ∞ (fun z : E ↦ 1 + ∑ j ∈ Finset.range N, M j * χ j z) :=
      contDiff_const.add (ContDiff.sum fun j _ ↦ contDiff_const.mul (hχ_smooth j))
    exact hfin_cd.contDiffAt.congr_of_eventuallyEq hev
  let u : SmoothMap (⊤ : Opens E) ℝ := SmoothMap.ofContDiff uFun hu_smooth
  let lam : ℕ → ℝ := fun m ↦ (M m)⁻¹
  refine ⟨u, lam, fun m ↦ inv_pos.mpr (hM_pos m), fun m ↦ ?_⟩
  have hlam_pos : 0 < lam m := inv_pos.mpr (hM_pos m)
  have hlam_le_one : lam m ≤ 1 := inv_le_one_of_one_le₀ (hM_ge_one m)
  have hbound : ∀ x : (⊤ : Opens E), |lam m * y m x| ≤ u x := fun x ↦ by
    change |lam m * y m x| ≤ 1 + ∑' j : ℕ, M j * χ j x.val
    rw [abs_mul, abs_of_pos hlam_pos]
    by_cases hx : ‖x.val‖ ≤ (m : ℝ) + 2
    · have hym : |y m x| ≤ M m := hy_le_M m m le_rfl x.val hx
      have h1 : lam m * |y m x| ≤ 1 := by
        calc lam m * |y m x| ≤ (M m)⁻¹ * M m :=
              mul_le_mul_of_nonneg_left hym hlam_pos.le
          _ = 1 := inv_mul_cancel₀ (hM_pos m).ne'
      have hsum_nonneg : 0 ≤ ∑' j : ℕ, M j * χ j x.val := tsum_nonneg fun j ↦ hterm_nonneg j x.val
      linarith
    · have hx_gt : (m : ℝ) + 2 < ‖x.val‖ := lt_of_not_ge hx
      let J : ℕ := Nat.floor ‖x.val‖
      have hJ_ge : m + 2 ≤ J := by
        have hcast : ((m + 2 : ℕ) : ℝ) ≤ ‖x.val‖ := by push_cast; linarith
        exact Nat.le_floor hcast
      let j : ℕ := J - 1
      have hj_succ : j + 1 = J := by omega
      have hmj : m ≤ j := by omega
      have hx_ge : (j : ℝ) + 1 ≤ ‖x.val‖ := by
        have hj1 : ((j + 1 : ℕ) : ℝ) = (J : ℝ) := by exact_mod_cast hj_succ
        rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, hj1]
        exact Nat.floor_le (norm_nonneg x.val)
      have hx_le : ‖x.val‖ ≤ (j : ℝ) + 2 := by
        have hlt : ‖x.val‖ < (J : ℝ) + 1 := Nat.lt_floor_add_one ‖x.val‖
        have hj1 : (J : ℝ) = (j : ℝ) + 1 := by
          have : ((j + 1 : ℕ) : ℝ) = (J : ℝ) := by exact_mod_cast hj_succ
          push_cast at this
          linarith
        linarith
      have hχj : χ j x.val = 1 := hχ_one j x.val hx_ge
      have hym : |y m x| ≤ M j := hy_le_M m j hmj x.val hx_le
      have hle_Mj : lam m * |y m x| ≤ M j * χ j x.val := by
        rw [hχj, mul_one]
        exact (mul_le_of_le_one_left (abs_nonneg _) hlam_le_one).trans hym
      have hle_tsum : M j * χ j x.val ≤ ∑' k : ℕ, M k * χ k x.val :=
        (hsummable x.val).le_tsum j fun k _ ↦ hterm_nonneg k x.val
      linarith
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change -(lam m * y m x) ≤ u x
    exact (neg_le_abs _).trans (hbound x)
  · change lam m * y m x ≤ u x
    exact (le_abs_self _).trans (hbound x)

end CountableDomination

/-! ### Dimension `k = 0` vs `1 ≤ k` dichotomy -/

section Dichotomy

/-- When `k = 0`, evaluation at `0` gives a linear equivalence
`SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ ≃ₗ[ℝ] ℝ`. -/
noncomputable def equivRealOfZero :
    SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ ≃ₗ[ℝ] ℝ where
  toFun f := f ⟨0, Set.mem_univ 0⟩
  invFun r := SmoothMap.const r
  left_inv f := by
    ext x
    have hx : x = ⟨0, Set.mem_univ 0⟩ := Subtype.ext (by ext i; exact Fin.elim0 i)
    rw [hx, SmoothMap.const_apply]
  right_inv r := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem equivRealOfZero_apply (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ) :
    equivRealOfZero f = f ⟨0, Set.mem_univ 0⟩ :=
  rfl

@[simp, grind =]
theorem equivRealOfZero_symm_apply (r : ℝ) :
    equivRealOfZero.symm r = SmoothMap.const r :=
  rfl

/-- `SmoothMap.equivRealOfZero` preserves and reflects `≤`. -/
theorem equivRealOfZero_le_iff
    {f g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ} :
    equivRealOfZero f ≤ equivRealOfZero g ↔ f ≤ g := by
  refine ⟨fun h x ↦ ?_, fun h ↦ h ⟨0, Set.mem_univ 0⟩⟩
  have hx : x = ⟨0, Set.mem_univ 0⟩ := Subtype.ext (by ext i; exact Fin.elim0 i)
  simpa [hx] using h

/-- When `k = 0`, every `u`-relatively-uniformly Cauchy sequence in `SmoothMap ⊤ ℝ` converges
relatively uniformly (with regulator `w = u`). -/
theorem ruCauchy_converges_dim_zero
    (f : ℕ → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ)
    (u : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      -(ε • u) ≤ f m - f l ∧ f m - f l ≤ ε • u) :
    ∃ g w : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
        -(ε • w) ≤ f m - g ∧ f m - g ≤ ε • w := by
  let x₀ : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) := ⟨0, Set.mem_univ 0⟩
  have hca : CauchySeq (fun m ↦ f m x₀) := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_
    let ε : ℝ := δ / (2 * (|u x₀| + 1))
    obtain ⟨N, hN⟩ := hf ε (by positivity)
    refine ⟨N, fun m hm l hl ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN m hm l hl
    have hlo0 : -(ε * u x₀) ≤ f m x₀ - f l x₀ := by simpa using hlo x₀
    have hhi0 : f m x₀ - f l x₀ ≤ ε * u x₀ := by simpa using hhi x₀
    have hu0 : 0 ≤ u x₀ := by
      have h2 := hlo0.trans hhi0
      have hε : 0 < ε := by positivity
      nlinarith
    have habs : |f m x₀ - f l x₀| ≤ ε * |u x₀| := by
      rw [abs_of_nonneg hu0]
      exact abs_le.mpr ⟨hlo0, hhi0⟩
    have hlt : ε * |u x₀| < δ := by
      have h1 : |u x₀| / (|u x₀| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hmul : ε * |u x₀| = (δ / 2) * (|u x₀| / (|u x₀| + 1)) := by
        dsimp [ε]
        field_simp
      rw [hmul]
      calc (δ / 2) * (|u x₀| / (|u x₀| + 1))
          < (δ / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hδ)
        _ < δ := by linarith
    simpa [Real.dist_eq] using habs.trans_lt hlt
  obtain ⟨r, hr⟩ := CompleteSpace.complete hca
  have hlim_f : Tendsto f atTop (𝓝 (SmoothMap.const r)) := by
    refine Filter.Tendsto.congr (fun m ↦ equivRealOfZero.symm_apply_apply (f m)) ?_
    let L : ℝ →ₗ[ℝ] SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ℝ :=
      { toFun := SmoothMap.const
        map_add' := fun _ _ ↦ by ext x; rfl
        map_smul' := fun _ _ ↦ by ext x; rfl }
    have hconst : Continuous L := by
      refine SmoothMap.continuous_of_seminorm_bound ℝ (norm_withSeminorms ℝ ℝ) L fun K d ↦ ?_
      rcases d with _ | d
      · refine ⟨{()}, 1, zero_le_one, fun c x _ ↦ ?_⟩
        simp [L]
      · refine ⟨∅, 0, le_rfl, fun c x hx ↦ ?_⟩
        have hconst_deriv : iteratedFDerivWithin ℝ (d + 1)
            (L c).extend (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) x.val = 0 := by
          have hcongr : iteratedFDerivWithin ℝ (d + 1)
              (L c).extend (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) x.val =
              iteratedFDerivWithin ℝ (d + 1) (fun _ ↦ c)
                (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) x.val :=
            SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn (L c) (fun _ ↦ rfl) (d + 1) x.property
          rw [hcongr, iteratedFDerivWithin_succ_const]
          simp
        rw [hconst_deriv, norm_zero, zero_mul]
    exact hconst.continuousAt.tendsto.comp hr
  refine ⟨SmoothMap.const r, u, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have hlim : Tendsto (fun l ↦ f m - f l) atTop (𝓝 (f m - SmoothMap.const r)) :=
    tendsto_const_nhds.sub hlim_f
  refine ⟨(isClosed_Ici (a := -(ε • u))).mem_of_tendsto hlim ?_,
    (isClosed_Iic (a := ε • u)).mem_of_tendsto hlim ?_⟩
  · exact Filter.eventually_atTop.mpr ⟨N, fun l hl ↦ (hN m hm l hl).1⟩
  · exact Filter.eventually_atTop.mpr ⟨N, fun l hl ↦ (hN m hm l hl).2⟩

/-- When `1 ≤ k`, the constant function `1` is not an order unit on
`SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ`. -/
theorem not_isOrderUnit_one_top {k : ℕ} (hk : 1 ≤ k) :
    ¬ Order.IsOrderUnit (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ) := by
  intro hu
  let i₀ : Fin k := ⟨0, hk⟩
  let projCLM : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₀
  let coord : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ :=
    SmoothMap.ofContDiff projCLM projCLM.contDiff
  obtain ⟨n, _, hhi⟩ := hu.2 coord
  let x : EuclideanSpace ℝ (Fin k) := ((n + 1 : ℕ) : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)
  have hx := hhi ⟨x, Set.mem_univ x⟩
  have hcoord : coord ⟨x, Set.mem_univ x⟩ = (n : ℝ) + 1 := by
    simp [coord, projCLM, x, i₀]
  have hunit : (n • (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ))
      ⟨x, Set.mem_univ x⟩ = (n : ℝ) := by
    change n • (1 : ℝ) = (n : ℝ)
    rw [nsmul_one]
  rw [hcoord, hunit] at hx
  linarith

private lemma abs_sqrt_sq_add_sq_sub_le (A r s : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |√(A + r ^ 2) - √(A + s ^ 2)| ≤ max r s := by
  have hle_r : √(A + r ^ 2) ≤ √A + r := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) hr)]
    nlinarith [Real.mul_self_sqrt hA, Real.sqrt_nonneg A]
  have hge_r : √A ≤ √(A + r ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have hle_s : √(A + s ^ 2) ≤ √A + s := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) hs)]
    nlinarith [Real.mul_self_sqrt hA, Real.sqrt_nonneg A]
  have hge_s : √A ≤ √(A + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  rw [abs_le]
  exact ⟨by linarith [le_max_right r s], by linarith [le_max_left r s]⟩

/-- Smooth approximation `x ↦ √(x₀² + (m + 1)⁻²)` to `|x₀|` on `EuclideanSpace ℝ (Fin k)`
for `1 ≤ k`. -/
noncomputable def absApproxTop {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ :=
  let i₀ : Fin k := ⟨0, hk⟩
  let projCLM : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₀
  SmoothMap.ofContDiff
    (fun x : EuclideanSpace ℝ (Fin k) ↦ √((projCLM x) ^ 2 + (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2))
    (by
      exact ContDiff.sqrt (n := ∞)
        ((projCLM.contDiff (n := ∞) |>.pow 2).add contDiff_const)
        fun _ ↦ by positivity)

@[simp, grind =]
theorem absApproxTop_apply {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (x : (⊤ : Opens (EuclideanSpace ℝ (Fin k)))) :
    absApproxTop hk m x = √((x.val ⟨0, hk⟩) ^ 2 + (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2) :=
  rfl

/-- Quantitative `1`-relative-uniform bound on differences of `SmoothMap.absApproxTop`. -/
theorem absApproxTop_sub_bound {k : ℕ} (hk : 1 ≤ k) (m l : ℕ) :
    -(max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) •
          (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ)) ≤
        absApproxTop hk m - absApproxTop hk l ∧
      absApproxTop hk m - absApproxTop hk l ≤
        max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) •
          (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ) := by
  have hle : ∀ x : (⊤ : Opens (EuclideanSpace ℝ (Fin k))),
      |absApproxTop hk m x - absApproxTop hk l x| ≤
        max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) := fun x ↦
    abs_sqrt_sq_add_sq_sub_le _ _ _ (sq_nonneg _) (by positivity) (by positivity)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa using (abs_le.mp (hle x)).1
  · simpa using (abs_le.mp (hle x)).2

/-- `SmoothMap.absApproxTop` is `1`-relatively-uniformly Cauchy in
`SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ`. -/
theorem absApproxTop_ruCauchy {k : ℕ} (hk : 1 ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      -(ε • (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ)) ≤
          absApproxTop hk m - absApproxTop hk l ∧
        absApproxTop hk m - absApproxTop hk l ≤
          ε • (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun m hm l hl ↦ ?_⟩
  have hmax : max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) ≤ ε := by
    refine max_le ?_ ?_
    · have hm1 : (N : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      exact (inv_anti₀ (by positivity) hm1).trans (by simpa [one_div] using hN.le)
    · have hl1 : (N : ℝ) + 1 ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hl
      exact (inv_anti₀ (by positivity) hl1).trans (by simpa [one_div] using hN.le)
  obtain ⟨hlo, hhi⟩ := absApproxTop_sub_bound hk m l
  refine ⟨?_, ?_⟩
  · exact (neg_le_neg (smul_le_smul_of_nonneg_right hmax zero_le_one)).trans hlo
  · exact hhi.trans (smul_le_smul_of_nonneg_right hmax zero_le_one)

/-- When `1 ≤ k`, `SmoothMap.absApproxTop` admits no relative-uniform limit in
`SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ` for any regulator `w`. -/
theorem not_exists_ruLimit_absApproxTop {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ g w : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin k))) ℝ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
        -(ε • w) ≤ absApproxTop hk m - g ∧ absApproxTop hk m - g ≤ ε • w := by
  rintro ⟨g, w, hlim⟩
  let i₀ : Fin k := ⟨0, hk⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ t • EuclideanSpace.single i₀ (1 : ℝ)
  have hγ_coord : ∀ t : ℝ, (γ t) i₀ = t := fun t ↦ by simp [γ]
  have hpt : ∀ t : ℝ, g ⟨γ t, Set.mem_univ (γ t)⟩ = |t| := fun t ↦ by
    let x : (⊤ : Opens (EuclideanSpace ℝ (Fin k))) := ⟨γ t, Set.mem_univ (γ t)⟩
    have h1 : Tendsto (fun m ↦ absApproxTop hk m x) atTop (𝓝 (g x)) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      let ε : ℝ := δ / (2 * (|w x| + 1))
      obtain ⟨N, hN⟩ := hlim ε (by positivity)
      refine ⟨N, fun m hm ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := hN m hm
      have hlo_x : -(ε * w x) ≤ absApproxTop hk m x - g x := by simpa using hlo x
      have hhi_x : absApproxTop hk m x - g x ≤ ε * w x := by simpa using hhi x
      have hw0 : 0 ≤ w x := by
        have h2 : -(ε * w x) ≤ ε * w x := hlo_x.trans hhi_x
        have hε : 0 < ε := by positivity
        nlinarith
      have habs : |absApproxTop hk m x - g x| ≤ ε * |w x| := by
        rw [abs_of_nonneg hw0]
        exact abs_le.mpr ⟨hlo_x, hhi_x⟩
      have hlt : ε * |w x| < δ := by
        have hdiv : |w x| / (|w x| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hmul : ε * |w x| = (δ / 2) * (|w x| / (|w x| + 1)) := by
          dsimp [ε]
          field_simp
        rw [hmul]
        calc (δ / 2) * (|w x| / (|w x| + 1)) < (δ / 2) * 1 :=
              mul_lt_mul_of_pos_left hdiv (half_pos hδ)
          _ < δ := by linarith
      simpa [Real.dist_eq] using habs.trans_lt hlt
    have h2 : Tendsto (fun m ↦ absApproxTop hk m x) atTop (𝓝 |t|) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun m hm ↦ ?_⟩
      have hdiff : |absApproxTop hk m x - (|t|)| ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
        have hle := abs_sqrt_sq_add_sq_sub_le (t ^ 2) (((m + 1 : ℕ) : ℝ)⁻¹) 0
          (sq_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)) le_rfl
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
          max_eq_left (inv_nonneg.mpr (Nat.cast_nonneg _))] at hle
        simpa [x, absApproxTop_apply, i₀, hγ_coord t] using hle
      have hm1 : (N : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      have hlt : ((m + 1 : ℕ) : ℝ)⁻¹ < δ :=
        (inv_anti₀ (by positivity) hm1).trans_lt (by simpa [one_div] using hN)
      simpa [Real.dist_eq] using hdiff.trans_lt hlt
    exact tendsto_nhds_unique h1 h2
  have hdiff_g : DifferentiableAt ℝ g.extend (γ 0) :=
    ((g.contDiffAt_extend (Set.mem_univ (γ 0))).differentiableAt (by simp))
  have hdiff_γ : DifferentiableAt ℝ γ (0 : ℝ) :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i₀ (1 : ℝ))).differentiableAt
  have hcomp_eq : (fun t : ℝ ↦ g.extend (γ t)) = abs := by
    ext t
    rw [g.extend_apply_of_mem (Set.mem_univ (γ t)), hpt t]
  have hdiff_abs : DifferentiableAt ℝ abs (0 : ℝ) := by
    rw [← hcomp_eq]
    exact hdiff_g.comp (0 : ℝ) hdiff_γ
  exact not_differentiableAt_abs_zero hdiff_abs

end Dichotomy

end SmoothMap
