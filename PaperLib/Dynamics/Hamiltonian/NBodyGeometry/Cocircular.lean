module

public import PaperLib.Dynamics.Hamiltonian.NBodyGeometry.PlanarConvex

/-!
# Co-Circular Central Configurations, Regular Polygons, and Chenciner's Conjecture

Develops co-circular $N$-body configurations centered at the barycenter, regular polygon
configurations, Chenciner's co-circular conjecture, its unconditional $N = 3$ resolution, and
explicit planar four-body positive and negative witnesses:

1. **Co-circular configurations**
   (`PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`): collision-free
   configurations whose bodies lie on a common positive-radius sphere/circle centered at
   `barycenter m q`, with full translation, homothety, linear-isometry, permutation, mass-scaling,
   and Euclidean similarity invariances.
2. **Regular polygon configurations** (`PaperLib.Dynamics.NBodyGeometry.regularPolygonVertex`,
   `PaperLib.Dynamics.NBodyGeometry.IsRegularPolygonConfig`,
   `PaperLib.Dynamics.NBodyGeometry.sum_regularPolygonVertex_eq_zero`,
   `IsRegularPolygonConfig.isCocircularCenteredAtCircleCenter_const_mass`): standard unit-circle
   regular $N$-gons, vanishing vertex sum, similarity invariance, and co-circularity under equal
   positive masses.
3. **Chenciner's co-circular conjecture and the unconditional $N = 3$ theorem**
   (`PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjectureFor`,
   `PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjecture`,
   `PaperLib.Dynamics.NBodyGeometry.isRegularPolygonConfig_and_eq_mass_of_cocircular_three`,
   `PaperLib.Dynamics.NBodyGeometry.chencinerCocircularConjectureFor_three`,
   `PaperLib.Dynamics.NBodyGeometry.not_isCocircular_of_exists_ne_mass`): canonical `Prop`
   predicates (allowing vertex relabeling
   `∃ σ : Equiv.Perm (Fin N), IsRegularPolygonConfig (q ∘ σ)`) for fixed `N` and all `N ≥ 3`,
   proof that every $3$-body co-circular central configuration centered at its barycenter is an
   equal-mass equilateral triangle, and nonexistence for unequal three-body masses.
4. **Planar four-body witnesses**
   (`PaperLib.Dynamics.NBodyGeometry.exists_planar_four_convex_cocircular_centralConfig`,
   `PaperLib.Dynamics.NBodyGeometry.exists_strictlyConvex_not_isSequentiallyOrderedConvexQuad`,
   `exists_dziobekCentralConfig_not_isStrictlyConvex_not_isCocircular`,
   `PaperLib.Dynamics.NBodyGeometry.exists_isStrictlyConvex_not_isRegularPolygonConfig`): explicit
   positive and negative witnesses separating Dziobek, strictly convex, sequentially ordered,
   co-circular, cyclic regular-polygon, and up-to-permutation regular-polygon properties.

## Main declarations

- `PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`,
  `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig.isCocircularCenteredAtCircleCenter_iff`:
  co-circular configurations centered at the barycenter and symmetry invariances.
- `PaperLib.Dynamics.NBodyGeometry.regularPolygonVertex`,
  `PaperLib.Dynamics.NBodyGeometry.regularPolygonVertex_norm`,
  `PaperLib.Dynamics.NBodyGeometry.regularPolygonVertex_isCollisionFree`,
  `PaperLib.Dynamics.NBodyGeometry.IsRegularPolygonConfig`,
  `PaperLib.Dynamics.NBodyGeometry.sum_regularPolygonVertex_eq_zero`,
  `IsRegularPolygonConfig.isCocircularCenteredAtCircleCenter_const_mass`:
  regular $N$-gon configurations and vanishing barycentric sum.
- `PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjectureFor`,
  `PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjecture`,
  `PaperLib.Dynamics.NBodyGeometry.isRegularPolygonConfig_and_eq_mass_of_cocircular_three`,
  `PaperLib.Dynamics.NBodyGeometry.chencinerCocircularConjectureFor_three`,
  `PaperLib.Dynamics.NBodyGeometry.not_isCocircular_of_exists_ne_mass`:
  canonical `Prop` predicates for Chenciner's co-circular conjecture and the unconditional $N = 3$
  theorem.
- `PaperLib.Dynamics.NBodyGeometry.exists_planar_four_convex_cocircular_centralConfig`,
  `PaperLib.Dynamics.NBodyGeometry.exists_strictlyConvex_not_isSequentiallyOrderedConvexQuad`,
  `exists_dziobekCentralConfig_not_isStrictlyConvex_not_isCocircular`,
  `PaperLib.Dynamics.NBodyGeometry.exists_isStrictlyConvex_not_isRegularPolygonConfig`:
  planar four-body positive and negative witnesses.

## References

* Manuele Santoprete, *On the Uniqueness of Co-circular Four Body Central Configurations*,
  arXiv:2302.10089 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics.NBodyGeometry

open _root_.Dynamics

open scoped InnerProductSpace

/-! ### Co-circular configurations, regular polygons, and Chenciner's conjecture -/

section ChencinerCocircular

section CocircularPredicate

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An $N$-body configuration `q : Fin N → E` is **co-circular centered at its center of mass** for
mass vector `m` if it is collision-free and all positions lie at a common positive distance `R > 0`
from `barycenter m q`. -/
def IsCocircularCenteredAtCircleCenter (m : Fin N → ℝ) (q : Fin N → E) : Prop :=
  IsCollisionFree q ∧ ∃ R : ℝ, 0 < R ∧ ∀ i : Fin N, ‖q i - barycenter m q‖ = R

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`.
-/
lemma isCocircularCenteredAtCircleCenter_def (m : Fin N → ℝ) (q : Fin N → E) :
    IsCocircularCenteredAtCircleCenter m q =
      (IsCollisionFree q ∧ ∃ R : ℝ, 0 < R ∧ ∀ i : Fin N, ‖q i - barycenter m q‖ = R) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`. -/
lemma isCocircularCenteredAtCircleCenter_iff {m : Fin N → ℝ} {q : Fin N → E} :
    IsCocircularCenteredAtCircleCenter m q ↔
      IsCollisionFree q ∧ ∃ R : ℝ, 0 < R ∧ ∀ i : Fin N, ‖q i - barycenter m q‖ = R := by rfl

/-- Translation invariance of `PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`
when `totalMass m ≠ 0`. -/
theorem isCocircularCenteredAtCircleCenter_add_const_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin N → E} (v : E) :
    IsCocircularCenteredAtCircleCenter m (fun i ↦ q i + v) ↔
      IsCocircularCenteredAtCircleCenter m q := by
  simp only [isCocircularCenteredAtCircleCenter_iff, isCollisionFree_add_const_iff,
    barycenter_add_const hm, add_sub_add_right_eq_sub]

/-- Nonzero scalar homothety invariance of
`PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`. -/
theorem isCocircularCenteredAtCircleCenter_smul_iff {r : ℝ} (hr : r ≠ 0) {m : Fin N → ℝ}
    {q : Fin N → E} :
    IsCocircularCenteredAtCircleCenter m (r • q) ↔ IsCocircularCenteredAtCircleCenter m q := by
  rw [isCocircularCenteredAtCircleCenter_iff, isCocircularCenteredAtCircleCenter_iff,
    isCollisionFree_smul_iff hr]
  refine and_congr_right fun _ ↦ ⟨fun ⟨R, hR, h⟩ ↦ ⟨R / |r|, div_pos hR (abs_pos.mpr hr),
    fun i ↦ ?_⟩, fun ⟨R, hR, h⟩ ↦ ⟨|r| * R, mul_pos (abs_pos.mpr hr) hR, fun i ↦ ?_⟩⟩
  · have hi := h i
    rw [barycenter_smul, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs] at hi
    exact eq_div_of_mul_eq (abs_ne_zero.mpr hr) (by linarith)
  · rw [barycenter_smul, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, h i]

/-- Linear-isometry invariance of
`PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`. -/
theorem isCocircularCenteredAtCircleCenter_comp_linearIsometry_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : F →ₗᵢ[ℝ] E) {m : Fin N → ℝ} {q : Fin N → F} :
    IsCocircularCenteredAtCircleCenter m (ι ∘ q) ↔ IsCocircularCenteredAtCircleCenter m q := by
  simp only [isCocircularCenteredAtCircleCenter_iff, isCollisionFree_comp_linearIsometry_iff,
    barycenter_comp_linearIsometry, Function.comp_apply, ← map_sub, ι.norm_map]

/-- Simultaneous permutation invariance of
`PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`. -/
theorem isCocircularCenteredAtCircleCenter_comp_equiv_iff (σ : Fin N ≃ Fin N) {m : Fin N → ℝ}
    {q : Fin N → E} :
    IsCocircularCenteredAtCircleCenter (m ∘ σ) (q ∘ σ) ↔
      IsCocircularCenteredAtCircleCenter m q := by
  simp only [isCocircularCenteredAtCircleCenter_iff, isCollisionFree_comp_equiv_iff,
    barycenter_comp_equiv, Function.comp_apply]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨R, hR, h⟩ ↦ ⟨R, hR, fun i ↦ by simpa using h (σ.symm i)⟩,
      fun ⟨R, hR, h⟩ ↦ ⟨R, hR, fun i ↦ h (σ i)⟩⟩

/-- Nonzero mass-rescaling invariance of
`PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`. -/
theorem isCocircularCenteredAtCircleCenter_smul_mass_iff {c : ℝ} (hc : c ≠ 0) {m : Fin N → ℝ}
    {q : Fin N → E} :
    IsCocircularCenteredAtCircleCenter (c • m) q ↔ IsCocircularCenteredAtCircleCenter m q := by
  simp only [isCocircularCenteredAtCircleCenter_iff, barycenter_smul_mass hc]

/-- Euclidean similarity invariance of
`PaperLib.Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter` when `totalMass m ≠ 0`. -/
theorem IsSimilarConfig.isCocircularCenteredAtCircleCenter_iff {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {q₁ q₂ : Fin N → E} (h : IsSimilarConfig q₁ q₂) :
    IsCocircularCenteredAtCircleCenter m q₁ ↔ IsCocircularCenteredAtCircleCenter m q₂ := by
  rcases isSimilarConfig_iff.mp h with ⟨k, L, v, hk, h⟩
  rw [show q₂ = fun i ↦ (k • (L.toLinearIsometry ∘ q₁)) i + v from funext h,
    isCocircularCenteredAtCircleCenter_add_const_iff hm,
    isCocircularCenteredAtCircleCenter_smul_iff hk.ne',
    isCocircularCenteredAtCircleCenter_comp_linearIsometry_iff]

end CocircularPredicate

/-- Standard regular $N$-gon vertex on the unit circle in `EuclideanSpace ℝ (Fin 2)`:
`regularPolygonVertex N k = (cos(2πk/N), sin(2πk/N))`. -/
noncomputable def regularPolygonVertex (N : ℕ) (k : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k : ℝ) / N), Real.sin (2 * Real.pi * (k : ℝ) / N)]

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.regularPolygonVertex`. -/
lemma regularPolygonVertex_def (N : ℕ) (k : Fin N) :
    regularPolygonVertex N k =
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k : ℝ) / N),
        Real.sin (2 * Real.pi * (k : ℝ) / N)] := by rfl

/-- First coordinate of `PaperLib.Dynamics.NBodyGeometry.regularPolygonVertex`. -/
@[simp, grind =]
lemma regularPolygonVertex_apply_zero (N : ℕ) (k : Fin N) :
    regularPolygonVertex N k 0 = Real.cos (2 * Real.pi * (k : ℝ) / N) := by rfl

/-- Second coordinate of `PaperLib.Dynamics.NBodyGeometry.regularPolygonVertex`. -/
@[simp, grind =]
lemma regularPolygonVertex_apply_one (N : ℕ) (k : Fin N) :
    regularPolygonVertex N k 1 = Real.sin (2 * Real.pi * (k : ℝ) / N) := by rfl

/-- Every standard regular $N$-gon vertex has unit Euclidean norm. -/
lemma regularPolygonVertex_norm (N : ℕ) (k : Fin N) : ‖regularPolygonVertex N k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [regularPolygonVertex, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- The standard regular $N$-gon is collision-free for all `N ≥ 2`. -/
lemma regularPolygonVertex_isCollisionFree {N : ℕ} (hN : 2 ≤ N) :
    IsCollisionFree (regularPolygonVertex N) := by
  rw [isCollisionFree_iff]
  suffices hlt : ∀ {a b : Fin N}, a < b → regularPolygonVertex N a ≠ regularPolygonVertex N b by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    exacts [hlt h, (hlt h).symm]
  intro a b hab heq
  let θ := 2 * Real.pi * (b : ℝ) / N - 2 * Real.pi * (a : ℝ) / N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlt : ((a : ℕ) : ℝ) < b := by exact_mod_cast hab
  have hb : (b : ℝ) < N := by exact_mod_cast b.isLt
  have hθ_pos : 0 < θ := by
    dsimp [θ]; rw [← sub_div, ← mul_sub]
    exact div_pos (mul_pos Real.two_pi_pos (by linarith)) hNpos
  have hθ_lt : θ < 2 * Real.pi := by
    calc θ = 2 * Real.pi * ((b : ℝ) - a) / N := by dsimp [θ]; ring
      _ < 2 * Real.pi * N / N := div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left (by linarith [Nat.cast_nonneg (α := ℝ) a]) Real.two_pi_pos) hNpos
      _ = 2 * Real.pi := mul_div_cancel_right₀ _ hNpos.ne'
  have hcos1 : Real.cos θ = 1 := by
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    have hs := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
    dsimp [θ]; rw [Real.cos_sub]
    simp only [regularPolygonVertex, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc hs
    rw [← hc, ← hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) hθ_lt] at hcos1
  exact hθ_pos.ne' hcos1

/-- A planar $N$-body configuration `q : Fin N → EuclideanSpace ℝ (Fin 2)` is a **regular polygon
configuration** if `2 ≤ N` and `q` is Euclidean-similar to
`PaperLib.Dynamics.NBodyGeometry.regularPolygonVertex N` (in its canonical cyclic vertex labeling,
up to rotation/reflection, positive scaling, and translation). -/
def IsRegularPolygonConfig {N : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  2 ≤ N ∧ IsSimilarConfig (regularPolygonVertex N) q

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsRegularPolygonConfig`. -/
lemma isRegularPolygonConfig_def {N : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsRegularPolygonConfig q = (2 ≤ N ∧ IsSimilarConfig (regularPolygonVertex N) q) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsRegularPolygonConfig`. -/
@[simp, grind =]
lemma isRegularPolygonConfig_iff {N : ℕ} {q : Fin N → EuclideanSpace ℝ (Fin 2)} :
    IsRegularPolygonConfig q ↔ 2 ≤ N ∧ IsSimilarConfig (regularPolygonVertex N) q := by rfl

/-- Every regular polygon configuration is collision-free. -/
lemma IsRegularPolygonConfig.isCollisionFree {N : ℕ} {q : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hq : IsRegularPolygonConfig q) : IsCollisionFree q :=
  hq.2.isCollisionFree_iff.mp (regularPolygonVertex_isCollisionFree hq.1)

/-- Euclidean similarity preserves `PaperLib.Dynamics.NBodyGeometry.IsRegularPolygonConfig`. -/
theorem IsSimilarConfig.isRegularPolygonConfig_iff {N : ℕ}
    {q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin 2)} (h : IsSimilarConfig q₁ q₂) :
    IsRegularPolygonConfig q₁ ↔ IsRegularPolygonConfig q₂ :=
  and_congr_right fun _ ↦ ⟨fun h1 ↦ h1.trans h, fun h2 ↦ h2.trans h.symm⟩

/-- The vector sum of the standard regular $N$-gon vertices vanishes for all `N ≥ 2`. -/
theorem sum_regularPolygonVertex_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ k : Fin N, regularPolygonVertex N k = 0 := by
  have : NeZero N := ⟨by omega⟩
  let θ : ℝ := 2 * Real.pi / N
  let C : ℝ := ∑ k : Fin N, Real.cos ((k : ℝ) * θ)
  let S : ℝ := ∑ k : Fin N, Real.sin ((k : ℝ) * θ)
  let σ : Equiv.Perm (Fin N) := Equiv.addRight (⟨1, by omega⟩ : Fin N)
  have harg : ∀ k : Fin N, Real.cos ((σ k : ℝ) * θ) = Real.cos ((k : ℝ) * θ + θ) ∧
      Real.sin ((σ k : ℝ) * θ) = Real.sin ((k : ℝ) * θ + θ) := fun k ↦ by
    have hval : (σ k).val = (k.val + 1) % N := rfl
    by_cases hlt : k.val + 1 < N
    · simp [show (σ k : Fin N).val = k.val + 1 by rw [hval, Nat.mod_eq_of_lt hlt], add_mul]
    · have hk1 : k.val + 1 = N := by have := k.isLt; omega
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have h2pi : (k : ℝ) * θ + θ = 2 * Real.pi := by
        have hk' : (k : ℝ) + 1 = N := by exact_mod_cast hk1
        dsimp [θ]; rw [← add_one_mul, hk']; field_simp [hNne]
      simp [show (σ k : Fin N).val = 0 by rw [hval, hk1, Nat.mod_self], h2pi]
  have hC : C = C * Real.cos θ - S * Real.sin θ := by
    calc C = ∑ k : Fin N, Real.cos ((σ k : ℝ) * θ) := (Equiv.sum_comp σ _).symm
      _ = ∑ k : Fin N, (Real.cos ((k : ℝ) * θ) * Real.cos θ -
            Real.sin ((k : ℝ) * θ) * Real.sin θ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [(harg k).1, Real.cos_add]
      _ = C * Real.cos θ - S * Real.sin θ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hS : S = S * Real.cos θ + C * Real.sin θ := by
    calc S = ∑ k : Fin N, Real.sin ((σ k : ℝ) * θ) := (Equiv.sum_comp σ _).symm
      _ = ∑ k : Fin N, (Real.sin ((k : ℝ) * θ) * Real.cos θ +
            Real.cos ((k : ℝ) * θ) * Real.sin θ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [(harg k).2, Real.sin_add]
      _ = S * Real.cos θ + C * Real.sin θ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcos_ne : Real.cos θ ≠ 1 := fun h ↦ by
    have hlt : 0 < θ := div_pos Real.two_pi_pos hNpos
    have hgt : θ < 2 * Real.pi :=
      div_lt_self Real.two_pi_pos (by exact_mod_cast (by omega : 1 < N))
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hgt] at h
    exact hlt.ne' h
  have hC' : (1 - Real.cos θ) * C + Real.sin θ * S = 0 := by linarith
  have hS' : -Real.sin θ * C + (1 - Real.cos θ) * S = 0 := by linarith
  have hsq : ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (C ^ 2 + S ^ 2) = 0 := by
    linear_combination ((1 - Real.cos θ) * C + Real.sin θ * S) * hC' +
      (-Real.sin θ * C + (1 - Real.cos θ) * S) * hS'
  have hden_pos : 0 < (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hcos_ne.symm)) (sq_nonneg _)
  have hCS0 : C ^ 2 + S ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left hden_pos.ne'
  have hC0 : C = 0 := by nlinarith [sq_nonneg C, sq_nonneg S]
  have hS0 : S = 0 := by nlinarith [sq_nonneg C, sq_nonneg S]
  ext j; fin_cases j <;> simp only [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply]
  · refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hC0
    change Real.cos (2 * Real.pi * (k : ℝ) / N) = Real.cos ((k : ℝ) * θ); congr 1; dsimp [θ]; ring
  · refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hS0
    change Real.sin (2 * Real.pi * (k : ℝ) / N) = Real.sin ((k : ℝ) * θ); congr 1; dsimp [θ]; ring

/-- Any regular polygon configuration with equal positive masses is co-circular centered at its
center of mass. -/
theorem IsRegularPolygonConfig.isCocircularCenteredAtCircleCenter_const_mass {N : ℕ}
    {q : Fin N → EuclideanSpace ℝ (Fin 2)} (hq : IsRegularPolygonConfig q) {c : ℝ}
    (hc : 0 < c) : IsCocircularCenteredAtCircleCenter (fun _ ↦ c) q := by
  rcases isRegularPolygonConfig_iff.mp hq with ⟨hN, hsim⟩
  rcases isSimilarConfig_iff.mp hsim with ⟨k, L, v, hk, h⟩
  have hm : totalMass (fun _ : Fin N ↦ c) ≠ 0 := totalMass_ne_zero (by omega) fun _ ↦ hc
  have hb0 : barycenter (fun _ ↦ c) (regularPolygonVertex N) = 0 := by
    rw [barycenter_def, ← Finset.smul_sum, sum_regularPolygonVertex_eq_zero hN,
      smul_zero, smul_zero]
  have hb : barycenter (fun _ ↦ c) q = v := by
    rw [show q = fun i ↦ (k • (L.toLinearIsometry ∘ regularPolygonVertex N)) i + v from funext h,
      barycenter_add_const hm, barycenter_smul, barycenter_comp_linearIsometry, hb0, map_zero,
      smul_zero, zero_add]
  exact ⟨(IsSimilarConfig.isCollisionFree_iff hsim).mp
    (regularPolygonVertex_isCollisionFree hN), k, hk, fun i ↦ by
      rw [h i, hb, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hk.le, L.norm_map,
        regularPolygonVertex_norm, mul_one]⟩

/-- **Chenciner's co-circular conjecture** for a fixed body count `N`: every planar $N$-body central
configuration with positive masses whose bodies lie on a common circle centered at the center of
mass must have its bodies at the vertices of a regular $N$-gon (up to index permutation
`σ : Equiv.Perm (Fin N)`) with equal positive masses. -/
def ChencinerCocircularConjectureFor (N : ℕ) : Prop :=
  ∀ (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 2)),
    (∀ i, 0 < m i) → IsCentralConfig m q → IsCocircularCenteredAtCircleCenter m q →
    (∃ σ : Equiv.Perm (Fin N), IsRegularPolygonConfig (q ∘ σ)) ∧ ∃ c : ℝ, 0 < c ∧ ∀ i, m i = c

/-- **Chenciner's co-circular conjecture**:
`PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjectureFor N` holds for all `N ≥ 3`. -/
def ChencinerCocircularConjecture : Prop :=
  ∀ N : ℕ, 3 ≤ N → ChencinerCocircularConjectureFor N

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjectureFor`. -/
lemma chencinerCocircularConjectureFor_def (N : ℕ) :
    ChencinerCocircularConjectureFor N =
      ∀ (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 2)),
        (∀ i, 0 < m i) → IsCentralConfig m q → IsCocircularCenteredAtCircleCenter m q →
        (∃ σ : Equiv.Perm (Fin N), IsRegularPolygonConfig (q ∘ σ)) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ i, m i = c := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjectureFor`. -/
lemma chencinerCocircularConjectureFor_iff {N : ℕ} :
    ChencinerCocircularConjectureFor N ↔
      ∀ (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 2)),
        (∀ i, 0 < m i) → IsCentralConfig m q → IsCocircularCenteredAtCircleCenter m q →
        (∃ σ : Equiv.Perm (Fin N), IsRegularPolygonConfig (q ∘ σ)) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ i, m i = c := by rfl

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjecture`. -/
lemma chencinerCocircularConjecture_def :
    ChencinerCocircularConjecture = ∀ N : ℕ, 3 ≤ N → ChencinerCocircularConjectureFor N := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjecture`. -/
lemma chencinerCocircularConjecture_iff :
    ChencinerCocircularConjecture ↔ ∀ N : ℕ, 3 ≤ N → ChencinerCocircularConjectureFor N := by rfl

/-- Conditional consequence of `PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjectureFor`:
under the conjecture for `N`, no unequal-mass positive tuple `m : Fin N → ℝ` admits a co-circular
planar central configuration centered at its center of mass. -/
theorem ChencinerCocircularConjectureFor.not_exists_cocircular_of_exists_ne_mass {N : ℕ}
    (hconj : ChencinerCocircularConjectureFor N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (hne : ∃ i j : Fin N, m i ≠ m j) :
    ¬ ∃ q : Fin N → EuclideanSpace ℝ (Fin 2),
      IsCentralConfig m q ∧ IsCocircularCenteredAtCircleCenter m q := by
  rintro ⟨q, hcc, hcoc⟩
  obtain ⟨_, _, _, hmc⟩ := hconj m q hm hcc hcoc
  rcases hne with ⟨i, j, hij⟩
  exact hij ((hmc i).trans (hmc j).symm)

private lemma three_sphere_affineIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : Fin 3 → E} (hcf : IsCollisionFree x) {R : ℝ}
    (hx : ∀ k, ‖x k‖ = R) : AffineIndependent ℝ x := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ x 0, Fintype.linearIndependent_iff]
  intro g hg j
  have h10 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hcf.ne (by decide : (1 : Fin 3) ≠ 0))
  have h20 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hcf.ne (by decide : (2 : Fin 3) ≠ 0))
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hcf.ne (by decide : (2 : Fin 3) ≠ 1))
  let g1 := g ⟨1, by decide⟩
  let g2 := g ⟨2, by decide⟩
  have hsum : g1 • (x 1 - x 0) + g2 • (x 2 - x 0) = 0 := by
    have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have h12 : (⟨1, by decide⟩ : {j : Fin 3 // j ≠ 0}) ≠ ⟨2, by decide⟩ := by decide
    simpa [huniv, Finset.sum_pair h12, g1, g2, vsub_eq_sub] using hg
  have hg1_zero : g1 = 0 := by
    by_contra hg1
    let t : ℝ := -g2 / g1
    have hx1 : x 1 = x 0 + t • (x 2 - x 0) := by
      have h1 : g1 • (x 1 - x 0) = (-g2) • (x 2 - x 0) := by
        linear_combination (norm := module) hsum
      have h2 : x 1 - x 0 = t • (x 2 - x 0) := by
        rw [← inv_smul_smul₀ hg1 (x 1 - x 0), h1, smul_smul, show g1⁻¹ * -g2 = t by ring]
      rw [← h2]; abel
    have hnorm2 : ‖x 2‖ ^ 2 = ‖x 0‖ ^ 2 + 2 * ⟪x 0, x 2 - x 0⟫_ℝ + ‖x 2 - x 0‖ ^ 2 := by
      nth_rw 1 [show x 2 = x 0 + (x 2 - x 0) by abel]; rw [norm_add_sq_real]
    have hinner : 2 * ⟪x 0, x 2 - x 0⟫_ℝ = -‖x 2 - x 0‖ ^ 2 := by
      rw [hx 2, hx 0] at hnorm2; linarith
    have hnorm1 : ‖x 1‖ ^ 2 = ‖x 0‖ ^ 2 + t * (t - 1) * ‖x 2 - x 0‖ ^ 2 := by
      rw [hx1, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      linear_combination t * hinner
    rw [hx 1, hx 0] at hnorm1
    have htt : t * (t - 1) = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr h20))
    rcases mul_eq_zero.mp htt with ht0 | ht1
    exacts [h10 (by simp [hx1, ht0]), h21 (by simp [hx1, sub_eq_zero.mp ht1])]
  have hg2_zero : g2 = 0 := by
    rw [hg1_zero, zero_smul, zero_add] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right h20
  rcases j with ⟨j, hj⟩; fin_cases j
  exacts [absurd rfl hj, hg1_zero, hg2_zero]

private lemma regularPolygonVertex_three_val :
    regularPolygonVertex 3 0 = WithLp.toLp 2 ![1, 0] ∧
    regularPolygonVertex 3 1 = WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2] ∧
    regularPolygonVertex 3 2 = WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)] := by
  have h1 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  have h2 : (2 * Real.pi * 2 / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
  refine ⟨by ext j; fin_cases j <;> simp [regularPolygonVertex],
    by ext j; fin_cases j <;> simp [regularPolygonVertex, h1, Real.cos_pi_div_three,
      Real.sin_pi_div_three],
    by ext j; fin_cases j <;> simp [regularPolygonVertex, h2, Real.cos_add_pi,
      Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]⟩

private lemma equilateralTriangle_isRegularPolygonConfig
    {x : Fin 3 → EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R) (hx : ∀ k, ‖x k‖ = R)
    (hsum : x 0 + x 1 + x 2 = 0) (hd : ∀ i j, i ≠ j → ‖x i - x j‖ = Real.sqrt 3 * R) :
    IsRegularPolygonConfig x := by
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦ R⁻¹ • x k
  have hu : ∀ k, ‖u k‖ = 1 := fun k ↦ by
    simp [u, norm_smul, Real.norm_of_nonneg hR.le, hx k, inv_mul_cancel₀ hR.ne']
  have hu0 : u 0 = -(u 1 + u 2) := by
    have husum : u 0 + u 1 + u 2 = 0 := by dsimp [u]; rw [← smul_add, ← smul_add, hsum, smul_zero]
    linear_combination (norm := module) husum
  have hin : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = -(1 / 2 : ℝ) := fun i j hij ↦ by
    have hdist : ‖u i - u j‖ ^ 2 = 3 := by
      rw [show u i - u j = R⁻¹ • (x i - x j) by simp [u, smul_sub], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hd i j hij,
        show R⁻¹ * (Real.sqrt 3 * R) = Real.sqrt 3 by field_simp [hR.ne'],
        Real.sq_sqrt (by norm_num)]
    rw [norm_sub_sq_real, hu i, hu j] at hdist; linarith
  let e₀ := u 0
  let e₁ := (Real.sqrt 3)⁻¹ • (u 1 - u 2)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have he00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu 0, one_pow]
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    dsimp [e₀, e₁]; rw [real_inner_smul_right, inner_sub_right, hin 0 1 (by decide),
      hin 0 2 (by decide)]; ring
  have he10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he01]
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by
    dsimp [e₁]; rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, hu 1, hu 2, hin 1 2 (by decide),
      show (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹ * (1 ^ 2 - 2 * -(1 / 2) + 1 ^ 2)) =
        3 * ((Real.sqrt 3) ^ 2)⁻¹ by ring, hs3]; norm_num
  let L₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ v 0 • e₀ + v 1 • e₁
      map_add' := fun v w ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_add, smul_smul] }
  have hL_norm : ∀ v, ‖L₀ v‖ = ‖v‖ := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    have hl : ⟪L₀ v, L₀ v⟫_ℝ = v 0 ^ 2 + v 1 ^ 2 := by
      change ⟪v 0 • e₀ + v 1 • e₁, v 0 • e₀ + v 1 • e₁⟫_ℝ = v 0 ^ 2 + v 1 ^ 2
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he00, he01, he10, he11]; ring
    have hr : ⟪v, v⟫_ℝ = v 0 ^ 2 + v 1 ^ 2 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    rw [hl, hr]
  let Lli : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := ⟨L₀, hL_norm⟩
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.ofSurjective Lli (LinearMap.surjective_of_injective Lli.injective)
  have hc₁ : (Real.sqrt 3 / 2) • e₁ = (1 / 2 : ℝ) • (u 1 - u 2) := by
    dsimp [e₁]; rw [smul_smul,
      show Real.sqrt 3 / 2 * (Real.sqrt 3)⁻¹ = 1 / 2 by field_simp [hs3_ne]]
  have hLk : ∀ k : Fin 3, L (regularPolygonVertex 3 k) = u k := fun k ↦ by
    change L₀ (regularPolygonVertex 3 k) = u k
    match k with
    | 0 => rw [regularPolygonVertex_three_val.1]
           change (1 : ℝ) • e₀ + (0 : ℝ) • e₁ = u 0; simp [e₀]
    | 1 => rw [regularPolygonVertex_three_val.2.1]
           change (-(1 / 2 : ℝ)) • e₀ + (Real.sqrt 3 / 2) • e₁ = u 1
           rw [hc₁, show e₀ = u 0 from rfl, hu0]; module
    | 2 => rw [regularPolygonVertex_three_val.2.2]
           change (-(1 / 2 : ℝ)) • e₀ + (-(Real.sqrt 3 / 2)) • e₁ = u 2
           rw [show (-(Real.sqrt 3 / 2)) • e₁ = -((Real.sqrt 3 / 2) • e₁) by module,
             hc₁, show e₀ = u 0 from rfl, hu0]; module
  exact ⟨by decide, isSimilarConfig_iff.mpr ⟨R, L, 0, hR, fun k ↦ by
    rw [add_zero, hLk k]; simp [u, smul_smul, mul_inv_cancel₀ hR.ne']⟩⟩

/-- Every co-circular three-body planar central configuration centered at its barycenter is
already in canonical regular-triangle form (`IsRegularPolygonConfig q`, without needing a vertex
relabeling, since $S_3$ acts on the equilateral triangle by orthogonal reflections/rotations) and
has equal positive masses. -/
theorem isRegularPolygonConfig_and_eq_mass_of_cocircular_three {m : Fin 3 → ℝ}
    {q : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hm : ∀ i, 0 < m i) (hcc : IsCentralConfig m q)
    (hcoc : IsCocircularCenteredAtCircleCenter m q) :
    IsRegularPolygonConfig q ∧ ∃ c : ℝ, 0 < c ∧ ∀ i, m i = c := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦ q k - barycenter m q
  have hsum_mx : ∑ k : Fin 3, m k • x k = 0 := sum_smul_sub_barycenter hM q
  obtain ⟨R, hR, hxR⟩ := hcoc.2
  have hcfx : IsCollisionFree x :=
    (isCollisionFree_add_const_iff (-barycenter m q)).mpr hcc.isCollisionFree
  obtain ⟨lam, hlam⟩ := isCentralConfig_iff.mp hcc
  have hlamx : IsCentralConfigWith m x lam := by
    simpa [x, sub_eq_add_neg] using
      (isCentralConfigWith_add_const_iff hM (-barycenter m q)).mpr hlam
  have hpw := (isCentralConfigWith_iff_pairwise hM).mp hlamx
  have haff : AffineIndependent ℝ x := three_sphere_affineIndependent hcfx hxR
  have hcoeff : ∀ k j : Fin 3, j ≠ k → ‖x k - x j‖⁻¹ ^ 3 = lam / totalMass m := fun k j hjk ↦ by
    have hli : LinearIndependent ℝ (fun p : {i : Fin 3 // i ≠ k} ↦ x p.val - x k) := by
      simpa [vsub_eq_sub] using (affineIndependent_iff_linearIndependent_vsub ℝ x k).mp haff
    have hzero : ∀ p : {i : Fin 3 // i ≠ k},
        m p.val * (‖x k - x p.val‖⁻¹ ^ 3 - lam / totalMass m) = 0 := by
      refine Fintype.linearIndependent_iff.mp hli _ ?_
      have hs := hpw.2 k; simp_rw [one_div, ← inv_pow] at hs; rw [← hs]
      exact (Finset.sum_subtype (Finset.univ.erase k) (fun i ↦ by simp [Finset.mem_erase])
        (fun j ↦ (m j * (‖x k - x j‖⁻¹ ^ 3 - lam / totalMass m)) • (x j - x k))).symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hzero ⟨j, hjk⟩)).resolve_left (hm j).ne')
  let d : ℝ := ‖x 0 - x 1‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (hcfx.ne (by decide)))
  have hdist_eq : ∀ i j : Fin 3, i ≠ j → ‖x i - x j‖ = d := fun i j hij ↦ by
    have hpow : (‖x i - x j‖⁻¹) ^ 3 = (d⁻¹) ^ 3 := by
      rw [hcoeff i j hij.symm, ← hcoeff 0 1 (by decide : (1 : Fin 3) ≠ 0)]
    have hdi : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hcfx.ne hij))
    refine inv_injective (by_contra fun hne ↦ ?_)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    exacts [(pow_lt_pow_left₀ hlt (inv_pos.mpr hdi).le (by decide : 3 ≠ 0)).ne hpow,
      (pow_lt_pow_left₀ hlt (inv_pos.mpr hd_pos).le (by decide : 3 ≠ 0)).ne' hpow]
  let α : ℝ := R ^ 2 - d ^ 2 / 2
  have hinner_ne : ∀ i j : Fin 3, i ≠ j → ⟪x i, x j⟫_ℝ = α := fun i j hij ↦ by
    have hsq : ‖x i - x j‖ ^ 2 = d ^ 2 := by rw [hdist_eq i j hij]
    rw [norm_sub_sq_real, hxR i, hxR j] at hsq; dsimp [α]; linarith
  have hinner_self : ∀ i : Fin 3, ⟪x i, x i⟫_ℝ = R ^ 2 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, hxR i]
  have hm_eq : ∀ i : Fin 3, m i = -totalMass m * α / (d ^ 2 / 2) := fun i ↦ by
    have hip : ⟪∑ j : Fin 3, m j • x j, x i⟫_ℝ = 0 := by rw [hsum_mx, inner_zero_left]
    rw [sum_inner] at hip
    have hMsplit : totalMass m - m i = ∑ j ∈ Finset.univ.erase i, m j := by
      rw [totalMass_def, ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)]; ring
    have hsplit : ∑ j : Fin 3, ⟪m j • x j, x i⟫_ℝ = m i * R ^ 2 + (totalMass m - m i) * α := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), real_inner_smul_left,
        hinner_self i, hMsplit, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [real_inner_smul_left, hinner_ne j i (Finset.ne_of_mem_erase hj)]
    have hden : d ^ 2 / 2 ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden (by
      calc m i * (d ^ 2 / 2) = m i * (R ^ 2 - α) := by dsimp [α]; ring
        _ = (m i * R ^ 2 + (totalMass m - m i) * α) - totalMass m * α := by ring
        _ = -totalMass m * α := by rw [← hsplit, hip, zero_sub]; ring)
  have hmc : ∀ i : Fin 3, m i = m 0 := fun i ↦ by rw [hm_eq i, hm_eq 0]
  have hxsum : x 0 + x 1 + x 2 = 0 := (smul_eq_zero.mp (by
    have h2 := hsum_mx; rw [Fin.sum_univ_three, hmc 1, hmc 2, ← smul_add, ← smul_add] at h2
    exact h2)).resolve_left (hm 0).ne'
  have hnorm_sum : ‖x 0 + x 1 + x 2‖ ^ 2 = 9 * R ^ 2 - 3 * d ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, hinner_self, hinner_ne 0 1 (by decide),
      hinner_ne 0 2 (by decide), hinner_ne 1 0 (by decide), hinner_ne 1 2 (by decide),
      hinner_ne 2 0 (by decide), hinner_ne 2 1 (by decide)]; dsimp [α]; ring
  rw [hxsum, norm_zero, sq, mul_zero] at hnorm_sum
  have hd_eq : d = Real.sqrt 3 * R := by
    rw [← sq_eq_sq₀ hd_pos.le (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hsim : IsSimilarConfig x q := isSimilarConfig_iff.mpr
    ⟨1, LinearIsometryEquiv.refl ℝ _, barycenter m q, zero_lt_one, fun i ↦ by simp [x]⟩
  exact ⟨hsim.isRegularPolygonConfig_iff.mp (equilateralTriangle_isRegularPolygonConfig hR hxR hxsum
    fun i j hij ↦ by rw [hdist_eq i j hij, hd_eq]), m 0, hm 0, hmc⟩

/-- **Unconditional $N = 3$ Chenciner theorem**:
`PaperLib.Dynamics.NBodyGeometry.ChencinerCocircularConjectureFor 3` holds unconditionally. -/
theorem chencinerCocircularConjectureFor_three : ChencinerCocircularConjectureFor 3 := by
  intro m q hm hcc hcoc
  obtain ⟨hreg, hmc⟩ := isRegularPolygonConfig_and_eq_mass_of_cocircular_three hm hcc hcoc
  exact ⟨⟨1, by simpa using hreg⟩, hmc⟩

/-- Any $3$-body positive mass tuple with unequal masses admits no co-circular planar central
configuration centered at its barycenter. -/
theorem not_isCocircular_of_exists_ne_mass {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (hne : ∃ i j : Fin 3, m i ≠ m j) :
    ¬ ∃ q : Fin 3 → EuclideanSpace ℝ (Fin 2),
      IsCentralConfig m q ∧ IsCocircularCenteredAtCircleCenter m q := by
  rintro ⟨q, hcc, hcoc⟩
  obtain ⟨_, _, _, hmc⟩ := chencinerCocircularConjectureFor_three m q hm hcc hcoc
  rcases hne with ⟨i, j, hij⟩
  exact hij ((hmc i).trans (hmc j).symm)

end ChencinerCocircular

/-! ### Planar positive and negative witnesses -/

section PlanarWitnesses

private lemma regularPolygonVertex_four_val :
    regularPolygonVertex 4 0 = WithLp.toLp 2 ![1, 0] ∧
    regularPolygonVertex 4 1 = WithLp.toLp 2 ![0, 1] ∧
    regularPolygonVertex 4 2 = WithLp.toLp 2 ![-1, 0] ∧
    regularPolygonVertex 4 3 = WithLp.toLp 2 ![0, -1] := by
  have h1 : (2 * Real.pi / 4 : ℝ) = Real.pi / 2 := by ring
  have h2 : (2 * Real.pi * 2 / 4 : ℝ) = Real.pi := by ring
  have h3 : (2 * Real.pi * 3 / 4 : ℝ) = Real.pi / 2 + Real.pi := by ring
  exact ⟨by ext j; fin_cases j <;> simp [regularPolygonVertex],
    by ext j; fin_cases j <;> simp [regularPolygonVertex, h1],
    by ext j; fin_cases j <;> simp [regularPolygonVertex, h2],
    by ext j; fin_cases j <;> simp [regularPolygonVertex, h3, Real.cos_add_pi, Real.sin_add_pi]⟩

private lemma noncollinear_of_two_vsub {q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (i₀ j₀ i₁ j₁ : Fin 4) (hli : LinearIndependent ℝ ![q i₀ -ᵥ q j₀, q i₁ -ᵥ q j₁]) :
    ¬ Collinear ℝ (Set.range q) := fun hcol ↦ by
  have hle := collinear_iff_finrank_le_one.mp hcol
  have hsub : Submodule.span ℝ (Set.range ![q i₀ -ᵥ q j₀, q i₁ -ᵥ q j₁]) ≤
      vectorSpan ℝ (Set.range q) := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩; fin_cases k
    exacts [vsub_mem_vectorSpan ℝ ⟨i₀, rfl⟩ ⟨j₀, rfl⟩,
      vsub_mem_vectorSpan ℝ ⟨i₁, rfl⟩ ⟨j₁, rfl⟩])
  have h2 : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range ![q i₀ -ᵥ q j₀, q i₁ -ᵥ q j₁])) :=
    by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle2 := h2.trans (Submodule.finrank_mono hsub)
  omega

private lemma mem_openSegment_zero_of_opp {x y : EuclideanSpace ℝ (Fin 2)} (h : y = -x) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ openSegment ℝ x y := by
  rw [openSegment_eq_image]
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [h]; dsimp only; module⟩

private lemma regularPolygonVertex_four_isSequentiallyOrderedConvexQuad :
    IsSequentiallyOrderedConvexQuad (regularPolygonVertex 4) := by
  rw [isSequentiallyOrderedConvexQuad_iff]
  refine ⟨noncollinear_of_two_vsub 0 2 1 3 ?_, ⟨0, mem_openSegment_zero_of_opp ?_,
    mem_openSegment_zero_of_opp ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg i
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp [Fin.sum_univ_two, vsub_eq_sub, regularPolygonVertex_four_val] at hx hy
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases i <;> assumption
  · ext j; fin_cases j <;> simp [regularPolygonVertex_four_val]
  · ext j; fin_cases j <;> simp [regularPolygonVertex_four_val]

private lemma regularPolygonVertex_four_isCentralConfig :
    IsCentralConfig (fun _ : Fin 4 ↦ (1 : ℝ)) (regularPolygonVertex 4) := by
  let v := regularPolygonVertex 4
  have hb : barycenter (fun _ : Fin 4 ↦ (1 : ℝ)) v = 0 := by
    rw [barycenter_def, ← Finset.smul_sum, sum_regularPolygonVertex_eq_zero (by decide),
      smul_zero, smul_zero]
  have hs2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have hs2n : Real.sqrt 2 ≠ 0 := by positivity
  have hnorm : ∀ i j : Fin 4, i ≠ j →
      ‖v i - v j‖ = if (i.val + j.val) % 2 = 0 then 2 else Real.sqrt 2 := fun i j hij ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by split_ifs <;> positivity), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (simp [v, regularPolygonVertex_four_val];
        norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hopp : ∀ a b : Fin 4, v b = -v a →
      (1 / ‖v a - v b‖ ^ 3) • (v b - v a) = (-(1 / 4 : ℝ)) • v a := fun a b hab ↦ by
    have h2 : ‖v a - v b‖ = 2 := by
      rw [hab, show v a - -v a = (2 : ℝ) • v a by module, norm_smul,
        Real.norm_of_nonneg zero_le_two, regularPolygonVertex_norm 4 a, mul_one]
    rw [h2, hab, show -v a - v a = (-2 : ℝ) • v a by module, smul_smul]; norm_num
  have hadj : ∀ a b c : Fin 4, a ≠ b → a ≠ c → (a.val + b.val) % 2 ≠ 0 → (a.val + c.val) % 2 ≠ 0 →
      v b + v c = 0 → (1 / ‖v a - v b‖ ^ 3) • (v b - v a) +
        (1 / ‖v a - v c‖ ^ 3) • (v c - v a) = (-(Real.sqrt 2)⁻¹) • v a :=
    fun a b c hab hac hnb hnc hbc ↦ by
      rw [hnorm a b hab, hnorm a c hac, ite_eq_right_iff.mpr (fun h ↦ absurd h hnb),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnc), ← smul_add,
        show (v b - v a) + (v c - v a) = (v b + v c) - (2 : ℝ) • v a by module,
        hbc, zero_sub, smul_neg, smul_smul, hs2,
        show (1 / (2 * Real.sqrt 2) * 2 : ℝ) = (Real.sqrt 2)⁻¹ by field_simp [hs2n], neg_smul]
  have hsolve : ∀ {a o b c : Fin 4}, a ≠ b → a ≠ c → (a.val + b.val) % 2 ≠ 0 →
      (a.val + c.val) % 2 ≠ 0 →
      v b + v c = 0 → v o = -v a →
      ((1 / ‖v a - v b‖ ^ 3) • (v b - v a) + (1 / ‖v a - v c‖ ^ 3) • (v c - v a)) +
        (1 / ‖v a - v o‖ ^ 3) • (v o - v a) + (1 / 4 + (Real.sqrt 2)⁻¹) • v a = 0 :=
    fun hab hac hnb hnc hbc ho ↦ by rw [hadj _ _ _ hab hac hnb hnc hbc, hopp _ _ ho]; module
  have hv20 : v 2 = -v 0 := by ext t; fin_cases t <;> simp [v, regularPolygonVertex_four_val]
  have hv31 : v 3 = -v 1 := by ext t; fin_cases t <;> simp [v, regularPolygonVertex_four_val]
  have hsum02 : v 0 + v 2 = 0 := by rw [hv20, add_neg_cancel]
  have hsum13 : v 1 + v 3 = 0 := by rw [hv31, add_neg_cancel]
  have hk : ∀ k : Fin 4, newtonianGrad (fun _ ↦ 1) v k +
      (1 / 4 + (Real.sqrt 2)⁻¹) • (v k - 0) = 0 := fun k ↦ by
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four, sub_zero]
    have h00 : ∀ a : Fin 4, (1 / ‖v a - v a‖ ^ 3) • (v a - v a) = 0 := fun _ ↦ by simp
    match k with
    | 0 => have h := hsolve (a := 0) (o := 2) (b := 1) (c := 3) (by decide) (by decide)
             (by decide) (by decide) hsum13 hv20; rw [← h, h00 0]; module
    | 1 => have h := hsolve (a := 1) (o := 3) (b := 0) (c := 2) (by decide) (by decide)
             (by decide) (by decide) hsum02 hv31; rw [← h, h00 1]; module
    | 2 => have h := hsolve (a := 2) (o := 0) (b := 1) (c := 3) (by decide) (by decide)
             (by decide) (by decide) hsum13 (by rw [hv20, neg_neg]); rw [← h, h00 2]; module
    | 3 => have h := hsolve (a := 3) (o := 1) (b := 0) (c := 2) (by decide) (by decide)
             (by decide) (by decide) hsum02 (by rw [hv31, neg_neg]); rw [← h, h00 3]; module
  exact isCentralConfig_iff.mpr ⟨1 / 4 + (Real.sqrt 2)⁻¹, isCentralConfigWith_iff.mpr
    ⟨regularPolygonVertex_isCollisionFree (by decide), fun k ↦ by rw [hb]; exact hk k⟩⟩

/-- Positive planar four-body witness: the equal-mass regular square `regularPolygonVertex 4` is
simultaneously a Dziobek central configuration, strictly convex, sequentially ordered, and
co-circular centered at its center of mass. -/
theorem exists_planar_four_convex_cocircular_centralConfig :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < m i) ∧ IsDziobekCentralConfig m q ∧ IsStrictlyConvexConfig q ∧
      IsSequentiallyOrderedConvexQuad q ∧ IsCocircularCenteredAtCircleCenter m q := by
  let m : Fin 4 → ℝ := fun _ ↦ 1
  have hm : totalMass m ≠ 0 := by simp [totalMass_def, m]
  have hord := regularPolygonVertex_four_isSequentiallyOrderedConvexQuad
  have hreg : IsRegularPolygonConfig (regularPolygonVertex 4) := ⟨by decide, isSimilarConfig_refl _⟩
  exact ⟨m, regularPolygonVertex 4, fun _ ↦ zero_lt_one,
    (isDziobekCentralConfig_fin_four_euclideanSpace_iff hm).mpr
      ⟨regularPolygonVertex_four_isCentralConfig, hord.not_collinear⟩,
    hord.isStrictlyConvexConfig, hord,
    hreg.isCocircularCenteredAtCircleCenter_const_mass zero_lt_one⟩

/-- Negative witness separating strict convexity and relabeled regular polygons from sequential
ordering and cyclic `PaperLib.Dynamics.NBodyGeometry.IsRegularPolygonConfig`: swapping two adjacent
vertices of the equal-mass regular square produces a co-circular Dziobek central configuration
satisfying `∃ σ, IsRegularPolygonConfig (q ∘ σ)` while failing both
`IsSequentiallyOrderedConvexQuad q` and `IsRegularPolygonConfig q`. -/
theorem exists_strictlyConvex_not_isSequentiallyOrderedConvexQuad :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < m i) ∧ IsDziobekCentralConfig m q ∧ IsStrictlyConvexConfig q ∧
      IsCocircularCenteredAtCircleCenter m q ∧ ¬ IsSequentiallyOrderedConvexQuad q ∧
      ¬ IsRegularPolygonConfig q ∧ ∃ σ : Equiv.Perm (Fin 4), IsRegularPolygonConfig (q ∘ σ) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let m : Fin 4 → ℝ := fun _ ↦ 1
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := regularPolygonVertex 4 ∘ σ
  have hm : totalMass m ≠ 0 := by simp [totalMass_def, m]
  have hord := regularPolygonVertex_four_isSequentiallyOrderedConvexQuad
  have hreg4 : IsRegularPolygonConfig (regularPolygonVertex 4) :=
    ⟨by decide, isSimilarConfig_refl _⟩
  have hnc : ¬ Collinear ℝ (Set.range q) := by
    simpa [q, Function.Surjective.range_comp σ.surjective] using hord.not_collinear
  have hnot_ord : ¬ IsSequentiallyOrderedConvexQuad q := by
    intro hordq
    rcases isSequentiallyOrderedConvexQuad_iff.mp hordq with ⟨_, p, hp02, hp13⟩
    rw [openSegment_eq_image] at hp02 hp13
    rcases hp02 with ⟨s, _, hs⟩
    rcases hp13 with ⟨t, _, ht⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
    simp [q, σ, regularPolygonVertex_four_val, Equiv.swap_apply_of_ne_of_ne,
      Equiv.swap_apply_right, Equiv.swap_apply_left] at h0 h1 h2 h3
    linarith
  have hnot_reg : ¬ IsRegularPolygonConfig q := fun ⟨_, hsim⟩ ↦
    hnot_ord (hsim.isSequentiallyOrderedConvexQuad_iff.mp hord)
  have hcoc4 : IsCocircularCenteredAtCircleCenter m (regularPolygonVertex 4) :=
    hreg4.isCocircularCenteredAtCircleCenter_const_mass zero_lt_one
  have hcoc : IsCocircularCenteredAtCircleCenter m q :=
    (isCocircularCenteredAtCircleCenter_comp_equiv_iff (m := m) (q := regularPolygonVertex 4) σ).mpr
      hcoc4
  have hperm : q ∘ ⇑σ.symm = regularPolygonVertex 4 := funext fun i ↦ by simp [q]
  have hreg_perm : IsRegularPolygonConfig (q ∘ ⇑σ.symm) := by rw [hperm]; exact hreg4
  have hdz : IsDziobekCentralConfig m q :=
    (isDziobekCentralConfig_fin_four_euclideanSpace_iff hm).mpr
      ⟨(isCentralConfig_comp_equiv_iff (m := m) (q := regularPolygonVertex 4) σ).mpr
        regularPolygonVertex_four_isCentralConfig, hnc⟩
  have hsc : IsStrictlyConvexConfig q :=
    (isStrictlyConvexConfig_comp_equiv_iff σ (regularPolygonVertex 4)).mpr
      hord.isStrictlyConvexConfig
  exact ⟨m, q, fun _ ↦ zero_lt_one, hdz, hsc, hcoc, hnot_ord, hnot_reg, ⟨σ.symm, hreg_perm⟩⟩

/-- Negative witness separating Dziobek central configurations from strict convexity and
co-circularity: an equilateral triangle with an equal fourth mass at its center is a planar
$4$-body Dziobek central configuration that is neither strictly convex nor co-circular. -/
theorem exists_dziobekCentralConfig_not_isStrictlyConvex_not_isCocircular :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < m i) ∧ IsDziobekCentralConfig m q ∧ ¬ IsStrictlyConvexConfig q ∧
      ¬ IsCocircularCenteredAtCircleCenter m q := by
  let u := regularPolygonVertex 3
  let m : Fin 4 → ℝ := fun _ ↦ 1
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![u 0, u 1, u 2, 0]
  have hm : totalMass m ≠ 0 := by simp [totalMass_def, m]
  have hsum3 : u 0 + u 1 + u 2 = 0 := by
    simpa [Fin.sum_univ_three] using sum_regularPolygonVertex_eq_zero (N := 3) (by decide)
  have hb : barycenter m q = 0 := by
    rw [barycenter_def, show (∑ i : Fin 4, m i • q i) = 0 by
      rw [Fin.sum_univ_four]; simp [m, q, hsum3], smul_zero]
  have hcf3 := regularPolygonVertex_isCollisionFree (N := 3) (by decide)
  have hnz : ∀ i : Fin 3, u i ≠ 0 := fun i h ↦
    one_ne_zero (by rw [← regularPolygonVertex_norm 3 i]; simp [u, h])
  have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [q] <;> first
      | exact absurd rfl hab | exact hcf3.ne (by decide) | exact hnz _ | exact (hnz _).symm
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdist3 : ∀ i j : Fin 3, i ≠ j → ‖u i - u j‖ = Real.sqrt 3 := fun i j hij ↦ by
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      revert hij; revert i j; decide
    have hsum_ijk : u i + u j = -u k := by
      have h3 : u i + u j + u k = 0 := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first | exact absurd rfl hij | exact absurd rfl hki | exact absurd rfl hkj |
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
              linear_combination (norm := module) hsum3)
      linear_combination (norm := module) h3
    have hp : ‖u i + u j‖ ^ 2 + ‖u i - u j‖ ^ 2 = 2 * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    rw [hsum_ijk, norm_neg, regularPolygonVertex_norm, regularPolygonVertex_norm,
      regularPolygonVertex_norm] at hp
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hs3]; linarith
  have hs3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3]
  have hs3n : Real.sqrt 3 ≠ 0 := by positivity
  have hk : ∀ i : Fin 3, newtonianGrad m q i.castSucc +
      ((Real.sqrt 3)⁻¹ + 1) • (q i.castSucc - barycenter m q) = 0 := fun i ↦ by
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_castSucc, hb, sub_zero]
    have hsum_cast : (∑ j : Fin 3,
        (m j.castSucc / ‖q i.castSucc - q j.castSucc‖ ^ 3) • (q j.castSucc - q i.castSucc)) =
        (1 / Real.sqrt 3 ^ 3) • ∑ j : Fin 3, (u j - u i) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hqji : q j.castSucc = u j := by fin_cases j <;> rfl
        have hqii : q i.castSucc = u i := by fin_cases i <;> rfl
        rw [hqji, hqii, show m j.castSucc = 1 from rfl, hdist3 i j (Ne.symm hji)]
    have hqi : q i.castSucc = u i := by fin_cases i <;> rfl
    have hsum_ui : ∑ j : Fin 3, (u j - u i) = -((3 : ℝ) • u i) := by
      rw [Fin.sum_univ_three]; linear_combination (norm := module) hsum3
    rw [hsum_cast, hsum_ui, show q (Fin.last 3) = 0 from rfl, show m (Fin.last 3) = 1 from rfl,
      hqi, sub_zero, regularPolygonVertex_norm 3 i, one_pow, div_one, zero_sub, one_smul,
      smul_neg, smul_smul, ← neg_smul, ← neg_one_smul ℝ (u i), ← add_smul, ← add_smul,
      show -(1 / Real.sqrt 3 ^ 3 * 3) + -1 + ((Real.sqrt 3)⁻¹ + 1) = 0 by
        rw [hs3c]; field_simp [hs3n]; ring, zero_smul]
  have hk3 : newtonianGrad m q 3 + ((Real.sqrt 3)⁻¹ + 1) • (q 3 - barycenter m q) = 0 := by
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four, hb, sub_zero]
    simp [q, m, u, regularPolygonVertex_norm 3, hsum3]
  have hcc : IsCentralConfig m q := isCentralConfig_iff.mpr ⟨(Real.sqrt 3)⁻¹ + 1,
    isCentralConfigWith_iff.mpr ⟨hcf,
      fun k ↦ match k with | 0 => hk 0 | 1 => hk 1 | 2 => hk 2 | 3 => hk3⟩⟩
  have hnc : ¬ Collinear ℝ (Set.range q) := noncollinear_of_two_vsub 0 3 1 3 (by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hx : g 0 * 1 + g 1 * -(1 / 2 : ℝ) = 0 := by
      simpa [Fin.sum_univ_two, vsub_eq_sub, q, u, regularPolygonVertex_three_val] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have hy : g 1 * (Real.sqrt 3 / 2) = 0 := by
      simpa [Fin.sum_univ_two, vsub_eq_sub, q, u, regularPolygonVertex_three_val] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hy).resolve_right (by positivity)
    have hg0 : g 0 = 0 := by linarith
    fin_cases i <;> assumption)
  have hnot_sc : ¬ IsStrictlyConvexConfig q := fun hsc ↦ by
    have h0 : q 3 = (1 / 3 : ℝ) • q 0 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • q 1 + (1 / 2 : ℝ) • q 2) := by
      rw [show q 3 = 0 from rfl, show q 0 = u 0 from rfl, show q 1 = u 1 from rfl,
        show q 2 = u 2 from rfl, show (1 / 3 : ℝ) • u 0 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • u 1 +
          (1 / 2 : ℝ) • u 2) = (1 / 3 : ℝ) • (u 0 + u 1 + u 2) by module, hsum3, smul_zero]
    let C := convexHull ℝ (q '' (Set.univ \ {3}))
    have hC : Convex ℝ C := convex_convexHull ℝ _
    exact hsc.notMem_convexHull 3 (h0 ▸ hC (subset_convexHull ℝ _ ⟨0, by simp, rfl⟩)
      (hC (subset_convexHull ℝ _ ⟨1, by simp, rfl⟩) (subset_convexHull ℝ _ ⟨2, by simp, rfl⟩)
        (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num))
  have hnot_coc : ¬ IsCocircularCenteredAtCircleCenter m q := by
    rintro ⟨_, R, hR, hR_eq⟩; have h3 := hR_eq 3; simp [hb, q] at h3; linarith
  exact ⟨m, q, fun _ ↦ zero_lt_one,
    (isDziobekCentralConfig_fin_four_euclideanSpace_iff hm).mpr ⟨hcc, hnc⟩, hnot_sc, hnot_coc⟩

/-- Negative witness for `PaperLib.Dynamics.NBodyGeometry.IsRegularPolygonConfig`: an elongated
convex diamond with diagonals of lengths $4$ and $2$ is strictly convex and sequentially ordered,
yet not similar to the regular square. -/
theorem exists_isStrictlyConvex_not_isRegularPolygonConfig :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsStrictlyConvexConfig q ∧ IsSequentiallyOrderedConvexQuad q ∧
      ¬ IsRegularPolygonConfig q := by
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![-1, 0],
      WithLp.toLp 2 ![0, -2], WithLp.toLp 2 ![1, 0]]
  have hord : IsSequentiallyOrderedConvexQuad q := by
    rw [isSequentiallyOrderedConvexQuad_iff]
    refine ⟨noncollinear_of_two_vsub 3 1 0 2 ?_, ⟨0, mem_openSegment_zero_of_opp ?_,
      mem_openSegment_zero_of_opp ?_⟩⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg i
      have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
      have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
      simp [Fin.sum_univ_two, vsub_eq_sub, q] at hx hy
      have hg0 : g 0 = 0 := by linarith
      have hg1 : g 1 = 0 := by linarith
      fin_cases i <;> assumption
    · ext j; fin_cases j <;> simp [q]
    · ext j; fin_cases j <;> simp [q]
  refine ⟨q, hord.isStrictlyConvexConfig, hord, ?_⟩
  intro hreg
  rcases isRegularPolygonConfig_iff.mp hreg with ⟨_, hsim⟩
  rcases isSimilarConfig_iff.mp hsim with ⟨k, L, v, hk, h⟩
  have hnorm2 : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y ↦ by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h02 : ‖q 0 - q 2‖ = 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hnorm2]; norm_num [q, PiLp.toLp_apply]
  have h13 : ‖q 1 - q 3‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, hnorm2]; norm_num [q, PiLp.toLp_apply]
  have hr02 : ‖regularPolygonVertex 4 0 - regularPolygonVertex 4 2‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, hnorm2]
    norm_num [regularPolygonVertex_four_val, PiLp.toLp_apply]
  have hr13 : ‖regularPolygonVertex 4 1 - regularPolygonVertex 4 3‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, hnorm2]
    norm_num [regularPolygonVertex_four_val, PiLp.toLp_apply]
  have hsim : ∀ i j, ‖q i - q j‖ = k * ‖regularPolygonVertex 4 i - regularPolygonVertex 4 j‖ :=
    fun i j ↦ by
      rw [h i, h j, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
        Real.norm_of_nonneg hk.le, L.norm_map]
  have hs02 := hsim 0 2
  have hs13 := hsim 1 3
  rw [h02, hr02] at hs02
  rw [h13, hr13] at hs13
  linarith

end PlanarWitnesses

end PaperLib.Dynamics.NBodyGeometry
