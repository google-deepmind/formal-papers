module

public import PaperLib.Algebra.MVAlgebra.Representation
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Rational Polytopes, Rational Polyhedra, and Rational Weyl–Minkowski Duality

Formalizes rational polytopes (`McNaughton.IsRationalPolytope`, `IsRationalPolytopeCube`) and
rational polyhedra (`McNaughton.IsRationalPolyhedron`, `IsRationalPolyhedronCube`) inside the unit
cube `[0, 1]^n`, proves the rational Weyl–Minkowski theorem equating V-polytopes/V-polyhedra with
H-presentations `PolyhedronOfForms S` (and finite unions thereof) for every `n : ℕ` (including
`n = 0`), establishes closure under intersections, unions, and convex hulls, and supplies positive
and negative unit-interval witnesses.

## Main declarations

- `McNaughton.ratCubePoint`, `McNaughton.ratUnitCubePoint`: rational points in `Fin n → ℝ` and
  `Fin n → unitInterval`.
- `McNaughton.IsRationalPolytope`, `McNaughton.IsRationalPolyhedron`,
  `McNaughton.IsRationalPolytopeCube`, `McNaughton.IsRationalPolyhedronCube`: rational polytopes
  and rational polyhedra in `unitCube n` and `Fin n → unitInterval`.
- `McNaughton.isRationalPolytope_iff_exists_polyhedronOfForms`,
  `McNaughton.isRationalPolyhedron_iff_exists_finset_polyhedronOfForms`,
  `McNaughton.isRationalPolytope_iff_compact_convex_polyhedron`: rational Weyl–Minkowski duality
  for all `n : ℕ`.
- `McNaughton.IsRationalPolyhedron.convexHull_isRationalPolytope`,
  `McNaughton.IsRationalPolyhedronCube.convexHull_isRationalPolytopeCube`,
  `McNaughton.subset_preimage_convexHull_unitCube`: the real convex hull of a rational polyhedron
  is a rational polytope containing the original polyhedron.
- `McNaughton.isRationalPolytopeCube_iff_exists_polyhedronOfForms`,
  `McNaughton.isRationalPolyhedronCube_iff_exists_finset_polyhedronOfForms`,
  `McNaughton.isRationalPolytopeCube_iff_compact_convex_polyhedron`,
  `McNaughton.IsRationalPolytopeCube.isCompact`, `McNaughton.IsRationalPolyhedronCube.isCompact`,
  `McNaughton.IsRationalPolyhedronCube.union`, `McNaughton.IsRationalPolyhedronCube.inter`:
  unit-cube H-representations and closure properties.
- `McNaughton.isRationalPolytopeCube_half_unitInterval`,
  `McNaughton.isRationalPolyhedronCube_two_points`,
  `McNaughton.not_isRationalPolytopeCube_two_points`,
  `McNaughton.exists_singleton_not_isRationalPolyhedronCube`,
  `McNaughton.not_isRationalPolyhedronCube_open_half`: positive and negative witnesses.

## References

* Tommaso Flaminio, Sara Ugolini, *Encoding de Finetti's coherence within Lukasiewicz logic and
  MV-algebras*, arXiv:2303.06963 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace McNaughton

section RationalCubePoints

/-- Real point in `Fin n → ℝ` obtained by embedding a rational tuple `q : Fin n → ℚ`. -/
def ratCubePoint {n : ℕ} (q : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (q i : ℝ)

/-- Definitional unfolding of `McNaughton.ratCubePoint`. -/
theorem ratCubePoint_def {n : ℕ} (q : Fin n → ℚ) : ratCubePoint q = fun i ↦ (q i : ℝ) := rfl

@[simp, grind =] theorem ratCubePoint_apply {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    ratCubePoint q i = (q i : ℝ) := rfl

/-- `ratCubePoint` embeds `Fin n → ℚ` injectively into `Fin n → ℝ`. -/
theorem ratCubePoint_injective (n : ℕ) : Function.Injective (@ratCubePoint n) :=
  fun _ _ h ↦ funext fun i ↦ Rat.cast_injective (congrFun h i)

/-- Membership of `ratCubePoint q` in `unitCube n` reduces to rational coordinate bounds. -/
theorem ratCubePoint_mem_unitCube_iff {n : ℕ} {q : Fin n → ℚ} :
    ratCubePoint q ∈ unitCube n ↔ ∀ i : Fin n, 0 ≤ q i ∧ q i ≤ 1 := by
  simp only [mem_unitCube_iff, ratCubePoint_apply]
  exact forall_congr' fun i ↦ ⟨fun ⟨h0, h1⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨Rat.cast_nonneg.mpr h0, by exact_mod_cast h1⟩⟩

/-- Unit-interval point associated via `unitCubeEquiv` to `q : Fin n → Set.Icc (0 : ℚ) 1`. -/
def ratUnitCubePoint {n : ℕ} (q : Fin n → Set.Icc (0 : ℚ) 1) : Fin n → unitInterval :=
  unitCubeEquiv.symm ⟨ratCubePoint fun i ↦ (q i : ℚ),
    ratCubePoint_mem_unitCube_iff.mpr fun i ↦ (q i).property⟩

/-- Definitional unfolding of `McNaughton.ratUnitCubePoint`. -/
theorem ratUnitCubePoint_def {n : ℕ} (q : Fin n → Set.Icc (0 : ℚ) 1) :
    ratUnitCubePoint q = unitCubeEquiv.symm ⟨ratCubePoint fun i ↦ (q i : ℚ),
      ratCubePoint_mem_unitCube_iff.mpr fun i ↦ (q i).property⟩ := rfl

@[simp, grind =] theorem coe_ratUnitCubePoint_apply {n : ℕ} (q : Fin n → Set.Icc (0 : ℚ) 1)
    (i : Fin n) : ((ratUnitCubePoint q i : unitInterval) : ℝ) = ((q i : ℚ) : ℝ) := rfl

/-- Real-vector coercion of `unitCubeEquiv (ratUnitCubePoint q)`. -/
theorem coe_unitCubeEquiv_ratUnitCubePoint {n : ℕ}
    (q : Fin n → Set.Icc (0 : ℚ) 1) :
    ((unitCubeEquiv (ratUnitCubePoint q) : unitCube n) : Fin n → ℝ) =
      ratCubePoint fun i ↦ (q i : ℚ) := rfl

end RationalCubePoints

section RationalPolyhedraDefs

/-- A subset `P ⊆ [0, 1]^n` is a *rational polytope* if `P ⊆ unitCube n` and `P` is the real
convex hull of finitely many rational points `ratCubePoint '' V`. -/
def IsRationalPolytope (n : ℕ) (P : Set (Fin n → ℝ)) : Prop :=
  P ⊆ unitCube n ∧
    ∃ V : Finset (Fin n → ℚ), P = convexHull ℝ (ratCubePoint '' (V : Set (Fin n → ℚ)))

/-- Definitional unfolding of `McNaughton.IsRationalPolytope`. -/
theorem isRationalPolytope_def (n : ℕ) (P : Set (Fin n → ℝ)) :
    IsRationalPolytope n P = (P ⊆ unitCube n ∧
      ∃ V : Finset (Fin n → ℚ), P = convexHull ℝ (ratCubePoint '' (V : Set (Fin n → ℚ)))) := rfl

/-- Characterization of `McNaughton.IsRationalPolytope`. -/
theorem isRationalPolytope_iff {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsRationalPolytope n P ↔ P ⊆ unitCube n ∧
      ∃ V : Finset (Fin n → ℚ), P = convexHull ℝ (ratCubePoint '' (V : Set (Fin n → ℚ))) := Iff.rfl

/-- Every rational polytope in `Fin n → ℝ` lies inside `unitCube n`. -/
theorem IsRationalPolytope.subset_unitCube {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRationalPolytope n P) : P ⊆ unitCube n := hP.1

/-- A subset `P ⊆ [0, 1]^n` is a *rational polyhedron* if `P ⊆ unitCube n` and `P` is a finite
union of rational polytopes. -/
def IsRationalPolyhedron (n : ℕ) (P : Set (Fin n → ℝ)) : Prop :=
  P ⊆ unitCube n ∧ ∃ F : Finset (Finset (Fin n → ℚ)),
    P = ⋃ V ∈ F, convexHull ℝ (ratCubePoint '' (V : Set (Fin n → ℚ)))

/-- Definitional unfolding of `McNaughton.IsRationalPolyhedron`. -/
theorem isRationalPolyhedron_def (n : ℕ) (P : Set (Fin n → ℝ)) :
    IsRationalPolyhedron n P = (P ⊆ unitCube n ∧ ∃ F : Finset (Finset (Fin n → ℚ)),
      P = ⋃ V ∈ F, convexHull ℝ (ratCubePoint '' (V : Set (Fin n → ℚ)))) := rfl

/-- Characterization of `McNaughton.IsRationalPolyhedron`. -/
theorem isRationalPolyhedron_iff {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsRationalPolyhedron n P ↔ P ⊆ unitCube n ∧ ∃ F : Finset (Finset (Fin n → ℚ)),
      P = ⋃ V ∈ F, convexHull ℝ (ratCubePoint '' (V : Set (Fin n → ℚ))) := Iff.rfl

/-- Every rational polyhedron in `Fin n → ℝ` lies inside `unitCube n`. -/
theorem IsRationalPolyhedron.subset_unitCube {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRationalPolyhedron n P) : P ⊆ unitCube n := hP.1

end RationalPolyhedraDefs

section WeylMinkowskiHelpers

private def dualOfCoeffs {n : ℕ} (c₀ : ℚ) (c : Fin n → ℚ) :
    Module.Dual ℚ ((Fin n → ℚ) × ℚ) where
  toFun p := c₀ * p.2 + ∑ i : Fin n, c i * p.1 i
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma dualOfCoeffs_apply {n : ℕ} (c₀ : ℚ) (c : Fin n → ℚ) (p : (Fin n → ℚ) × ℚ) :
    dualOfCoeffs c₀ c p = c₀ * p.2 + ∑ i : Fin n, c i * p.1 i := rfl

private def evalDualReal {n : ℕ} (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) (x : Fin n → ℝ) : ℝ :=
  (φ (0, 1) : ℝ) + ∑ i : Fin n, (φ (Pi.single i 1, 0) : ℝ) * x i

private lemma evalDualReal_dualOfCoeffs {n : ℕ} (c₀ : ℚ) (c : Fin n → ℚ) (x : Fin n → ℝ) :
    evalDualReal (dualOfCoeffs c₀ c) x = (c₀ : ℝ) + ∑ i : Fin n, (c i : ℝ) * x i := by
  simp only [evalDualReal, dualOfCoeffs_apply, mul_one, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, mul_ite, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma evalDualReal_rat {n : ℕ} (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) (q : Fin n → ℚ) :
    evalDualReal φ (ratCubePoint q) = (φ (q, 1) : ℝ) := by
  have hdecomp : (q, (1 : ℚ)) = ((0 : Fin n → ℚ), (1 : ℚ)) +
      ∑ i : Fin n, q i • (Pi.single (M := fun _ : Fin n ↦ ℚ) i 1, (0 : ℚ)) := by
    apply Prod.ext
    · ext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_rhs => rw [hdecomp, map_add, map_sum]
  simp only [evalDualReal, ratCubePoint_apply, map_smul, smul_eq_mul, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma evalDualReal_nonneg_of_mem_hull {n : ℕ}
    {F : Finset (Module.Dual ℚ ((Fin n → ℚ) × ℚ))} {ℓ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)}
    (hℓ : ℓ ∈ PointedCone.hull ℚ (F : Set (Module.Dual ℚ ((Fin n → ℚ) × ℚ))))
    {x : Fin n → ℝ} (hF : ∀ φ ∈ F, 0 ≤ evalDualReal φ x) : 0 ≤ evalDualReal ℓ x := by
  induction hℓ using Submodule.span_induction with
  | mem φ hφ => exact hF φ hφ
  | zero => simp [evalDualReal]
  | add φ ψ _ _ hφ hψ =>
    have hadd : evalDualReal (φ + ψ) x = evalDualReal φ x + evalDualReal ψ x := by
      simp only [evalDualReal, LinearMap.add_apply, Rat.cast_add, add_mul,
        Finset.sum_add_distrib]
      ring
    rw [hadd]; exact add_nonneg hφ hψ
  | smul c φ _ hφ =>
    have hsm : evalDualReal ((c : ℚ) • φ) x = (c : ℝ) * evalDualReal φ x := by
      simp only [evalDualReal, LinearMap.smul_apply, smul_eq_mul, Rat.cast_mul, mul_add,
        Finset.mul_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by ring)
    change 0 ≤ evalDualReal ((c : ℚ) • φ) x; rw [hsm]
    exact mul_nonneg (Rat.cast_nonneg.mpr c.val_nonneg) hφ

private lemma mem_hull_of_forall_dual_nonneg {W : Type*} [AddCommGroup W] [Module ℚ W]
    [Module.Finite ℚ W] (E : Finset (Module.Dual ℚ W)) (ℓ : Module.Dual ℚ W)
    (hℓ : ∀ w ∈ PointedCone.dual LinearMap.id (E : Set (Module.Dual ℚ W)), 0 ≤ ℓ w) :
    ℓ ∈ PointedCone.hull ℚ (E : Set (Module.Dual ℚ W)) := by
  let D : PointedCone ℚ (Module.Dual ℚ W) := PointedCone.hull ℚ (E : Set (Module.Dual ℚ W))
  have hDFG : D.FG := Submodule.fg_span E.finite_toSet
  change ℓ ∈ D; rw [← hDFG.cone_dual_dual_flip_id]; intro Φ hΦ
  let w := (Module.evalEquiv ℚ W).symm Φ
  have hw : w ∈ PointedCone.dual LinearMap.id (E : Set (Module.Dual ℚ W)) := fun f hf ↦ by
    have hΦf := hΦ (Submodule.subset_span hf); change 0 ≤ Φ f at hΦf
    rwa [← Module.apply_evalEquiv_symm_apply ℚ W f Φ] at hΦf
  have hℓw := hℓ w hw; change 0 ≤ Φ ℓ; rwa [← Module.apply_evalEquiv_symm_apply ℚ W ℓ Φ]

private lemma dual_nonneg_of_hull_finset {W : Type*} [AddCommGroup W] [Module ℚ W]
    (G : Finset W) (ℓ : Module.Dual ℚ W) (hG : ∀ g ∈ G, 0 ≤ ℓ g) :
    ∀ z ∈ PointedCone.hull ℚ (G : Set W), 0 ≤ ℓ z := fun z hz ↦ by
  induction hz using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_nonneg h1 h2
  | smul c _ _ h1 =>
    change 0 ≤ ℓ ((c : ℚ) • _); rw [map_smul, smul_eq_mul]
    exact mul_nonneg (Rat.cast_nonneg.mpr c.val_nonneg) h1

private lemma exists_rat_separating_of_notMem_convexHull {n : ℕ}
    {V : Finset (Fin n → ℚ)} (hV : V.Nonempty) (hV_cube : ∀ v ∈ V, ratCubePoint v ∈ unitCube n)
    {x : Fin n → ℝ} (hx_cube : x ∈ unitCube n)
    (hx_not : x ∉ convexHull ℝ (ratCubePoint '' (V : Set (Fin n → ℚ)))) :
    ∃ (q : Fin n → ℚ) (uQ : ℚ), (∀ v ∈ V, ∑ i : Fin n, (q i : ℝ) * (v i : ℝ) < (uQ : ℝ)) ∧
        (uQ : ℝ) < ∑ i : Fin n, (q i : ℝ) * x i := by
  have hK_cl := (V.finite_toSet.image ratCubePoint).isClosed_convexHull ℝ
  obtain ⟨L, u, hLu, huLx⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hK_cl hx_not
  let a : Fin n → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq (y : Fin n → ℝ) : L y = ∑ i : Fin n, a i * y i := by
    conv_lhs => rw [pi_eq_sum_univ y]
    simp only [map_sum, map_smul, smul_eq_mul, a]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : (fun j : Fin n ↦ if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [hs, mul_comm]
  let δ := min (L x - u) (V.inf' hV fun v ↦ u - L (ratCubePoint v))
  have hδ : 0 < δ := lt_min (sub_pos.mpr huLx)
    ((Finset.lt_inf'_iff _).mpr fun v hv ↦ sub_pos.mpr (hLu _ (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)))
  let ε := δ / ((n : ℝ) + 2); have hε : 0 < ε := div_pos hδ (by positivity)
  choose q hq using fun i : Fin n ↦ exists_rat_btwn (by linarith : a i - ε < a i + ε)
  obtain ⟨uQ, huQ_lo, huQ_hi⟩ := exists_rat_btwn (by linarith : u - ε < u + ε)
  have herr (y : Fin n → ℝ) (hy : y ∈ unitCube n) :
      |∑ i : Fin n, (q i : ℝ) * y i - L y| ≤ (n : ℝ) * ε := by
    rw [hL_eq y, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.univ, |(q i : ℝ) * y i - a i * y i| ≤ ε := fun i _ ↦ by
      rw [← sub_mul, abs_mul]
      have hqi : |(q i : ℝ) - a i| < ε :=
        abs_sub_lt_iff.mpr ⟨by linarith [(hq i).2], by linarith [(hq i).1]⟩
      have hyi : |y i| ≤ 1 := abs_le.mpr ⟨by linarith [(hy i).1], (hy i).2⟩
      exact (mul_le_mul_of_nonneg_right hqi.le (abs_nonneg _)).trans
        (mul_le_of_le_one_right hε.le hyi)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    simp [Finset.sum_const, nsmul_eq_mul]
  have hδ_eq : δ = ((n : ℝ) + 2) * ε :=
    (mul_div_cancel₀ δ (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne').symm
  refine ⟨q, uQ, fun v hv ↦ ?_, ?_⟩
  · have hdiff := (le_abs_self _).trans (herr (ratCubePoint v) (hV_cube v hv))
    simp only [ratCubePoint_apply] at hdiff
    have hL_le : δ ≤ u - L (ratCubePoint v) := (min_le_right _ _).trans (Finset.inf'_le _ hv)
    linarith [hδ_eq]
  · have hdiff := (neg_le_abs (∑ i : Fin n, (q i : ℝ) * x i - L x)).trans (herr x hx_cube)
    have hL_le : δ ≤ L x - u := min_le_left _ _
    linarith [hδ_eq]

private lemma exists_int_mul_eq_of_dvd {D : ℕ} (q : ℚ) (hd : q.den ∣ D) :
    ∃ z : ℤ, (D : ℚ) * q = (z : ℚ) := by
  obtain ⟨k, hk⟩ := hd; refine ⟨(k : ℤ) * q.num, ?_⟩
  calc (D : ℚ) * q = ((k : ℚ) * (q.den : ℚ)) * q := by rw [hk, Nat.cast_mul, mul_comm (q.den : ℚ)]
    _ = (k : ℚ) * ((q.den : ℚ) * q) := by ring
    _ = ((k : ℤ) * q.num : ℤ) := by rw [Rat.den_mul_eq_num]; push_cast; rfl

private lemma exists_intAffineForm_of_ratDual {n : ℕ} (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) :
    ∃ (D : ℕ) (h : IntAffineForm n),
      0 < D ∧ ∀ (x : Fin n → ℝ), h.evalReal x = -(D : ℝ) * evalDualReal φ x := by
  let c₀ := φ (0, 1); let c : Fin n → ℚ := fun i ↦ φ (Pi.single i 1, 0)
  let D := c₀.den * ∏ i : Fin n, (c i).den
  have hD : 0 < D := mul_pos (Nat.pos_of_ne_zero c₀.den_nz)
    (Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (c i).den_nz)
  obtain ⟨z₀, hz₀⟩ := exists_int_mul_eq_of_dvd c₀ (dvd_mul_right _ _)
  choose z hz using fun i : Fin n ↦ exists_int_mul_eq_of_dvd (c i)
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j ↦ (c j).den) (Finset.mem_univ i)) _)
  refine ⟨D, ⟨-z₀, fun i ↦ -z i⟩, hD, fun x ↦ ?_⟩
  simp only [IntAffineForm.evalReal_def, evalDualReal, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib]
  have hc₀ : (z₀ : ℝ) = (D : ℝ) * (c₀ : ℝ) := by exact_mod_cast hz₀.symm
  have hci (i : Fin n) : (z i : ℝ) = (D : ℝ) * (c i : ℝ) := by exact_mod_cast (hz i).symm
  simp only [hc₀, hci, c₀, c]
  have hsum : ∑ i : Fin n, (D : ℝ) * (φ (Pi.single i 1, 0) : ℝ) * x i =
      (D : ℝ) * ∑ i : Fin n, (φ (Pi.single i 1, 0) : ℝ) * x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma sum_piSingle_mul {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    ∑ j : Fin n, ((Pi.single (M := fun _ : Fin n ↦ ℚ) i 1 j : ℚ) : ℝ) * x j = x i := by
  simp only [Pi.single_apply, apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_neg_piSingle_mul {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    ∑ j : Fin n, (((-Pi.single (M := fun _ : Fin n ↦ ℚ) i 1) j : ℚ) : ℝ) * x j = -x i := by
  simp only [Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, sum_piSingle_mul]

private lemma isRationalPolytope_polyhedronOfForms {n : ℕ} (S : Finset (IntAffineForm n)) :
    IsRationalPolytope n (PolyhedronOfForms S) := by
  classical
  refine ⟨PolyhedronOfForms.subset_unitCube S, ?_⟩
  let tDual : Module.Dual ℚ ((Fin n → ℚ) × ℚ) := dualOfCoeffs 1 0
  let loDual (i : Fin n) : Module.Dual ℚ ((Fin n → ℚ) × ℚ) := dualOfCoeffs 0 (Pi.single i 1)
  let hiDual (i : Fin n) : Module.Dual ℚ ((Fin n → ℚ) × ℚ) := dualOfCoeffs 1 (-Pi.single i 1)
  let affDual (h : IntAffineForm n) : Module.Dual ℚ ((Fin n → ℚ) × ℚ) :=
    dualOfCoeffs (-h.const) (fun i ↦ -h.coeffs i)
  let F : Finset (Module.Dual ℚ ((Fin n → ℚ) × ℚ)) :=
    insert tDual ((Finset.univ.image loDual) ∪ (Finset.univ.image hiDual) ∪ (S.image affDual))
  let C : PointedCone ℚ ((Fin n → ℚ) × ℚ) :=
    PointedCone.dual LinearMap.id (F : Set (Module.Dual ℚ ((Fin n → ℚ) × ℚ)))
  obtain ⟨G, hG⟩ := PointedCone.fg_iff_dualFG.mpr ⟨F, rfl⟩
  have hCG : (G : Set ((Fin n → ℚ) × ℚ)) ⊆ C := fun w hw ↦ by
    change w ∈ C; dsimp only [C]; rw [← hG]; exact Submodule.subset_span hw
  let V : Finset (Fin n → ℚ) := G.positiveSliceGenerators
  have hV_sub_C : ∀ v ∈ V, (v, (1 : ℚ)) ∈ C := fun v hv ↦ by
    obtain ⟨z, hzG, hzpos, rfl⟩ := Finset.mem_positiveSliceGenerators.mp hv
    have hz1 : (z.2⁻¹ • z.1, (1 : ℚ)) = z.2⁻¹ • z := by ext <;> simp [hzpos.ne']
    rw [hz1]; exact C.smul_mem (inv_nonneg.mpr hzpos.le) (hCG hzG)
  have hmem_C_iff (q : Fin n → ℚ) :
      (q, (1 : ℚ)) ∈ C ↔ ratCubePoint q ∈ PolyhedronOfForms S := by
    have ht : 0 ≤ tDual (q, 1) := by dsimp [tDual]; rw [dualOfCoeffs_apply]; simp
    have hlo (i : Fin n) : 0 ≤ loDual i (q, 1) ↔ 0 ≤ q i := by
      dsimp [loDual]; rw [dualOfCoeffs_apply]; simp [Pi.single_apply]
    have hhi (i : Fin n) : 0 ≤ hiDual i (q, 1) ↔ q i ≤ 1 := by
      dsimp [hiDual]; rw [dualOfCoeffs_apply]; simp [Pi.single_apply]
    have haff (h : IntAffineForm n) : 0 ≤ affDual h (q, 1) ↔ h.evalReal (ratCubePoint q) ≤ 0 := by
      dsimp [affDual]; rw [dualOfCoeffs_apply, IntAffineForm.evalReal_def]
      have hq : 0 ≤ (-h.const : ℚ) * 1 + ∑ i : Fin n, (-h.coeffs i : ℚ) * q i ↔
          0 ≤ (((-h.const : ℚ) * 1 + ∑ i : Fin n, (-h.coeffs i : ℚ) * q i : ℚ) : ℝ) := by
        exact_mod_cast Iff.rfl
      rw [hq]; push_cast
      simp only [ratCubePoint_apply, mul_one, neg_mul, Finset.sum_neg_distrib]
      constructor <;> intro <;> linarith
    simp only [C, PointedCone.mem_dual, F, Finset.mem_coe, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, LinearMap.id_apply, mem_polyhedronOfForms_iff,
      ratCubePoint_mem_unitCube_iff]
    refine ⟨fun hC ↦ ⟨fun i ↦ ⟨(hlo i).mp (hC (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))),
          (hhi i).mp (hC (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩))))⟩,
        fun h hh ↦ (haff h).mp (hC (Or.inr (Or.inr ⟨h, hh, rfl⟩)))⟩,
      fun ⟨hq, hS⟩ φ hφ ↦ ?_⟩
    rcases hφ with rfl | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨h, hh, rfl⟩)
    exacts [ht, (hlo i).mpr (hq i).1, (hhi i).mpr (hq i).2, (haff h).mpr (hS h hh)]
  refine ⟨V, Set.Subset.antisymm ?_ (convexHull_min ?_ (PolyhedronOfForms.convex S))⟩
  · intro x hx
    have hx_eval : ∀ φ ∈ F, 0 ≤ evalDualReal φ x := fun φ hφ ↦ by
      simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hφ
      rcases hφ with rfl | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨h, hh, rfl⟩)
      · rw [evalDualReal_dualOfCoeffs]; simp
      · rw [evalDualReal_dualOfCoeffs, Rat.cast_zero, zero_add, sum_piSingle_mul]; exact (hx.1 i).1
      · rw [evalDualReal_dualOfCoeffs, Rat.cast_one, sum_neg_piSingle_mul]; linarith [(hx.1 i).2]
      · rw [evalDualReal_dualOfCoeffs]; have hle := hx.2 h hh
        rw [IntAffineForm.evalReal_def] at hle
        simp only [Rat.cast_neg, Rat.cast_intCast, neg_mul, Finset.sum_neg_distrib]; linarith
    have hV_cube : ∀ v ∈ V, ratCubePoint v ∈ unitCube n :=
      fun v hv ↦ ((hmem_C_iff v).mp (hV_sub_C v hv)).1
    have hC_eq : C = PointedCone.hull ℚ (G : Set ((Fin n → ℚ) × ℚ)) := hG.symm
    by_cases hV_ne : V.Nonempty
    · by_contra hx_not
      obtain ⟨q, uQ, hq_V, hq_x⟩ :=
        exists_rat_separating_of_notMem_convexHull hV_ne hV_cube hx.1 hx_not
      let ℓ : Module.Dual ℚ ((Fin n → ℚ) × ℚ) := dualOfCoeffs uQ (-q)
      have hℓ_C : ∀ z ∈ C, 0 ≤ ℓ z := by
        rw [hC_eq]; refine dual_nonneg_of_hull_finset G ℓ fun g hg ↦ ?_
        have hgC := hCG hg
        have hg_t : 0 ≤ g.2 := by
          have h0 := hgC (Finset.mem_insert_self _ _)
          change 0 ≤ tDual g at h0
          simpa [tDual, dualOfCoeffs_apply] using h0
        rcases eq_or_lt_of_le hg_t with hg0 | hg_pos
        · have hg1_coord (i : Fin n) : g.1 i = 0 := by
            have h1 := hgC (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
            have h2 := hgC (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
            change 0 ≤ loDual i g at h1
            change 0 ≤ hiDual i g at h2
            dsimp only [loDual, hiDual] at h1 h2
            rw [dualOfCoeffs_apply] at h1 h2
            simp only [zero_mul, zero_add, one_mul, Pi.single_apply, Pi.neg_apply, neg_mul,
              ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at h1 h2
            rw [← hg0, zero_add] at h2
            linarith
          have hg_zero : g = 0 := Prod.ext (funext hg1_coord) hg0.symm
          rw [hg_zero, map_zero]
        · have hvV : g.2⁻¹ • g.1 ∈ V := Finset.mem_positiveSliceGenerators.mpr ⟨g, hg, hg_pos, rfl⟩
          have hv_lt : ∑ i : Fin n, q i * (g.2⁻¹ • g.1) i < uQ := by exact_mod_cast hq_V _ hvV
          have hℓv : 0 ≤ ℓ (g.2⁻¹ • g.1, 1) := by
            simp only [ℓ, dualOfCoeffs_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
              mul_one]
            linarith
          have hg_eq : g = g.2 • (g.2⁻¹ • g.1, 1) := by ext <;> simp [hg_pos.ne']
          rw [hg_eq, map_smul, smul_eq_mul]; exact mul_nonneg hg_pos.le hℓv
      have hnonneg := evalDualReal_nonneg_of_mem_hull (mem_hull_of_forall_dual_nonneg F ℓ hℓ_C)
        hx_eval
      rw [show ℓ = dualOfCoeffs uQ (-q) from rfl, evalDualReal_dualOfCoeffs] at hnonneg
      simp only [Rat.cast_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hnonneg; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hV_ne
      let ℓ := -tDual
      have hℓ_C : ∀ z ∈ C, 0 ≤ ℓ z := by
        rw [hC_eq]; refine dual_nonneg_of_hull_finset G ℓ fun g hg ↦ ?_
        have hg_t : 0 ≤ g.2 := by
          have h0 := hCG hg (Finset.mem_insert_self _ _)
          change 0 ≤ tDual g at h0
          simpa [tDual, dualOfCoeffs_apply] using h0
        rcases eq_or_lt_of_le hg_t with hg0 | hg_pos
        · change 0 ≤ -tDual g
          rw [show tDual g = g.2 by dsimp [tDual]; rw [dualOfCoeffs_apply]; simp]
          linarith
        · have hvV : g.2⁻¹ • g.1 ∈ V := Finset.mem_positiveSliceGenerators.mpr ⟨g, hg, hg_pos, rfl⟩
          rw [hV_ne] at hvV; simp at hvV
      have hnonneg := evalDualReal_nonneg_of_mem_hull (mem_hull_of_forall_dual_nonneg F ℓ hℓ_C)
        hx_eval
      have hneg1 : evalDualReal ℓ x = -1 := by simp [ℓ, evalDualReal, tDual, dualOfCoeffs_apply]
      linarith
  · rintro _ ⟨v, hv, rfl⟩; exact (hmem_C_iff v).mp (hV_sub_C v hv)

private lemma exists_polyhedronOfForms_of_isRationalPolytope {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsRationalPolytope n P) :
    ∃ S : Finset (IntAffineForm n), P = PolyhedronOfForms S := by
  classical
  rcases hP with ⟨hP_cube, V, rfl⟩
  by_cases hV : V.Nonempty
  · let gens : Finset ((Fin n → ℚ) × ℚ) := V.image fun v ↦ (v, 1)
    let K : PointedCone ℚ ((Fin n → ℚ) × ℚ) :=
      PointedCone.hull ℚ (gens : Set ((Fin n → ℚ) × ℚ))
    have hK_fg : K.FG := Submodule.fg_span gens.finite_toSet
    obtain ⟨E, hE⟩ := PointedCone.fg_iff_dualFG.mp hK_fg
    choose D_of formOf hD_pos hform_eval using
      fun φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ) ↦ exists_intAffineForm_of_ratDual φ
    refine ⟨E.image formOf, Set.Subset.antisymm (convexHull_min ?_ (PolyhedronOfForms.convex _)) ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨hP_cube (subset_convexHull ℝ _ ⟨v, hv, rfl⟩), fun h hh ↦ ?_⟩
      rcases Finset.mem_image.mp hh with ⟨φ, hφE, rfl⟩
      have hφ_nonneg : 0 ≤ φ (v, 1) := by
        have hvK : (v, (1 : ℚ)) ∈ K := Submodule.subset_span (Finset.mem_image_of_mem _ hv)
        rw [← hE] at hvK
        exact hvK hφE
      rw [hform_eval φ (ratCubePoint v), evalDualReal_rat]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by exact_mod_cast (hD_pos φ).le))
        (Rat.cast_nonneg.mpr hφ_nonneg)
    · intro x hx; by_contra hx_not
      have hV_cube : ∀ v ∈ V, ratCubePoint v ∈ unitCube n :=
        fun v hv ↦ hP_cube (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
      obtain ⟨q, uQ, hq_V, hq_x⟩ :=
        exists_rat_separating_of_notMem_convexHull hV hV_cube hx.1 hx_not
      let ℓ : Module.Dual ℚ ((Fin n → ℚ) × ℚ) := dualOfCoeffs uQ (-q)
      have hℓ_K : ∀ z ∈ K, 0 ≤ ℓ z := dual_nonneg_of_hull_finset gens ℓ fun g hg ↦ by
        rcases Finset.mem_image.mp hg with ⟨v, hv, rfl⟩
        have hv_lt : (∑ i : Fin n, q i * v i : ℚ) < uQ := by exact_mod_cast hq_V v hv
        simp only [ℓ, dualOfCoeffs_apply, mul_one, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib]
        linarith
      have hE_eval : ∀ φ ∈ E, 0 ≤ evalDualReal φ x := fun φ hφE ↦ by
        have hpos : (0 : ℝ) < (D_of φ : ℝ) := by exact_mod_cast hD_pos φ
        have hle := hx.2 (formOf φ) (Finset.mem_image_of_mem _ hφE)
        rw [hform_eval φ x] at hle; nlinarith
      have hnonneg := evalDualReal_nonneg_of_mem_hull
        (mem_hull_of_forall_dual_nonneg E ℓ (by rwa [hE])) hE_eval
      rw [show ℓ = dualOfCoeffs uQ (-q) from rfl, evalDualReal_dualOfCoeffs] at hnonneg
      simp only [Rat.cast_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hnonneg; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hV; refine ⟨{IntAffineForm.one}, ?_⟩
    rw [hV, Finset.coe_empty, Set.image_empty, convexHull_empty]; ext x
    simp only [Set.mem_empty_iff_false, mem_polyhedronOfForms_iff, Finset.mem_singleton,
      forall_eq, IntAffineForm.evalReal_one, false_iff, not_and]; intro _; linarith

end WeylMinkowskiHelpers

section WeylMinkowskiMain

/-- **Rational Weyl–Minkowski Theorem (Polytope Form)**: `P ⊆ Fin n → ℝ` is a rational polytope
inside `[0, 1]^n` iff `P = PolyhedronOfForms S` for some `S : Finset (IntAffineForm n)`. -/
theorem isRationalPolytope_iff_exists_polyhedronOfForms {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsRationalPolytope n P ↔ ∃ S : Finset (IntAffineForm n), P = PolyhedronOfForms S :=
  ⟨exists_polyhedronOfForms_of_isRationalPolytope,
    fun ⟨S, hS⟩ ↦ hS ▸ isRationalPolytope_polyhedronOfForms S⟩

/-- **Rational Weyl–Minkowski Theorem (Polyhedron Form)**: `P ⊆ Fin n → ℝ` is a rational polyhedron
inside `[0, 1]^n` iff `P = ⋃ S ∈ C, PolyhedronOfForms S` for some finite family `C`. -/
theorem isRationalPolyhedron_iff_exists_finset_polyhedronOfForms {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsRationalPolyhedron n P ↔
      ∃ C : Finset (Finset (IntAffineForm n)), P = ⋃ S ∈ C, PolyhedronOfForms S := by
  classical
  constructor
  · rintro ⟨hP_cube, F, rfl⟩
    choose S_of hS_of using fun V : {V // V ∈ F} ↦
      exists_polyhedronOfForms_of_isRationalPolytope
        ⟨fun x hx ↦ hP_cube (Set.mem_biUnion V.property hx), V.val, rfl⟩
    refine ⟨F.attach.image S_of, ?_⟩
    ext x; simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    exact ⟨fun ⟨V, hV, hxV⟩ ↦ ⟨S_of ⟨V, hV⟩, ⟨V, hV, rfl⟩, hS_of ⟨V, hV⟩ ▸ hxV⟩,
      fun ⟨_, ⟨V, hV, rfl⟩, hxT⟩ ↦ ⟨V, hV, (hS_of ⟨V, hV⟩).symm ▸ hxT⟩⟩
  · rintro ⟨C, rfl⟩
    refine ⟨fun _ hx ↦ let ⟨_, _, hxS⟩ := Set.mem_iUnion₂.mp hx; hxS.1, ?_⟩
    choose V_of hV_of using fun S : Finset (IntAffineForm n) ↦
      (isRationalPolytope_polyhedronOfForms S).2
    refine ⟨C.image V_of, ?_⟩; ext x; simp only [Set.mem_iUnion, Finset.mem_image]
    exact ⟨fun ⟨S, hS, hxS⟩ ↦ ⟨V_of S, ⟨S, hS, rfl⟩, hV_of S ▸ hxS⟩,
      fun ⟨_, ⟨S, hS, rfl⟩, hxV⟩ ↦ ⟨S, hS, (hV_of S).symm ▸ hxV⟩⟩

/-- Every rational polytope in `Fin n → ℝ` is compact. -/
theorem IsRationalPolytope.isCompact {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolytope n P) :
    IsCompact P := by
  obtain ⟨S, rfl⟩ := isRationalPolytope_iff_exists_polyhedronOfForms.mp hP
  exact PolyhedronOfForms.isCompact S

/-- Every rational polytope in `Fin n → ℝ` is closed. -/
theorem IsRationalPolytope.isClosed {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolytope n P) :
    IsClosed P := hP.isCompact.isClosed

/-- Every rational polytope in `Fin n → ℝ` is convex over `ℝ`. -/
theorem IsRationalPolytope.convex {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolytope n P) :
    Convex ℝ P := by rcases hP with ⟨_, _, rfl⟩; exact convex_convexHull ℝ _

/-- Every rational polytope in `Fin n → ℝ` is a rational polyhedron. -/
theorem IsRationalPolytope.isRationalPolyhedron {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRationalPolytope n P) : IsRationalPolyhedron n P := by
  rcases hP with ⟨hsub, V, rfl⟩; exact ⟨hsub, {V}, by simp⟩

/-- The empty set is a rational polytope in `Fin n → ℝ`. -/
theorem IsRationalPolytope.empty (n : ℕ) : IsRationalPolytope n ∅ :=
  ⟨Set.empty_subset _, ∅, by simp⟩

/-- The full unit cube `unitCube n` is a rational polytope in `Fin n → ℝ`. -/
theorem IsRationalPolytope.unitCube (n : ℕ) : IsRationalPolytope n (unitCube n) :=
  isRationalPolytope_iff_exists_polyhedronOfForms.mpr ⟨∅, by ext x; simp⟩

/-- The intersection of two rational polytopes in `Fin n → ℝ` is a rational polytope. -/
theorem IsRationalPolytope.inter {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hP : IsRationalPolytope n P) (hQ : IsRationalPolytope n Q) : IsRationalPolytope n (P ∩ Q) := by
  obtain ⟨S₁, rfl⟩ := isRationalPolytope_iff_exists_polyhedronOfForms.mp hP
  obtain ⟨S₂, rfl⟩ := isRationalPolytope_iff_exists_polyhedronOfForms.mp hQ
  exact isRationalPolytope_iff_exists_polyhedronOfForms.mpr
    ⟨S₁ ∪ S₂, (PolyhedronOfForms.union S₁ S₂).symm⟩

/-- A rational polyhedron is a rational polytope if and only if it is compact and convex. -/
theorem isRationalPolytope_iff_compact_convex_polyhedron {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsRationalPolytope n P ↔ IsCompact P ∧ Convex ℝ P ∧ IsRationalPolyhedron n P := by
  refine ⟨fun hP ↦ ⟨hP.isCompact, hP.convex, hP.isRationalPolyhedron⟩, ?_⟩
  rintro ⟨_, hconv, hsub, F, rfl⟩
  refine ⟨hsub, F.biUnion id, Set.Subset.antisymm ?_ ?_⟩
  · refine Set.iUnion₂_subset fun V hV ↦ convexHull_mono ?_
    rintro _ ⟨v, hv, rfl⟩; exact ⟨v, Finset.mem_biUnion.mpr ⟨V, hV, hv⟩, rfl⟩
  · refine convexHull_min ?_ hconv
    rintro _ ⟨v, hv, rfl⟩; rcases Finset.mem_biUnion.mp hv with ⟨V, hV, hvV⟩
    exact Set.mem_biUnion hV (subset_convexHull ℝ _ ⟨v, hvV, rfl⟩)

/-- Every rational polyhedron in `Fin n → ℝ` is compact. -/
theorem IsRationalPolyhedron.isCompact {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRationalPolyhedron n P) : IsCompact P := by
  obtain ⟨C, rfl⟩ := isRationalPolyhedron_iff_exists_finset_polyhedronOfForms.mp hP
  exact C.isCompact_biUnion fun S _ ↦ PolyhedronOfForms.isCompact S

/-- Every rational polyhedron in `Fin n → ℝ` is closed. -/
theorem IsRationalPolyhedron.isClosed {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRationalPolyhedron n P) : IsClosed P := hP.isCompact.isClosed

/-- The empty set is a rational polyhedron in `Fin n → ℝ`. -/
theorem IsRationalPolyhedron.empty (n : ℕ) : IsRationalPolyhedron n ∅ :=
  (IsRationalPolytope.empty n).isRationalPolyhedron

/-- The full unit cube `unitCube n` is a rational polyhedron in `Fin n → ℝ`. -/
theorem IsRationalPolyhedron.unitCube (n : ℕ) : IsRationalPolyhedron n (unitCube n) :=
  (IsRationalPolytope.unitCube n).isRationalPolyhedron

/-- The union of two rational polyhedra in `Fin n → ℝ` is a rational polyhedron. -/
theorem IsRationalPolyhedron.union {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hP : IsRationalPolyhedron n P) (hQ : IsRationalPolyhedron n Q) :
    IsRationalPolyhedron n (P ∪ Q) := by
  classical
  obtain ⟨hP_sub, F₁, rfl⟩ := hP
  obtain ⟨hQ_sub, F₂, rfl⟩ := hQ
  refine ⟨Set.union_subset hP_sub hQ_sub, F₁ ∪ F₂, ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]
  exact ⟨fun h ↦ h.elim (fun ⟨V, hV, hx⟩ ↦ ⟨V, Or.inl hV, hx⟩)
      (fun ⟨V, hV, hx⟩ ↦ ⟨V, Or.inr hV, hx⟩),
    fun ⟨V, hV, hx⟩ ↦ hV.elim (fun h ↦ Or.inl ⟨V, h, hx⟩) (fun h ↦ Or.inr ⟨V, h, hx⟩)⟩

/-- The intersection of two rational polyhedra in `Fin n → ℝ` is a rational polyhedron. -/
theorem IsRationalPolyhedron.inter {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hP : IsRationalPolyhedron n P) (hQ : IsRationalPolyhedron n Q) :
    IsRationalPolyhedron n (P ∩ Q) := by
  classical
  obtain ⟨C₁, rfl⟩ := isRationalPolyhedron_iff_exists_finset_polyhedronOfForms.mp hP
  obtain ⟨C₂, rfl⟩ := isRationalPolyhedron_iff_exists_finset_polyhedronOfForms.mp hQ
  refine isRationalPolyhedron_iff_exists_finset_polyhedronOfForms.mpr
    ⟨(C₁ ×ˢ C₂).image fun p ↦ p.1 ∪ p.2, ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  exact ⟨fun ⟨⟨S₁, hS₁, hx₁⟩, ⟨S₂, hS₂, hx₂⟩⟩ ↦ ⟨S₁ ∪ S₂, ⟨S₁, S₂, ⟨hS₁, hS₂⟩, rfl⟩,
      (PolyhedronOfForms.union S₁ S₂).symm ▸ ⟨hx₁, hx₂⟩⟩,
    fun ⟨_, ⟨S₁, S₂, ⟨hS₁, hS₂⟩, rfl⟩, hx⟩ ↦ by
      rw [PolyhedronOfForms.union] at hx; exact ⟨⟨S₁, hS₁, hx.1⟩, ⟨S₂, hS₂, hx.2⟩⟩⟩

/-- The real convex hull of a rational polyhedron `P ⊆ [0, 1]^n` is a rational polytope. -/
theorem IsRationalPolyhedron.convexHull_isRationalPolytope {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRationalPolyhedron n P) : IsRationalPolytope n (convexHull ℝ P) := by
  classical
  rcases hP with ⟨hP_sub, F, rfl⟩
  refine ⟨convexHull_min hP_sub (convex_unitCube n), F.biUnion id, Set.Subset.antisymm ?_ ?_⟩
  · refine convexHull_min (Set.iUnion₂_subset fun V hV ↦ convexHull_mono ?_)
      (convex_convexHull ℝ _)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, Finset.mem_biUnion.mpr ⟨V, hV, hv⟩, rfl⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨v, hv, rfl⟩
    rcases Finset.mem_biUnion.mp hv with ⟨V, hV, hvV⟩
    exact subset_convexHull ℝ _ (Set.mem_biUnion hV (subset_convexHull ℝ _ ⟨v, hvV, rfl⟩))

end WeylMinkowskiMain

section UnitIntervalPolyhedra

private lemma cubeRealMap_injective (n : ℕ) :
    Function.Injective (fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) :=
  Subtype.val_injective.comp unitCubeEquiv.injective

/-- A subset `P : Set (Fin n → unitInterval)` is a *rational polytope* in `[0, 1]^n` if its
canonical image in `Fin n → ℝ` is a rational polytope. -/
def IsRationalPolytopeCube (n : ℕ) (P : Set (Fin n → unitInterval)) : Prop :=
  IsRationalPolytope n ((fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P)

/-- Definitional unfolding of `McNaughton.IsRationalPolytopeCube`. -/
theorem isRationalPolytopeCube_def (n : ℕ) (P : Set (Fin n → unitInterval)) :
    IsRationalPolytopeCube n P =
      IsRationalPolytope n ((fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P) :=
  rfl

/-- Characterization of `McNaughton.IsRationalPolytopeCube`. -/
theorem isRationalPolytopeCube_iff {n : ℕ} {P : Set (Fin n → unitInterval)} :
    IsRationalPolytopeCube n P ↔
      IsRationalPolytope n ((fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P) :=
  Iff.rfl

/-- A subset `P : Set (Fin n → unitInterval)` is a *rational polyhedron* in `[0, 1]^n` if its
canonical image in `Fin n → ℝ` is a rational polyhedron. -/
def IsRationalPolyhedronCube (n : ℕ) (P : Set (Fin n → unitInterval)) : Prop :=
  IsRationalPolyhedron n ((fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P)

/-- Definitional unfolding of `McNaughton.IsRationalPolyhedronCube`. -/
theorem isRationalPolyhedronCube_def (n : ℕ) (P : Set (Fin n → unitInterval)) :
    IsRationalPolyhedronCube n P =
      IsRationalPolyhedron n
        ((fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P) := rfl

/-- Characterization of `McNaughton.IsRationalPolyhedronCube`. -/
theorem isRationalPolyhedronCube_iff {n : ℕ} {P : Set (Fin n → unitInterval)} :
    IsRationalPolyhedronCube n P ↔
      IsRationalPolyhedron n
        ((fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P) := Iff.rfl

private lemma image_cubeRealMap_univ (n : ℕ) :
    (fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' Set.univ = unitCube n := by
  ext y; refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ (unitCubeEquiv x).property, fun hy ↦ ?_⟩
  exact ⟨unitCubeEquiv.symm ⟨y, hy⟩, trivial, rfl⟩

/-- A subset `P ⊆ [0, 1]^n` is a rational polytope iff it is cut out by a finite set of integer
affine linear forms. -/
theorem isRationalPolytopeCube_iff_exists_polyhedronOfForms {n : ℕ}
    {P : Set (Fin n → unitInterval)} :
    IsRationalPolytopeCube n P ↔
      ∃ S : Finset (IntAffineForm n),
        P = {x : Fin n → unitInterval | ∀ h ∈ S, h.evalReal (fun i ↦ (x i : ℝ)) ≤ 0} := by
  rw [isRationalPolytopeCube_iff, isRationalPolytope_iff_exists_polyhedronOfForms]
  constructor
  · rintro ⟨S, hS⟩; refine ⟨S, ?_⟩; ext x
    have hx : (unitCubeEquiv x : Fin n → ℝ) ∈
        (fun y : Fin n → unitInterval ↦ (unitCubeEquiv y : Fin n → ℝ)) '' P ↔ x ∈ P :=
      (cubeRealMap_injective n).mem_set_image
    rw [← hx, hS, mem_polyhedronOfForms_iff, and_iff_right (unitCubeEquiv x).property]; rfl
  · rintro ⟨S, rfl⟩; refine ⟨S, ?_⟩; ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_polyhedronOfForms_iff, coe_unitCubeEquiv_apply]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨fun i ↦ (x i).property, hx⟩,
      fun ⟨hy, hS⟩ ↦ ⟨fun i ↦ ⟨y i, hy i⟩, hS, rfl⟩⟩

/-- A subset `P ⊆ [0, 1]^n` is a rational polyhedron iff it is a finite union of cells cut out by
integer affine linear forms. -/
theorem isRationalPolyhedronCube_iff_exists_finset_polyhedronOfForms {n : ℕ}
    {P : Set (Fin n → unitInterval)} :
    IsRationalPolyhedronCube n P ↔
      ∃ C : Finset (Finset (IntAffineForm n)),
        P = ⋃ S ∈ C,
          {x : Fin n → unitInterval | ∀ h ∈ S, h.evalReal (fun i ↦ (x i : ℝ)) ≤ 0} := by
  rw [isRationalPolyhedronCube_iff, isRationalPolyhedron_iff_exists_finset_polyhedronOfForms]
  constructor
  · rintro ⟨C, hC⟩; refine ⟨C, ?_⟩; ext x
    have hx : (unitCubeEquiv x : Fin n → ℝ) ∈
        (fun y : Fin n → unitInterval ↦ (unitCubeEquiv y : Fin n → ℝ)) '' P ↔ x ∈ P :=
      (cubeRealMap_injective n).mem_set_image
    rw [← hx, hC]
    simp only [Set.mem_iUnion, mem_polyhedronOfForms_iff, Set.mem_ofPred_eq,
      coe_unitCubeEquiv_apply]
    exact exists_congr fun S ↦ exists_congr fun _ ↦ and_iff_right (unitCubeEquiv x).property
  · rintro ⟨C, rfl⟩; refine ⟨C, ?_⟩; ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq, mem_polyhedronOfForms_iff,
      coe_unitCubeEquiv_apply]
    exact ⟨fun ⟨x, ⟨S, hS, hx⟩, h⟩ ↦ h ▸ ⟨S, hS, fun i ↦ (x i).property, hx⟩,
      fun ⟨S, hS, hy, hSy⟩ ↦ ⟨fun i ↦ ⟨y i, hy i⟩, ⟨S, hS, hSy⟩, rfl⟩⟩

@[simp] theorem isRationalPolytopeCube_empty (n : ℕ) :
    IsRationalPolytopeCube n (∅ : Set (Fin n → unitInterval)) := by
  rw [isRationalPolytopeCube_iff, Set.image_empty]; exact IsRationalPolytope.empty n

@[simp] theorem isRationalPolytopeCube_univ (n : ℕ) :
    IsRationalPolytopeCube n (Set.univ : Set (Fin n → unitInterval)) := by
  rw [isRationalPolytopeCube_iff, image_cubeRealMap_univ]; exact IsRationalPolytope.unitCube n

/-- Every rational polytope in `Fin n → unitInterval` has convex image in `Fin n → ℝ`. -/
theorem IsRationalPolytopeCube.convex {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : IsRationalPolytopeCube n P) :
    Convex ℝ ((fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P) :=
  IsRationalPolytope.convex (isRationalPolytopeCube_iff.mp hP)

/-- Every rational polytope in `Fin n → unitInterval` is a rational polyhedron. -/
theorem IsRationalPolytopeCube.isRationalPolyhedronCube {n : ℕ}
    {P : Set (Fin n → unitInterval)} (hP : IsRationalPolytopeCube n P) :
    IsRationalPolyhedronCube n P := IsRationalPolytope.isRationalPolyhedron hP

/-- Intersection of two rational polytopes in `Fin n → unitInterval` is a rational polytope. -/
theorem IsRationalPolytopeCube.inter {n : ℕ} {P Q : Set (Fin n → unitInterval)}
    (hP : IsRationalPolytopeCube n P) (hQ : IsRationalPolytopeCube n Q) :
    IsRationalPolytopeCube n (P ∩ Q) := by
  rw [isRationalPolytopeCube_iff, Set.image_inter (cubeRealMap_injective n)]
  exact IsRationalPolytope.inter hP hQ

/-- Every rational polyhedron in `Fin n → unitInterval` is closed. -/
theorem IsRationalPolyhedronCube.isClosed {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : IsRationalPolyhedronCube n P) : IsClosed P := by
  rw [← Set.preimage_image_eq P (cubeRealMap_injective n)]
  exact (IsRationalPolyhedron.isClosed hP).preimage
    (continuous_subtypeVal.comp unitCubeHomeomorph.continuous)

/-- Every rational polyhedron in `Fin n → unitInterval` is compact. -/
theorem IsRationalPolyhedronCube.isCompact {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : IsRationalPolyhedronCube n P) : IsCompact P :=
  isCompact_univ.of_isClosed_subset hP.isClosed (Set.subset_univ _)

/-- Every rational polytope in `Fin n → unitInterval` is closed. -/
theorem IsRationalPolytopeCube.isClosed {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : IsRationalPolytopeCube n P) : IsClosed P := hP.isRationalPolyhedronCube.isClosed

/-- Every rational polytope in `Fin n → unitInterval` is compact. -/
theorem IsRationalPolytopeCube.isCompact {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : IsRationalPolytopeCube n P) : IsCompact P := hP.isRationalPolyhedronCube.isCompact

/-- Characterization of rational polytopes in `[0, 1]^n` as compact convex rational polyhedra. -/
theorem isRationalPolytopeCube_iff_compact_convex_polyhedron {n : ℕ}
    {P : Set (Fin n → unitInterval)} :
    IsRationalPolytopeCube n P ↔
      IsCompact P ∧ Convex ℝ ((fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P)
        ∧ IsRationalPolyhedronCube n P :=
  ⟨fun hP ↦ ⟨hP.isCompact, hP.convex, hP.isRationalPolyhedronCube⟩,
    fun ⟨_, hconv, hpoly⟩ ↦ isRationalPolytope_iff_compact_convex_polyhedron.mpr
      ⟨IsRationalPolyhedron.isCompact hpoly, hconv, hpoly⟩⟩

@[simp] theorem isRationalPolyhedronCube_empty (n : ℕ) :
    IsRationalPolyhedronCube n (∅ : Set (Fin n → unitInterval)) := by
  rw [isRationalPolyhedronCube_iff, Set.image_empty]; exact IsRationalPolyhedron.empty n

@[simp] theorem isRationalPolyhedronCube_univ (n : ℕ) :
    IsRationalPolyhedronCube n (Set.univ : Set (Fin n → unitInterval)) := by
  rw [isRationalPolyhedronCube_iff, image_cubeRealMap_univ]; exact IsRationalPolyhedron.unitCube n

/-- Union of two rational polyhedra in `Fin n → unitInterval` is a rational polyhedron. -/
theorem IsRationalPolyhedronCube.union {n : ℕ} {P Q : Set (Fin n → unitInterval)}
    (hP : IsRationalPolyhedronCube n P) (hQ : IsRationalPolyhedronCube n Q) :
    IsRationalPolyhedronCube n (P ∪ Q) := by
  rw [isRationalPolyhedronCube_iff, Set.image_union]; exact IsRationalPolyhedron.union hP hQ

/-- Intersection of two rational polyhedra in `Fin n → unitInterval` is a rational polyhedron. -/
theorem IsRationalPolyhedronCube.inter {n : ℕ} {P Q : Set (Fin n → unitInterval)}
    (hP : IsRationalPolyhedronCube n P) (hQ : IsRationalPolyhedronCube n Q) :
    IsRationalPolyhedronCube n (P ∩ Q) := by
  rw [isRationalPolyhedronCube_iff, Set.image_inter (cubeRealMap_injective n)]
  exact IsRationalPolyhedron.inter hP hQ

/-- Every subset `P : Set (Fin n → unitInterval)` is contained in the unit-cube preimage of the
real convex hull of its image in `Fin n → ℝ`. -/
theorem subset_preimage_convexHull_unitCube {n : ℕ} (P : Set (Fin n → unitInterval)) :
    P ⊆ {x : Fin n → unitInterval | (unitCubeEquiv x : Fin n → ℝ) ∈
      convexHull ℝ ((fun y : Fin n → unitInterval ↦ (unitCubeEquiv y : Fin n → ℝ)) '' P)} :=
  fun x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩

/-- For any rational polyhedron `P : Set (Fin n → unitInterval)`, the unit-cube preimage of the
real convex hull of its image is a rational polytope in `Fin n → unitInterval`. -/
theorem IsRationalPolyhedronCube.convexHull_isRationalPolytopeCube {n : ℕ}
    {P : Set (Fin n → unitInterval)} (hP : IsRationalPolyhedronCube n P) :
    IsRationalPolytopeCube n {x : Fin n → unitInterval | (unitCubeEquiv x : Fin n → ℝ) ∈
      convexHull ℝ ((fun y : Fin n → unitInterval ↦ (unitCubeEquiv y : Fin n → ℝ)) '' P)} := by
  rw [isRationalPolytopeCube_iff]
  have himg : (fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) ''
      {x : Fin n → unitInterval | (unitCubeEquiv x : Fin n → ℝ) ∈
        convexHull ℝ ((fun y : Fin n → unitInterval ↦ (unitCubeEquiv y : Fin n → ℝ)) '' P)} =
      convexHull ℝ ((fun y : Fin n → unitInterval ↦ (unitCubeEquiv y : Fin n → ℝ)) '' P) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      have hy_cube : y ∈ unitCube n :=
        convexHull_min (IsRationalPolyhedron.subset_unitCube hP) (convex_unitCube n) hy
      exact ⟨unitCubeEquiv.symm ⟨y, hy_cube⟩, hy, rfl⟩
  rw [himg]
  exact IsRationalPolyhedron.convexHull_isRationalPolytope hP

end UnitIntervalPolyhedra

section WeylMinkowskiWitnesses

/-- Positive witness: `[0, 1/2]` in `Fin 1 → unitInterval` is a rational polytope. -/
theorem isRationalPolytopeCube_half_unitInterval :
    IsRationalPolytopeCube 1 {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2} := by
  rw [isRationalPolytopeCube_iff_exists_polyhedronOfForms]; refine ⟨{⟨-1, fun _ ↦ 2⟩}, ?_⟩; ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, IntAffineForm.evalReal_def,
    Fin.sum_univ_one]; norm_num; constructor <;> intro <;> linarith

/-- Positive witness: `{0, 1}` in `Fin 1 → unitInterval` is a rational polyhedron. -/
theorem isRationalPolyhedronCube_two_points :
    IsRationalPolyhedronCube 1 ({0, 1} : Set (Fin 1 → unitInterval)) := by
  rw [isRationalPolyhedronCube_iff_exists_finset_polyhedronOfForms]
  refine ⟨{{IntAffineForm.varForm 0}, {(IntAffineForm.varForm 0).oneSub}}, ?_⟩
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_insert,
    Finset.mem_singleton, exists_prop, exists_eq_or_imp, exists_eq_left, Set.mem_ofPred_eq,
    forall_eq, IntAffineForm.evalReal_varForm, IntAffineForm.evalReal_oneSub]
  constructor
  · rintro (rfl | rfl)
    · left; exact le_rfl
    · right; norm_num
  · rintro (h0 | h1)
    · have hx0 : x 0 = 0 := Subtype.ext (le_antisymm h0 (x 0).property.1)
      left; exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hx0
    · have hx1 : x 0 = 1 := Subtype.ext
        (le_antisymm (x 0).property.2 (by rw [Set.Icc.coe_one]; linarith))
      right; exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hx1

/-- Negative witness: `{0, 1}` in `Fin 1 → unitInterval` is NOT a rational polytope. -/
theorem not_isRationalPolytopeCube_two_points :
    ¬ IsRationalPolytopeCube 1 ({0, 1} : Set (Fin 1 → unitInterval)) := by
  intro h
  have h0 : (0 : Fin 1 → ℝ) ∈ (fun x : Fin 1 → unitInterval ↦ (unitCubeEquiv x : Fin 1 → ℝ)) ''
      ({0, 1} : Set (Fin 1 → unitInterval)) := ⟨0, Or.inl rfl, rfl⟩
  have h1 : (1 : Fin 1 → ℝ) ∈ (fun x : Fin 1 → unitInterval ↦ (unitCubeEquiv x : Fin 1 → ℝ)) ''
      ({0, 1} : Set (Fin 1 → unitInterval)) := ⟨1, Or.inr rfl, rfl⟩
  rcases h.convex h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) with ⟨x, rfl | rfl, hx⟩ <;> [have := congrFun hx 0; have := congrFun hx 0] <;>
    norm_num at this

/-- Negative witness: any singleton `{x}` in `[0, 1]¹` with non-rational coordinate is NOT a
rational polyhedron. -/
theorem not_isRationalPolyhedronCube_singleton_of_not_rat (x : Fin 1 → unitInterval)
    (hx : ¬ ∃ q : ℚ, (q : ℝ) = x 0) :
    ¬ IsRationalPolyhedronCube 1 ({x} : Set (Fin 1 → unitInterval)) := by
  intro ⟨_, F, hF⟩
  let pt : Fin 1 → ℝ := fun _ ↦ (x 0 : ℝ)
  have hpt : pt ∈ ⋃ V ∈ F, convexHull ℝ (ratCubePoint '' (V : Set (Fin 1 → ℚ))) := by
    rw [← hF]; exact ⟨x, rfl, funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl⟩
  rcases Set.mem_iUnion₂.mp hpt with ⟨V, hVF, hptV⟩
  have hV_sub : convexHull ℝ (ratCubePoint '' (V : Set (Fin 1 → ℚ))) ⊆ {pt} := fun y hy ↦ by
    have hy' : y ∈ ⋃ W ∈ F, convexHull ℝ (ratCubePoint '' (W : Set (Fin 1 → ℚ))) :=
      Set.mem_biUnion hVF hy
    rw [← hF] at hy'; rcases hy' with ⟨z, hz, rfl⟩
    rw [Set.mem_singleton_iff.mp hz]; exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  have hV_ne : (ratCubePoint '' (V : Set (Fin 1 → ℚ))).Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty] at hptV; exact hptV
  rcases hV_ne with ⟨_, v, hv, rfl⟩
  exact hx ⟨v 0, congrFun (hV_sub (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)) 0⟩

/-- Negative witness: `{fun _ ↦ 1 / √2}` in `[0, 1]¹` is compact and convex, yet NOT a rational
polyhedron. -/
theorem exists_singleton_not_isRationalPolyhedronCube :
    ∃ x : Fin 1 → unitInterval,
      ¬ IsRationalPolyhedronCube 1 ({x} : Set (Fin 1 → unitInterval)) := by
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  let x : Fin 1 → unitInterval := fun _ ↦ ⟨1 / Real.sqrt 2,
    div_nonneg zero_le_one (Real.sqrt_nonneg 2), div_le_one_of_le₀ hsqrt1 (Real.sqrt_nonneg 2)⟩
  refine ⟨x, not_isRationalPolyhedronCube_singleton_of_not_rat x fun ⟨q, hq⟩ ↦ ?_⟩
  have hq0 : (q : ℝ) = (Real.sqrt 2)⁻¹ := by simpa [x, one_div] using hq
  have hsqrt : Real.sqrt 2 = ((q⁻¹ : ℚ) : ℝ) := by
    calc Real.sqrt 2 = ((Real.sqrt 2)⁻¹)⁻¹ := (inv_inv _).symm
      _ = ((q : ℝ))⁻¹ := congrArg Inv.inv hq0.symm
      _ = ((q⁻¹ : ℚ) : ℝ) := by push_cast; rfl
  exact irrational_sqrt_two ⟨q⁻¹, hsqrt.symm⟩

/-- Negative witness: `{x : Fin 1 → unitInterval | (x 0 : ℝ) < 1 / 2}` is NOT a rational
polyhedron (not closed). -/
theorem not_isRationalPolyhedronCube_open_half :
    ¬ IsRationalPolyhedronCube 1 {x : Fin 1 → unitInterval | (x 0 : ℝ) < 1 / 2} := by
  intro h
  let half : Fin 1 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem : half ∈ closure {x : Fin 1 → unitInterval | (x 0 : ℝ) < 1 / 2} := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ := min (ε / 2) (1 / 4); have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let y : Fin 1 → unitInterval := fun _ ↦ ⟨1 / 2 - δ,
      by linarith [min_le_right (ε / 2) (1 / 4)], by linarith [min_le_right (ε / 2) (1 / 4)]⟩
    refine ⟨y, by change 1 / 2 - δ < 1 / 2; linarith, ?_⟩
    rw [dist_pi_lt_iff hε]; intro _; rw [Subtype.dist_eq, Real.dist_eq]
    change |1 / 2 - (1 / 2 - δ)| < ε
    rw [show (1 / 2 : ℝ) - (1 / 2 - δ) = δ by ring, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  rw [h.isClosed.closure_eq] at hmem; change (1 / 2 : ℝ) < 1 / 2 at hmem; exact lt_irrefl _ hmem

end WeylMinkowskiWitnesses

end McNaughton
