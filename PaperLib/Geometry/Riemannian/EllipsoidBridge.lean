module

public import PaperLib.Geometry.Riemannian.EllipsoidSplit
public import PaperLib.Geometry.Riemannian.EllipsoidTriax

/-!
# Biaxial Ellipsoid Dihedral Splitting and Variational Perturbation Bridge

Combines the spherical harmonic Rayleigh perturbation framework (`EllipsoidTriax`), quadratic
azimuthal mode sorting (`EllipsoidBlock`), degenerate Courant–Fischer min-max perturbation bounds
(`EllipsoidMinmax`), and discrete dihedral `D_{2 L + 1}` inertia splitting (`EllipsoidSplit`) to
establish the machine-checked biaxial ellipsoid eigenvalue expansion, multiplicity-two pair
persistence, and spectral separation near `S²` (Eswarathasan–Kolokolnikov, DOI
`10.1093/imamat/hxab045`, Theorem 2).

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

open Bundle LinearMap Manifold MeasureTheory Metric Module MvPolynomial Set TauCeti.Probability
open LinearMap (BilinForm)
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti
  TauCeti.WithMetric

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem sphere_forms_common (α β γ : ℝ) :
    (closedDirichletBilinForm (𝓡 2) UnitSphereTwo).IsSymm ∧
      (closedMassBilinForm (𝓡 2) UnitSphereTwo).IsSymm ∧
      (ellipsoidDirPert α β γ).IsSymm ∧
      (ellipsoidMassPert α β γ).IsSymm :=
  ⟨⟨fun u v ↦ closedDirichletBilinForm_comm u v⟩,
   ⟨fun u v ↦ closedMassBilinForm_comm u v⟩,
   ⟨ellipsoidDirPert_comm α β γ⟩,
   ⟨ellipsoidMassPert_comm α β γ⟩⟩

/-! ### 1. Biaxial Quadratic Mode Basis, Axisymmetric Gap, and Perturbation Bridge -/

/-- Constant term `c₀(l)` in `biaxialShift α β l m = c₀(l) + c₂(l) m²`. -/
def biaxialBaseConst (α β : ℝ) (l : ℕ) : ℝ :=
  -2 * α * (l : ℝ) * ((l : ℝ) + 1) +
    (α - β) * (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
      (2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 1)

/-- Quadratic coefficient `c₂(l)` in `biaxialShift α β l m = c₀(l) + c₂(l) m²`. -/
def biaxialQuadCoeff (α β : ℝ) (l : ℕ) : ℝ :=
  -(α - β) * (4 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1)))

/-- Definitional unfolding of `biaxialBaseConst`. -/
theorem biaxialBaseConst_def (α β : ℝ) (l : ℕ) :
    biaxialBaseConst α β l =
      -2 * α * (l : ℝ) * ((l : ℝ) + 1) +
        (α - β) * (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
          (2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 1) :=
  rfl

/-- Vanishing of `biaxialBaseConst` at degree `l = 0`. -/
@[simp]
theorem biaxialBaseConst_zero (α β : ℝ) : biaxialBaseConst α β 0 = 0 := by
  norm_num [biaxialBaseConst]

/-- Definitional unfolding of `biaxialQuadCoeff`. -/
theorem biaxialQuadCoeff_def (α β : ℝ) (l : ℕ) :
    biaxialQuadCoeff α β l =
      -(α - β) * (4 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) :=
  rfl

/-- Vanishing of `biaxialQuadCoeff` at degree `l = 0`. -/
@[simp]
theorem biaxialQuadCoeff_zero (α β : ℝ) : biaxialQuadCoeff α β 0 = 0 := by
  norm_num [biaxialQuadCoeff]

private theorem quadModeShift_biaxial_eq (α β : ℝ) (l : ℕ) (m : ℤ) :
    quadModeShift (biaxialBaseConst α β l) (biaxialQuadCoeff α β l) m =
      -2 * α * (l : ℝ) * ((l : ℝ) + 1) +
        (α - β) *
          (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
          (2 * (l : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 + 2 * (l : ℝ) - 1) := by
  rw [quadModeShift_def, biaxialBaseConst, biaxialQuadCoeff]
  ring

private theorem biaxialQuadCoeff_ne_zero {α β : ℝ} (hab : α ≠ β) {l : ℕ} (hl : 1 ≤ l) :
    biaxialQuadCoeff α β l ≠ 0 := by
  rw [biaxialQuadCoeff]
  have h1 : -(α - β) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hab)
  have hl_pos : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hnum : 0 < 4 * (l : ℝ) * ((l : ℝ) + 1) := by positivity
  have hden : 0 < (2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  exact mul_ne_zero h1 (div_pos hnum hden).ne'

private def biaxialRawBasis (l : ℕ) (k : Fin (2 * l + 1)) : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  if k.val < l then normSpherePoly (realHarmSin l (l - k.val))
  else if k.val = l then normSpherePoly (realHarmCos l 0)
  else normSpherePoly (realHarmCos l (k.val - l))

private theorem biaxialRawBasis_range_and_diag (α β : ℝ) (l : ℕ) :
    Set.range (biaxialRawBasis l) = Set.range (stdHarmBasis l) ∧
    (∀ i j : Fin (2 * l + 1),
      closedMassBilinForm (𝓡 2) UnitSphereTwo (biaxialRawBasis l i) (biaxialRawBasis l j) =
        if i = j then 1 else 0) ∧
    (∀ i j : Fin (2 * l + 1),
      ellipsoidDirPert α α β (biaxialRawBasis l i) (biaxialRawBasis l j) -
          (l : ℝ) * ((l : ℝ) + 1) *
            ellipsoidMassPert α α β (biaxialRawBasis l i) (biaxialRawBasis l j) =
        if i = j then
          quadModeShift (biaxialBaseConst α β l) (biaxialQuadCoeff α β l) (((i : ℕ) : ℤ) - (l : ℤ))
        else 0) := by
  refine ⟨?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · ext w
    constructor
    · rintro ⟨k, rfl⟩
      dsimp only [biaxialRawBasis]
      split_ifs with hlt heq
      · refine ⟨⟨l + (l - k.val), by omega⟩, ?_⟩
        have hgt : ¬(l + (l - k.val) ≤ l) := by omega
        simp [stdHarmBasis_def, hgt]
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [stdHarmBasis_def]
      · refine ⟨⟨k.val - l, by omega⟩, ?_⟩
        simp [stdHarmBasis_def, show k.val - l ≤ l by omega]
    · rintro ⟨j, rfl⟩
      rw [stdHarmBasis_def]
      split_ifs with hj
      · rcases eq_or_ne j.val 0 with hj0 | hj0
        · refine ⟨⟨l, by omega⟩, ?_⟩
          simp [biaxialRawBasis, hj0]
        · refine ⟨⟨l + j.val, by omega⟩, ?_⟩
          have h1 : ¬(l + j.val < l) := by omega
          simp [biaxialRawBasis, h1, hj0]
      · refine ⟨⟨l - (j.val - l), by omega⟩, ?_⟩
        have h1 : l - (j.val - l) < l := by omega
        have h2 : l - (l - (j.val - l)) = j.val - l := by omega
        simp [biaxialRawBasis, h1, h2]
  · have horth := integral_realHarm_orthonormal l
    have eval_raw (k : Fin (2 * l + 1)) :
        (k.val < l → biaxialRawBasis l k = normSpherePoly (realHarmSin l (l - k.val))) ∧
        (k.val = l → biaxialRawBasis l k = normSpherePoly (realHarmCos l 0)) ∧
        (l < k.val → biaxialRawBasis l k = normSpherePoly (realHarmCos l (k.val - l))) := by
      refine ⟨fun h ↦ by simp [biaxialRawBasis, h],
        fun h ↦ by simp [biaxialRawBasis, h],
        fun h ↦ by simp [biaxialRawBasis, show ¬k.val < l by omega, show k.val ≠ l by omega]⟩
    rcases lt_trichotomy i.val l with hi_lt | hi_eq | hi_gt
    · rw [(eval_raw i).1 hi_lt]
      rcases lt_trichotomy j.val l with hj_lt | hj_eq | hj_gt
      · rw [(eval_raw j).1 hj_lt, closedMass_normSpherePoly,
          (horth (l - i.val) (l - j.val)).2.2 (by omega) (by omega) (by omega) (by omega)]
        by_cases hij : i = j
        · subst hij
          simp
        · have hne : l - i.val ≠ l - j.val := by omega
          rw [ite_eq_right hne, ite_eq_right hij]
      · rw [(eval_raw j).2.1 hj_eq, closedMassBilinForm_comm, closedMass_normSpherePoly,
          (horth 0 (l - i.val)).1, ite_eq_right (fun (h : i = j) ↦ by omega)]
      · rw [(eval_raw j).2.2 hj_gt, closedMassBilinForm_comm, closedMass_normSpherePoly,
          (horth (j.val - l) (l - i.val)).1, ite_eq_right (fun (h : i = j) ↦ by omega)]
    · rw [(eval_raw i).2.1 hi_eq]
      rcases lt_trichotomy j.val l with hj_lt | hj_eq | hj_gt
      · rw [(eval_raw j).1 hj_lt, closedMass_normSpherePoly, (horth 0 (l - j.val)).1,
          ite_eq_right (fun (h : i = j) ↦ by omega)]
      · have hij : i = j := Fin.ext (by omega)
        rw [(eval_raw j).2.1 hj_eq, closedMass_normSpherePoly,
          (horth 0 0).2.1 (Nat.zero_le l) (Nat.zero_le l), ite_eq_left rfl, ite_eq_left hij]
      · rw [(eval_raw j).2.2 hj_gt, closedMass_normSpherePoly,
          (horth 0 (j.val - l)).2.1 (Nat.zero_le l) (by omega),
          ite_eq_right (by omega), ite_eq_right (fun (h : i = j) ↦ by omega)]
    · rw [(eval_raw i).2.2 hi_gt]
      rcases lt_trichotomy j.val l with hj_lt | hj_eq | hj_gt
      · rw [(eval_raw j).1 hj_lt, closedMass_normSpherePoly, (horth (i.val - l) (l - j.val)).1,
          ite_eq_right (fun (h : i = j) ↦ by omega)]
      · rw [(eval_raw j).2.1 hj_eq, closedMass_normSpherePoly,
          (horth (i.val - l) 0).2.1 (by omega) (Nat.zero_le l),
          ite_eq_right (by omega), ite_eq_right (fun (h : i = j) ↦ by omega)]
      · rw [(eval_raw j).2.2 hj_gt, closedMass_normSpherePoly,
          (horth (i.val - l) (j.val - l)).2.1 (by omega) (by omega)]
        by_cases hij : i = j
        · subst hij
          simp
        · have hne : i.val - l ≠ j.val - l := by omega
          rw [ite_eq_right hne, ite_eq_right hij]
  · have hP (k : Fin (2 * l + 1)) : (if k.val < l then realHarmSin l (l - k.val)
        else if k.val = l then realHarmCos l 0 else realHarmCos l (k.val - l)) ∈
        harmonicSubmodule (Fin 3) ℝ l := by
      split_ifs
      · exact (realHarm_mem_harmonicSubmodule l _).2
      · exact (realHarm_mem_harmonicSubmodule l 0).1
      · exact (realHarm_mem_harmonicSubmodule l _).1
    have hraw_eq (k : Fin (2 * l + 1)) : biaxialRawBasis l k =
        normSpherePoly (if k.val < l then realHarmSin l (l - k.val)
          else if k.val = l then realHarmCos l 0 else realHarmCos l (k.val - l)) := by
      dsimp only [biaxialRawBasis]
      split_ifs with h1 h2
      · rfl
      · rfl
      · rfl
    rw [hraw_eq i, hraw_eq j, rayleighPert_normSpherePoly α α β (hP i) (hP j)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, quadModeShift_biaxial_eq]
      split_ifs with hi1 hi2
      · rw [(harmPertEntry_biaxial_diag α β l (l - i.val)).2 (by omega) (by omega)]
        have hsq : (((((i : ℕ) : ℤ) - (l : ℤ) : ℤ) : ℝ)) ^ 2 = ((l - i.val : ℕ) : ℝ) ^ 2 := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hi1.le]
          ring
        rw [hsq]
      · rw [(harmPertEntry_biaxial_diag α β l 0).1 (Nat.zero_le l), hi2, sub_self]
        push_cast
        ring
      · rw [(harmPertEntry_biaxial_diag α β l (i.val - l)).1 (by omega)]
        have hsq : (((((i : ℕ) : ℤ) - (l : ℤ) : ℤ) : ℝ)) ^ 2 = ((i.val - l : ℕ) : ℝ) ^ 2 := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (by omega : l ≤ i.val)]
        rw [hsq]
    · rw [ite_eq_right hij]
      have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      split_ifs with hi1 hi2 hj1 hj2 hj2' hj1' hj2''
      · exact (harmPertEntry_biaxial_offDiag α β l (by omega)).2
      · exact (harmPertEntry_realHarmCos_sin_eq_zero α α β l _ _).2
      · exact (harmPertEntry_realHarmCos_sin_eq_zero α α β l _ _).2
      · exact (harmPertEntry_realHarmCos_sin_eq_zero α α β l _ _).1
      · omega
      · exact (harmPertEntry_biaxial_offDiag α β l (by omega)).1
      · exact (harmPertEntry_realHarmCos_sin_eq_zero α α β l _ _).1
      · exact (harmPertEntry_biaxial_offDiag α β l (by omega)).1
      · exact (harmPertEntry_biaxial_offDiag α β l (by omega)).1

private def sphereRotEnd (θ : ℝ) :
    C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ ≃ₗ[ℝ] C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  (smoothEllipsoidPull one_pos one_pos one_pos).trans
    ((smoothMapIsometryEquiv (biaxialRotIso one_pos one_pos θ)).trans
      (smoothEllipsoidPull one_pos one_pos one_pos).symm)

private theorem sphereRotEnd_apply (θ : ℝ) (f : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) (u : UnitSphereTwo) :
    sphereRotEnd θ f u = f ⟨xyRotIso θ u.val, by simp⟩ := by
  let p : Ellipsoid one_pos one_pos one_pos :=
    WithMetric.toWithMetric (ellipsoidMetric one_pos one_pos one_pos) u
  have hp_of : p.ofWithMetric = u :=
    WithMetric.ofWithMetric_toWithMetric (ellipsoidMetric one_pos one_pos one_pos) u
  have h1 : (smoothEllipsoidPull one_pos one_pos one_pos (sphereRotEnd θ f)) p =
      smoothMapIsometryEquiv (biaxialRotIso one_pos one_pos θ)
        (smoothEllipsoidPull one_pos one_pos one_pos f) p := by
    dsimp only [sphereRotEnd, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply]
  rw [smoothEllipsoidPull_apply, hp_of, smoothMapIsometryEquiv_coe, Function.comp_apply,
    smoothEllipsoidPull_apply] at h1
  refine h1.trans (congrArg f (Subtype.ext ?_))
  rw [(biaxialRotIso_ofWithMetric_and_mem one_pos one_pos θ p 0 0).1, hp_of]

private def sphereAxisymSubmodule (L : ℕ) : Submodule ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ where
  carrier := {f | sphereRotEnd (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)) f = f}
  add_mem' {f g} hf hg := (map_add _ f g).trans (congrArg₂ (· + ·) hf hg)
  zero_mem' := map_zero _
  smul_mem' c {f} hf := (map_smul _ c f).trans (congrArg (c • ·) hf)

private theorem map_sphereAxisymSubmodule {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L : ℕ) :
    (sphereAxisymSubmodule L).map (smoothEllipsoidPull hA hA hB).toLinearMap =
      biaxialAxisymSubmodule hA hB L := by
  set ζ : ℝ := 2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)
  ext g
  rw [Submodule.mem_map, (biaxialRotIso_ofWithMetric_and_mem hA hB ζ
    (WithMetric.toWithMetric (ellipsoidMetric hA hA hB) ⟨EuclideanSpace.single 0 1, by simp⟩) L
    g).2]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine DFunLike.ext _ _ fun p ↦ ?_
    rw [smoothMapIsometryEquiv_coe, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      smoothEllipsoidPull_apply, smoothEllipsoidPull_apply]
    have hpt : (biaxialRotIso hA hB ζ p).ofWithMetric = ⟨xyRotIso ζ p.ofWithMetric.val, by simp⟩ :=
      Subtype.ext (biaxialRotIso_ofWithMetric_and_mem hA hB ζ p L 0).1
    rw [hpt, ← sphereRotEnd_apply ζ f p.ofWithMetric, show sphereRotEnd ζ f = f from hf]
  · intro hg
    refine ⟨(smoothEllipsoidPull hA hA hB).symm g, DFunLike.ext _ _ fun u ↦ ?_,
      (smoothEllipsoidPull hA hA hB).apply_symm_apply g⟩
    rw [sphereRotEnd_apply]
    let p := WithMetric.toWithMetric (ellipsoidMetric hA hA hB) u
    have hp_of : p.ofWithMetric = u :=
      WithMetric.ofWithMetric_toWithMetric (ellipsoidMetric hA hA hB) u
    have hrot_p : (biaxialRotIso hA hB ζ p).ofWithMetric = ⟨xyRotIso ζ u.val, by simp⟩ :=
      Subtype.ext ((biaxialRotIso_ofWithMetric_and_mem hA hB ζ p L g).1.trans
        (by rw [hp_of]))
    have hev := DFunLike.congr_fun hg p
    rw [smoothMapIsometryEquiv_coe, Function.comp_apply] at hev
    have hsymm (q : Ellipsoid hA hA hB) :
        (smoothEllipsoidPull hA hA hB).symm g q.ofWithMetric = g q := by
      have h := smoothEllipsoidPull_apply hA hA hB ((smoothEllipsoidPull hA hA hB).symm g) q
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [← hrot_p, hsymm (biaxialRotIso hA hB ζ p), hev, ← hp_of, hsymm p]

private theorem xyRotEquiv_eq_xyRotIso (θ : ℝ) (x : EllipsoidAmbient) :
    xyRotEquiv θ x = xyRotIso θ x := by
  ext i
  fin_cases i
  · simp [(xyRotIso_apply θ x).1]
  · simp [(xyRotIso_apply θ x).2.1]
  · simp [(xyRotIso_apply θ x).2.2]

private theorem sphereRotEnd_normSpherePoly_realHarm (l m : ℕ) (θ : ℝ) :
    sphereRotEnd θ (normSpherePoly (realHarmCos l 0)) = normSpherePoly (realHarmCos l 0) ∧
    sphereRotEnd θ (normSpherePoly (realHarmCos l m)) =
      Real.cos ((m : ℝ) * θ) • normSpherePoly (realHarmCos l m) -
        Real.sin ((m : ℝ) * θ) • normSpherePoly (realHarmSin l m) ∧
    sphereRotEnd θ (normSpherePoly (realHarmSin l m)) =
      Real.sin ((m : ℝ) * θ) • normSpherePoly (realHarmCos l m) +
        Real.cos ((m : ℝ) * θ) • normSpherePoly (realHarmSin l m) := by
  set c : ℝ := (Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹
  have hu_eq (u : UnitSphereTwo) : (⟨xyRotIso θ u.val, by simp⟩ : UnitSphereTwo) =
      (xyRotEquiv θ).unitSphereEquiv u :=
    Subtype.ext (by rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, xyRotEquiv_eq_xyRotIso])
  refine ⟨ContMDiffMap.ext fun u ↦ ?_, ContMDiffMap.ext fun u ↦ ?_, ContMDiffMap.ext fun u ↦ ?_⟩
  · rw [sphereRotEnd_apply, hu_eq, normSpherePoly_apply, normSpherePoly_apply,
      (sphereEval_realHarm_xyRot l 0 θ u).1]
  · rw [sphereRotEnd_apply, hu_eq, normSpherePoly_apply, (sphereEval_realHarm_xyRot l m θ u).2.1]
    change _ = Real.cos ((m : ℝ) * θ) * normSpherePoly (realHarmCos l m) u -
      Real.sin ((m : ℝ) * θ) * normSpherePoly (realHarmSin l m) u
    rw [normSpherePoly_apply, normSpherePoly_apply]
    ring
  · rw [sphereRotEnd_apply, hu_eq, normSpherePoly_apply, (sphereEval_realHarm_xyRot l m θ u).2.2]
    change _ = Real.sin ((m : ℝ) * θ) * normSpherePoly (realHarmCos l m) u +
      Real.cos ((m : ℝ) * θ) * normSpherePoly (realHarmSin l m) u
    rw [normSpherePoly_apply, normSpherePoly_apply]
    ring

private theorem closedMass_sphereRotEnd (θ : ℝ) (f g : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    closedMassBilinForm (𝓡 2) UnitSphereTwo (sphereRotEnd θ f) (sphereRotEnd θ g) =
      closedMassBilinForm (𝓡 2) UnitSphereTwo f g := by
  have hp (u v : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
      closedMassBilinForm (𝓡 2) (Ellipsoid one_pos one_pos one_pos)
        (smoothEllipsoidPull one_pos one_pos one_pos u)
        (smoothEllipsoidPull one_pos one_pos one_pos v) =
      closedMassBilinForm (𝓡 2) UnitSphereTwo u v := by
    rw [closedMassBilinForm_ellipsoid_pull, closedMassBilinForm_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only
      rw [ellipsoidDensity_one, one_mul])
  rw [← hp (sphereRotEnd θ f) (sphereRotEnd θ g), ← hp f g]
  dsimp only [sphereRotEnd, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (closedForms_biaxialRotIso one_pos one_pos θ _ _).1

private theorem sphereRotEnd_iterate_axisym {L : ℕ} {z : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯}
    (hz : z ∈ sphereAxisymSubmodule L) (r : ℕ) :
    sphereRotEnd ((r : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ))) z = z := by
  set ζ : ℝ := 2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)
  have hadd (a b : ℝ) (w : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
      sphereRotEnd (a + b) w = sphereRotEnd b (sphereRotEnd a w) :=
    ContMDiffMap.ext fun u ↦ by
      rw [sphereRotEnd_apply, sphereRotEnd_apply, sphereRotEnd_apply]
      exact congrArg w (Subtype.ext (by
        dsimp only
        rw [← LinearIsometryEquiv.trans_apply, ← (xyRotIso_group_laws b a).2.1, add_comm]))
  induction r with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact ContMDiffMap.ext fun u ↦ by
      rw [sphereRotEnd_apply]
      exact congrArg z (Subtype.ext (by
        dsimp only
        rw [(xyRotIso_group_laws 0 0).1]
        rfl))
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hadd, ih]
    exact hz

private theorem axisym_ortho_nonzero_modes (L : ℕ) {z : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯}
    (hz : z ∈ sphereAxisymSubmodule L)
    (hz0 : ∀ l ≤ L, closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly (realHarmCos l 0)) z =
      0) :
    ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) *
        closedMassBilinForm (𝓡 2) UnitSphereTwo z z ≤
      closedDirichletBilinForm (𝓡 2) UnitSphereTwo z z := by
  refine sphere_tail_gap_of_ortho_stdHarmBasis L z fun l hl j ↦ ?_
  set ζ : ℝ := 2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)
  have hiter (r : ℕ) : sphereRotEnd ((r : ℝ) * ζ) z = z := sphereRotEnd_iterate_axisym hz r
  have hN0 : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [stdHarmBasis_def]
  split_ifs with hj
  · rcases eq_or_ne j.val 0 with hj0 | hj0
    · rw [hj0]
      exact hz0 l hl
    · have hk1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
      have hkL : j.val ≤ L := le_trans hj hl
      obtain ⟨hsum_c, hsum_s⟩ := sum_cos_sin_biaxial_eq_zero L hk1 hkL
      have hmul : ((2 * L + 1 : ℕ) : ℝ) *
          closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly (realHarmCos l j.val)) z = 0 := by
        calc ((2 * L + 1 : ℕ) : ℝ) *
              closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly (realHarmCos l j.val)) z
            = ∑ r ∈ Finset.range (2 * L + 1),
                closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly (realHarmCos l j.val))
                  (sphereRotEnd ((r : ℝ) * ζ) z) := by
              simp_rw [hiter]
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = ∑ r ∈ Finset.range (2 * L + 1),
                closedMassBilinForm (𝓡 2) UnitSphereTwo
                  (sphereRotEnd (-(r : ℝ) * ζ) (normSpherePoly (realHarmCos l j.val))) z := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [← closedMass_sphereRotEnd (-(r : ℝ) * ζ)]
              refine congrArg (closedMassBilinForm (𝓡 2) UnitSphereTwo _)
                (DFunLike.ext _ _ fun u ↦ ?_)
              rw [sphereRotEnd_apply, sphereRotEnd_apply]
              exact congrArg z (Subtype.ext (by
                dsimp only
                rw [← LinearIsometryEquiv.trans_apply, ← (xyRotIso_group_laws _ _).2.1,
                  show -(r : ℝ) * ζ + (r : ℝ) * ζ = 0 by ring, (xyRotIso_group_laws 0 0).1]
                rfl))
          _ = 0 := by
              simp_rw [(sphereRotEnd_normSpherePoly_realHarm l j.val _).2.1, map_sub, map_smul,
                LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
                show ∀ r : ℕ, (j.val : ℝ) * (-(r : ℝ) * ζ) = -((j.val : ℝ) * (r : ℝ) * ζ) from
                  fun _ ↦ by ring, Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum_c, hsum_s,
                zero_mul, zero_mul, add_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hN0
  · set k : ℕ := j.val - l
    have hk1 : 1 ≤ k := by omega
    have hkL : k ≤ L := by omega
    obtain ⟨hsum_c, hsum_s⟩ := sum_cos_sin_biaxial_eq_zero L hk1 hkL
    have hmul : ((2 * L + 1 : ℕ) : ℝ) *
        closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly (realHarmSin l k)) z = 0 := by
      calc ((2 * L + 1 : ℕ) : ℝ) *
            closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly (realHarmSin l k)) z
          = ∑ r ∈ Finset.range (2 * L + 1),
              closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly (realHarmSin l k))
                (sphereRotEnd ((r : ℝ) * ζ) z) := by
            simp_rw [hiter]
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ∑ r ∈ Finset.range (2 * L + 1),
              closedMassBilinForm (𝓡 2) UnitSphereTwo
                (sphereRotEnd (-(r : ℝ) * ζ) (normSpherePoly (realHarmSin l k))) z := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← closedMass_sphereRotEnd (-(r : ℝ) * ζ)]
            refine congrArg (closedMassBilinForm (𝓡 2) UnitSphereTwo _)
              (DFunLike.ext _ _ fun u ↦ ?_)
            rw [sphereRotEnd_apply, sphereRotEnd_apply]
            exact congrArg z (Subtype.ext (by
              dsimp only
              rw [← LinearIsometryEquiv.trans_apply, ← (xyRotIso_group_laws _ _).2.1,
                show -(r : ℝ) * ζ + (r : ℝ) * ζ = 0 by ring, (xyRotIso_group_laws 0 0).1]
              rfl))
        _ = 0 := by
            simp_rw [(sphereRotEnd_normSpherePoly_realHarm l k _).2.2, map_add, map_smul,
              LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              show ∀ r : ℕ, (k : ℝ) * (-(r : ℝ) * ζ) = -((k : ℝ) * (r : ℝ) * ζ) from
                fun _ ↦ by ring, Real.cos_neg, Real.sin_neg, neg_mul]
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
              ← Finset.sum_mul, hsum_s, hsum_c, zero_mul, neg_zero, zero_mul, add_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hN0

private theorem nonempty_courantFischerSet_sphereAxisym (L r : ℕ) :
    ((closedDirichletBilinForm (𝓡 2) UnitSphereTwo).courantFischerSet
      (closedMassBilinForm (𝓡 2) UnitSphereTwo) (sphereAxisymSubmodule L) r).Nonempty := by
  let g : Fin (r + 1) → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    fun d ↦ normSpherePoly (realHarmCos d.val 0)
  have hg_mem (d : Fin (r + 1)) : g d ∈ sphereAxisymSubmodule L :=
    (sphereRotEnd_normSpherePoly_realHarm d.val 0 _).1
  have hg_orth (i j : Fin (r + 1)) :
      closedMassBilinForm (𝓡 2) UnitSphereTwo (g i) (g j) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, closedMass_normSpherePoly]
      exact (integral_realHarm_orthonormal i.val 0 0).2.1 (Nat.zero_le _) (Nat.zero_le _)
    · rw [ite_eq_right hij]
      have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      have hi_sp : g i ∈ Submodule.span ℝ (Set.range (stdHarmBasis i.val)) :=
        Submodule.subset_span ⟨⟨0, by omega⟩, by simp [stdHarmBasis_def, g]⟩
      have hj_sp : g j ∈ Submodule.span ℝ (Set.range (stdHarmBasis j.val)) :=
        Submodule.subset_span ⟨⟨0, by omega⟩, by simp [stdHarmBasis_def, g]⟩
      exact closedMass_ortho_of_ne_deg hne hi_sp hj_sp
  have hli : LinearIndependent ℝ g := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hv := congrArg (fun w ↦ closedMassBilinForm (𝓡 2) UnitSphereTwo (g i) w) hc
    simp only [map_sum, map_smul, smul_eq_mul, hg_orth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_zero] at hv
    exact hv
  refine ⟨_, Submodule.span ℝ (Set.range g), ⟨?_, Module.Finite.span_of_finite ℝ
    (Set.finite_range g), ?_⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact hg_mem d
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

private theorem negInertiaIndex_comp_equiv {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (q : BilinForm ℝ Y) (e : X ≃ₗ[ℝ] Y) (U : Submodule ℝ X) :
    (q.comp e.toLinearMap e.toLinearMap).negInertiaIndex U =
      q.negInertiaIndex (U.map e.toLinearMap) := by
  have hdims : (q.comp e.toLinearMap e.toLinearMap).negDefDims U =
      q.negDefDims (U.map e.toLinearMap) := by
    ext d
    constructor
    · rintro ⟨W, hWU, hFin, hNeg, rfl⟩
      let eW : W ≃ₗ[ℝ] W.map e.toLinearMap := e.submoduleMap W
      refine ⟨W.map e.toLinearMap, Submodule.map_mono hWU, Module.Finite.equiv eW,
        fun y hy hy0 ↦ ?_, eW.symm.finrank_eq⟩
      obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp hy
      exact hNeg x hxW fun hx0 ↦ hy0 (by rw [hx0, map_zero])
    · rintro ⟨W', hW'U, hFin', hNeg', rfl⟩
      let W : Submodule ℝ X := W'.map e.symm.toLinearMap
      let eW' : W' ≃ₗ[ℝ] W := e.symm.submoduleMap W'
      have hWU : W ≤ U := by
        intro x hx
        obtain ⟨y, hyW', rfl⟩ := Submodule.mem_map.mp hx
        obtain ⟨z, hzU, hze⟩ := Submodule.mem_map.mp (hW'U hyW')
        have hy_eq : y = e z := hze.symm
        change e.symm y ∈ U
        rw [hy_eq, e.symm_apply_apply]
        exact hzU
      refine ⟨W, hWU, Module.Finite.equiv eW', fun x hxW hx0 ↦ ?_, eW'.symm.finrank_eq⟩
      obtain ⟨y, hyW', rfl⟩ := Submodule.mem_map.mp hxW
      change q (e (e.symm y)) (e (e.symm y)) < 0
      rw [e.apply_symm_apply]
      exact hNeg' y hyW' fun hy0 ↦ hx0 (by rw [hy0, map_zero])
  rw [BilinForm.negInertiaIndex_def, BilinForm.negInertiaIndex_def, hdims]

private theorem isPosDefOn_comp_equiv {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {M : BilinForm ℝ Y} (hM : M.IsPosDefOn ⊤)
    (e : X ≃ₗ[ℝ] Y) (U : Submodule ℝ X) :
    (M.comp e.toLinearMap e.toLinearMap).IsPosDefOn U := fun u _ hune ↦ by
  change 0 < (M.comp e.toLinearMap e.toLinearMap) u u
  dsimp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]
  exact hM (e u) Submodule.mem_top fun h0 ↦ hune (e.injective (h0.trans (map_zero _).symm))

private theorem isNonnegOn_comp_equiv {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {D : BilinForm ℝ Y} (hD : D.IsNonnegOn ⊤)
    (e : X ≃ₗ[ℝ] Y) (U : Submodule ℝ X) :
    (D.comp e.toLinearMap e.toLinearMap).IsNonnegOn U := fun u _ ↦ by
  change 0 ≤ (D.comp e.toLinearMap e.toLinearMap) u u
  dsimp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]
  exact hD (e u) Submodule.mem_top

private theorem sphere_eig_gap_ge_two {a b : ℕ} (hab : a < b) :
    (a : ℝ) * ((a : ℝ) + 1) + 2 ≤ (b : ℝ) * ((b : ℝ) + 1) := by
  have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
  have h0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  nlinarith only [h1, h0]

private def biaxialDirFam (α β ε : ℝ) : BilinForm ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  if h : 0 < 1 + α * ε ∧ 0 < 1 + β * ε then
    (closedDirichletBilinForm (𝓡 2) (Ellipsoid h.1 h.1 h.2)).comp
      (smoothEllipsoidPull h.1 h.1 h.2).toLinearMap
      (smoothEllipsoidPull h.1 h.1 h.2).toLinearMap
  else closedDirichletBilinForm (𝓡 2) UnitSphereTwo

private def biaxialMassFam (α β ε : ℝ) : BilinForm ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  if h : 0 < 1 + α * ε ∧ 0 < 1 + β * ε then
    (closedMassBilinForm (𝓡 2) (Ellipsoid h.1 h.1 h.2)).comp
      (smoothEllipsoidPull h.1 h.1 h.2).toLinearMap
      (smoothEllipsoidPull h.1 h.1 h.2).toLinearMap
  else closedMassBilinForm (𝓡 2) UnitSphereTwo

private def biaxialSortedPerm (α β : ℝ) (l : ℕ) : Equiv.Perm (Fin (2 * l + 1)) :=
  sortedModePerm (biaxialBaseConst α β l) (biaxialQuadCoeff α β l) l

private def biaxialSortedBasis (α β : ℝ) (l : ℕ) :
    Fin (2 * l + 1) → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  biaxialRawBasis l ∘ biaxialSortedPerm α β l

private def biaxialSortedShift (α β : ℝ) (l : ℕ) (j : Fin (2 * l + 1)) : ℝ :=
  quadModeShift (biaxialBaseConst α β l) (biaxialQuadCoeff α β l)
    (((biaxialSortedPerm α β l j : ℕ) : ℤ) - (l : ℤ))

private theorem exists_biaxial_both_approx (L : ℕ) (α β : ℝ) :
    ∃ ε_both > 0, ∃ K > 0, ∀ ε : ℝ, 0 < ε → ε < ε_both →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε) ∧
      (∀ l ≤ L, ∀ j : Fin (2 * l + 1),
        |(biaxialDirFam α β ε).courantFischer (biaxialMassFam α β ε) ⊤ (l ^ 2 + j.val) -
          ((l : ℝ) * ((l : ℝ) + 1) + biaxialSortedShift α β l j * ε)| ≤ K * ε ^ 2) ∧
      (∀ i : ℕ, (L + 1) ^ 2 ≤ i →
        ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) - K * ε ≤
          (biaxialDirFam α β ε).courantFischer (biaxialMassFam α β ε) ⊤ i) ∧
      (∀ r ≤ L,
        |(biaxialDirFam α β ε).courantFischer (biaxialMassFam α β ε)
            (sphereAxisymSubmodule L) r -
          ((r : ℝ) * ((r : ℝ) + 1) +
            quadModeShift (biaxialBaseConst α β r) (biaxialQuadCoeff α β r) 0 * ε)| ≤
          K * ε ^ 2) ∧
      (((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) - K * ε ≤
        (biaxialDirFam α β ε).courantFischer (biaxialMassFam α β ε)
          (sphereAxisymSubmodule L) (L + 1)) := by
  let M₀ := closedMassBilinForm (𝓡 2) UnitSphereTwo
  let D₀ := closedDirichletBilinForm (𝓡 2) UnitSphereTwo
  let M₁ := ellipsoidMassPert α α β
  let D₁ := ellipsoidDirPert α α β
  obtain ⟨ε₁, hε₁, C_rem, hC_rem, hrem⟩ := exists_ellipsoid_form_quad_bounds α α β
  let C₀ : ℝ := max C_rem (3 * (|α| + |α| + |β|) + 1)
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC_rem
  let D_fam := biaxialDirFam α β
  let M_fam := biaxialMassFam α β
  let b_fam := biaxialSortedBasis α β
  let μ_fam := biaxialSortedShift α β
  have hb_perm (l : ℕ) := sortedModePerm_orthonormal_diag_basis M₀
    (D₁ - ((l : ℝ) * ((l : ℝ) + 1)) • M₁) (biaxialBaseConst α β l) (biaxialQuadCoeff α β l) l
    (biaxialRawBasis l) (biaxialRawBasis_range_and_diag α β l).2.1
    (biaxialRawBasis_range_and_diag α β l).2.2
  have hb_span (l : ℕ) : Submodule.span ℝ (Set.range (b_fam l)) =
      Submodule.span ℝ (Set.range (stdHarmBasis l)) :=
    (hb_perm l).1.trans (by rw [(biaxialRawBasis_range_and_diag α β l).1])
  obtain ⟨hD₀_symm, hM₀_symm, hD₁_symm, hM₁_symm⟩ := sphere_forms_common α α β
  have hM_rem_all (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < ε₁)
      (u : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
      |M_fam ε u u - (M₀ u u + ε * M₁ u u)| ≤ C₀ * ε ^ 2 * M₀ u u := by
    obtain ⟨hpos, hquad⟩ := hrem ε hε_pos hε_lt
    have haxes : 0 < 1 + α * ε ∧ 0 < 1 + β * ε := ⟨hpos 0, hpos 2⟩
    dsimp only [M_fam, biaxialMassFam]
    rw [dite_eq_left haxes]
    dsimp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (hquad haxes.1 haxes.1 haxes.2 u).1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε))
        (closedMassBilinForm_isNonnegOn u Submodule.mem_top))
  have hD_rem_all (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < ε₁)
      (u : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
      |D_fam ε u u - (D₀ u u + ε * D₁ u u)| ≤ C₀ * ε ^ 2 * D₀ u u := by
    obtain ⟨hpos, hquad⟩ := hrem ε hε_pos hε_lt
    have haxes : 0 < 1 + α * ε ∧ 0 < 1 + β * ε := ⟨hpos 0, hpos 2⟩
    dsimp only [D_fam, biaxialDirFam]
    rw [dite_eq_left haxes]
    dsimp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (hquad haxes.1 haxes.1 haxes.2 u).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε))
        (closedDirichletBilinForm_isNonnegOn u Submodule.mem_top))
  have hM₁_cs_all (u v : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
      |M₁ u v| ≤ C₀ * Real.sqrt (M₀ u u) * Real.sqrt (M₀ v v) :=
    (abs_ellipsoidMassPert_le α α β u v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (le_trans (by linarith [abs_nonneg α, abs_nonneg β]) (le_max_right _ _))
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hD₁_cs_all (u v : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
      |D₁ u v| ≤ C₀ * Real.sqrt (D₀ u u) * Real.sqrt (D₀ v v) :=
    (abs_ellipsoidDirPert_le α α β u v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (le_trans (by linarith) (le_max_right _ _)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  obtain ⟨ε_top, ⟨hε_top_pos, hε_top_le⟩, K_top, hK_top_pos, hall_top⟩ :=
    courantFischer_sphereBlock_firstOrder_approx ⊤ D₀ M₀ D₁ M₁ D_fam M_fam L
      (fun l ↦ (l : ℝ) * ((l : ℝ) + 1)) b_fam μ_fam hD₀_symm hM₀_symm hD₁_symm hM₁_symm
      isPosDefOn_closedMassBilinForm closedDirichletBilinForm_isNonnegOn
      (fun l _ ↦ ⟨by positivity, sphere_eig_strictMono (Nat.lt_succ_self l)⟩)
      (fun _ _ _ ↦ Submodule.mem_top)
      (fun l _ ↦ monotone_quadModeShift_sortedModePerm _ _ l)
      (fun l₁ _ l₂ _ j₁ j₂ ↦ by
        by_cases hll : l₁ = l₂
        · subst hll
          simpa [b_fam, biaxialSortedBasis, biaxialSortedPerm, Fin.ext_iff] using
            (hb_perm l₁).2.1 j₁ j₂
        · rw [ite_eq_right fun h ↦ hll h.1]
          exact closedMass_ortho_of_ne_deg hll
            (hb_span l₁ ▸ Submodule.subset_span ⟨j₁, rfl⟩)
            (hb_span l₂ ▸ Submodule.subset_span ⟨j₂, rfl⟩))
      (fun l _ j v _ ↦ closedDirichlet_span_stdHarmBasis
        (hb_span l ▸ Submodule.subset_span ⟨j, rfl⟩) v)
      (fun l _ i j ↦ (hb_perm l).2.2 i j)
      (fun z _ hz ↦ sphere_tail_gap_of_ortho_stdHarmBasis L z fun l hl j ↦ by
        have hmem : stdHarmBasis l j ∈ Submodule.span ℝ (Set.range (b_fam l)) := by
          rw [hb_span l]
          exact Submodule.subset_span ⟨j, rfl⟩
        refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero]) hmem
        obtain ⟨k, rfl⟩ := hw
        exact hz l hl k)
      hC₀ hε₁ (fun ε h1 h2 u _ ↦ hM_rem_all ε h1 h2 u)
      (fun ε h1 h2 u _ ↦ hD_rem_all ε h1 h2 u)
      (fun u _ v _ ↦ hM₁_cs_all u v) (fun u _ v _ ↦ hD₁_cs_all u v)
  let U₀ := sphereAxisymSubmodule L
  let b₀ (r : ℕ) (_ : Fin 1) : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ := normSpherePoly (realHarmCos r 0)
  let μ₀ (r : ℕ) (_ : Fin 1) : ℝ :=
    quadModeShift (biaxialBaseConst α β r) (biaxialQuadCoeff α β r) 0
  obtain ⟨ε_ax, ⟨hε_ax_pos, _⟩, K_ax, _, hall_ax⟩ :=
    courantFischer_block_firstOrder_approx U₀ D₀ M₀ D₁ M₁ D_fam M_fam L (fun _ ↦ 1)
      (fun r ↦ (r : ℝ) * ((r : ℝ) + 1)) b₀ μ₀ hD₀_symm hM₀_symm hD₁_symm hM₁_symm
      (isPosDefOn_closedMassBilinForm.mono le_top)
      (closedDirichletBilinForm_isNonnegOn.mono le_top)
      (fun r _ ↦ ⟨by positivity, sphere_eig_strictMono (Nat.lt_succ_self r)⟩)
      (fun r _ _ ↦ (sphereRotEnd_normSpherePoly_realHarm r 0 _).1)
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun r₁ _ r₂ _ i j ↦ by
        have hi0 : i.val = 0 := by omega
        have hj0 : j.val = 0 := by omega
        simp only [hi0, hj0, and_true]
        by_cases hrr : r₁ = r₂
        · subst hrr
          rw [ite_eq_left rfl, closedMass_normSpherePoly]
          exact (integral_realHarm_orthonormal r₁ 0 0).2.1 (Nat.zero_le _) (Nat.zero_le _)
        · rw [ite_eq_right hrr]
          exact closedMass_ortho_of_ne_deg hrr
            (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [stdHarmBasis_def, b₀]⟩)
            (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [stdHarmBasis_def, b₀]⟩))
      (fun r _ _ v _ ↦ closedDirichlet_normSpherePoly_right
        (realHarm_mem_harmonicSubmodule r 0).1 v)
      (fun r _ i j ↦ by
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi
        subst hj
        rw [ite_eq_left rfl]
        exact (rayleighPert_normSpherePoly α α β (realHarm_mem_harmonicSubmodule r 0).1
          (realHarm_mem_harmonicSubmodule r 0).1).trans
          (((harmPertEntry_biaxial_diag α β r 0).1 (Nat.zero_le r)).trans
            (by simpa using (quadModeShift_biaxial_eq α β r 0).symm)))
      (fun z hzU hz ↦ axisym_ortho_nonzero_modes L hzU fun r hr ↦ hz r hr 0)
      hC₀ hε₁ (fun ε h1 h2 u _ ↦ hM_rem_all ε h1 h2 u)
      (fun ε h1 h2 u _ ↦ hD_rem_all ε h1 h2 u)
      (fun u _ v _ ↦ hM₁_cs_all u v) (fun u _ v _ ↦ hD₁_cs_all u v)
  refine ⟨min ε_top ε_ax, lt_min hε_top_pos hε_ax_pos,
    max K_top K_ax, lt_max_of_lt_left hK_top_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_top : ε < ε_top := hε_lt.trans_le (min_le_left _ _)
  have hε_ax : ε < ε_ax := hε_lt.trans_le (min_le_right _ _)
  obtain ⟨hpos, _⟩ := hrem ε hε_pos (hε_top.trans_le hε_top_le)
  obtain ⟨hblk_top, htl_top⟩ := hall_top ε ⟨hε_pos, hε_top⟩
  obtain ⟨hblk_ax, htl_ax⟩ := hall_ax ε ⟨hε_pos, hε_ax⟩
  refine ⟨⟨hpos 0, hpos 2⟩, fun l hl j ↦ ?_, fun i hi ↦ ?_, fun r hr ↦ ?_, ?_⟩
  · exact (hblk_top l hl j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε))
  · have hne_sph : (D₀.courantFischerSet M₀ ⊤ i).Nonempty := by
      obtain ⟨_, W, ⟨_, hFin, hDim⟩, rfl⟩ :=
        nonempty_courantFischerSet_ellipsoid one_pos one_pos one_pos i
      let e1 := (smoothEllipsoidPull one_pos one_pos one_pos).symm
      exact ⟨_, W.map e1.toLinearMap, ⟨le_top, Module.Finite.equiv (e1.submoduleMap W),
        (e1.submoduleMap W).symm.finrank_eq.trans hDim⟩, rfl⟩
    have hlo := htl_top i hi hne_sph
    have hk : K_top * ε ≤ max K_top K_ax * ε :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le
    linarith only [hlo, hk]
  · have hoff_r : blockOffset (fun _ ↦ 1) r + (0 : Fin 1).val = r := by simp [blockOffset_def]
    have hax_r := hblk_ax r hr 0
    rw [hoff_r] at hax_r
    exact hax_r.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ε))
  · have hoff : blockOffset (fun _ ↦ 1) (L + 1) ≤ L + 1 := by simp [blockOffset_def]
    have htl := htl_ax (L + 1) hoff (nonempty_courantFischerSet_sphereAxisym L (L + 1))
    have hk : K_ax * ε ≤ max K_top K_ax * ε :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le
    linarith only [htl, hk]

/-- Bridge proof for Eswarathasan–Kolokolnikov Theorem 2 (biaxial ellipsoid perturbation). -/
theorem ek_biaxial_ellipsoid_perturbation_bridge (L : ℕ) (α β : ℝ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε),
        ∃ σ : (l : ℕ) → Equiv.Perm (Fin (2 * l + 1)),
          (∀ l ≤ L, ∀ j : Fin (2 * l + 1),
            let m : ℤ := ((σ l j : ℕ) : ℤ) - (l : ℤ)
            |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.val) -
              ((l : ℝ) * ((l : ℝ) + 1) +
                quadModeShift (biaxialBaseConst α β l) (biaxialQuadCoeff α β l) m * ε)| ≤
              C * ε ^ 2) ∧
          (α ≠ β →
            (∀ i : ℕ, (L + 1) ^ 2 ≤ i →
              (L : ℝ) * ((L : ℝ) + 1) + C * ε + C * ε ^ 2 <
                laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) i) ∧
            (∀ l ≤ L, ∀ j : Fin (2 * l + 1),
              laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.val) ≤
                (L : ℝ) * ((L : ℝ) + 1) + C * ε + C * ε ^ 2) ∧
            (∀ l₁ ≤ L, ∀ l₂ ≤ L, ∀ (j₁ : Fin (2 * l₁ + 1)) (j₂ : Fin (2 * l₂ + 1)),
              let m₁ : ℤ := ((σ l₁ j₁ : ℕ) : ℤ) - (l₁ : ℤ)
              let m₂ : ℤ := ((σ l₂ j₂ : ℕ) : ℤ) - (l₂ : ℤ)
              laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₁.val) =
                laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₂ ^ 2 + j₂.val) ↔
                  l₁ = l₂ ∧ |m₁| = |m₂|)) := by
  let D_fam := biaxialDirFam α β
  let M_fam := biaxialMassFam α β
  let σ_fam := biaxialSortedPerm α β
  let μ_fam := biaxialSortedShift α β
  let U₀ := sphereAxisymSubmodule L
  let μ₀ (r : ℕ) (_ : Fin 1) : ℝ :=
    quadModeShift (biaxialBaseConst α β r) (biaxialQuadCoeff α β r) 0
  obtain ⟨ε_both, hε_both_pos, K_both, hK_both_pos, hboth⟩ := exists_biaxial_both_approx L α β
  set M_sh : ℝ := ∑ l ∈ Finset.range (L + 1),
    (|biaxialBaseConst α β l| + |biaxialQuadCoeff α β l| * ((l : ℝ) ^ 2 + 1))
  have hM_sh_bound (l : ℕ) (hl : l ≤ L) (m : ℤ) (hm : |m| ≤ (l : ℤ)) :
      |quadModeShift (biaxialBaseConst α β l) (biaxialQuadCoeff α β l) m| ≤ M_sh := by
    have hterm : |quadModeShift (biaxialBaseConst α β l) (biaxialQuadCoeff α β l) m| ≤
        |biaxialBaseConst α β l| + |biaxialQuadCoeff α β l| * ((l : ℝ) ^ 2 + 1) := by
      rw [quadModeShift_def]
      have htri := abs_add_le (biaxialBaseConst α β l) (biaxialQuadCoeff α β l * (m : ℝ) ^ 2)
      have hmul_le : |biaxialQuadCoeff α β l * (m : ℝ) ^ 2| ≤
          |biaxialQuadCoeff α β l| * ((l : ℝ) ^ 2 + 1) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hm_real : |(m : ℝ)| ≤ (l : ℝ) := by exact_mod_cast hm
        have hsq : (m : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := by
          rw [← sq_abs (m : ℝ), ← sq_abs (l : ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hm_real.trans (le_abs_self _)) 2
        linarith
      linarith
    exact hterm.trans (Finset.single_le_sum
      (f := fun r : ℕ ↦ |biaxialBaseConst α β r| + |biaxialQuadCoeff α β r| * ((r : ℝ) ^ 2 + 1))
      (fun r _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  clear_value M_sh
  set C : ℝ := max K_both M_sh + 1
  have hC_ge_one : (1 : ℝ) ≤ C := by
    have : (0 : ℝ) ≤ max K_both M_sh := le_max_of_le_left hK_both_pos.le
    linarith
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  have hK_le : K_both ≤ C := (le_max_left K_both M_sh).trans (by linarith)
  have hM_sh_le : M_sh ≤ C := (le_max_right K_both M_sh).trans (by linarith)
  clear_value C
  set δ_gap : ℝ := if h : α ≠ β ∧ 1 ≤ L then
      (Finset.Icc 1 L).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h.2⟩⟩
        (fun l ↦ |biaxialQuadCoeff α β l|)
    else 1
  have hδ_pos : 0 < δ_gap := by
    dsimp only [δ_gap]
    split_ifs with h
    · refine (Finset.lt_inf'_iff _).mpr fun l hl ↦ abs_pos.mpr ?_
      exact biaxialQuadCoeff_ne_zero h.1 (Finset.mem_Icc.mp hl).1
    · exact zero_lt_one
  have hδ_le_c2 {l : ℕ} (hab : α ≠ β) (hl1 : 1 ≤ l) (hlL : l ≤ L) :
      δ_gap ≤ |biaxialQuadCoeff α β l| := by
    have hh : α ≠ β ∧ 1 ≤ L := ⟨hab, le_trans hl1 hlL⟩
    dsimp only [δ_gap]
    rw [dite_eq_left hh]
    exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hl1, hlL⟩)
  clear_value δ_gap
  set ε₀ : ℝ := min ε_both (min (1 / (8 * (C + 1))) (δ_gap / (8 * (C + 1))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min hε_both_pos (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_lt_both : ε < ε_both := hε_lt.trans_le (min_le_left _ _)
  have hε_lt_C : ε < 1 / (8 * (C + 1)) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_δ : ε < δ_gap / (8 * (C + 1)) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  clear_value ε₀
  have hCε_lt : C * ε < 1 / 8 := by
    have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 8 * (C + 1))).mp hε_lt_C
    linarith
  have hCε_lt_δ : C * ε < δ_gap / 8 := by
    have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 8 * (C + 1))).mp hε_lt_δ
    linarith
  have hε_lt_one : ε < 1 := by
    have : 1 * ε ≤ C * ε := mul_le_mul_of_nonneg_right hC_ge_one hε_pos.le
    linarith
  have hCε2_top : C * ε ^ 2 ≤ C * ε := by
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_pos hC_pos hε_pos).le hε_lt_one.le
  obtain ⟨haxes, hblk_top, htl_top, hblk_ax, htl_ax⟩ := hboth ε hε_pos hε_lt_both
  clear hboth
  refine ⟨haxes, fun hA hB ↦ ⟨σ_fam, ?_, fun hab ↦ ⟨?_, ?_, ?_⟩⟩⟩
  · intro l hl j
    have heig := pulled_ellipsoid_eigenvalue_eq hA hA hB (l ^ 2 + j.val)
    have hD_eq : D_fam ε = (closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)).comp
        (smoothEllipsoidPull hA hA hB).toLinearMap (smoothEllipsoidPull hA hA hB).toLinearMap := by
      dsimp only [D_fam, biaxialDirFam]
      rw [dite_eq_left haxes]
    have hM_eq : M_fam ε = (closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB)).comp
        (smoothEllipsoidPull hA hA hB).toLinearMap (smoothEllipsoidPull hA hA hB).toLinearMap := by
      dsimp only [M_fam, biaxialMassFam]
      rw [dite_eq_left haxes]
    rw [heig, ← hD_eq, ← hM_eq]
    exact (hblk_top l hl j).trans (mul_le_mul_of_nonneg_right hK_le (sq_nonneg ε))
  · intro i hi
    have heig := pulled_ellipsoid_eigenvalue_eq hA hA hB i
    have hD_eq : D_fam ε = (closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)).comp
        (smoothEllipsoidPull hA hA hB).toLinearMap (smoothEllipsoidPull hA hA hB).toLinearMap := by
      dsimp only [D_fam, biaxialDirFam]
      rw [dite_eq_left haxes]
    have hM_eq : M_fam ε = (closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB)).comp
        (smoothEllipsoidPull hA hA hB).toLinearMap (smoothEllipsoidPull hA hA hB).toLinearMap := by
      dsimp only [M_fam, biaxialMassFam]
      rw [dite_eq_left haxes]
    have hlo := htl_top i hi
    rw [heig, ← hD_eq, ← hM_eq]
    have hgap : (L : ℝ) * ((L : ℝ) + 1) + 2 ≤
        ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) :=
      sphere_eig_gap_ge_two (Nat.lt_succ_self L)
    have hKε : K_both * ε ≤ C * ε := mul_le_mul_of_nonneg_right hK_le hε_pos.le
    have hCε2 : C * ε ^ 2 ≤ C * ε := hCε2_top
    linarith only [hlo, hgap, hKε, hCε2, hCε_lt]
  · intro l hl j
    have heig := pulled_ellipsoid_eigenvalue_eq hA hA hB (l ^ 2 + j.val)
    have hD_eq : D_fam ε = (closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)).comp
        (smoothEllipsoidPull hA hA hB).toLinearMap (smoothEllipsoidPull hA hA hB).toLinearMap := by
      dsimp only [D_fam, biaxialDirFam]
      rw [dite_eq_left haxes]
    have hM_eq : M_fam ε = (closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB)).comp
        (smoothEllipsoidPull hA hA hB).toLinearMap (smoothEllipsoidPull hA hA hB).toLinearMap := by
      dsimp only [M_fam, biaxialMassFam]
      rw [dite_eq_left haxes]
    have happ := (abs_le.mp (hblk_top l hl j)).2
    rw [heig, ← hD_eq, ← hM_eq]
    have hm_abs : |((σ_fam l j : ℕ) : ℤ) - (l : ℤ)| ≤ (l : ℤ) := by
      have hlt_s := (σ_fam l j).isLt
      exact abs_le.mpr ⟨by omega, by omega⟩
    have hμ_le : μ_fam l j ≤ C :=
      (le_abs_self _).trans ((hM_sh_bound l hl _ hm_abs).trans hM_sh_le)
    have hll : (l : ℝ) * ((l : ℝ) + 1) ≤ (L : ℝ) * ((L : ℝ) + 1) := by
      rcases eq_or_lt_of_le hl with rfl | hlt
      · exact le_rfl
      · exact (sphere_eig_strictMono hlt).le
    have hμe : μ_fam l j * ε ≤ C * ε := mul_le_mul_of_nonneg_right hμ_le hε_pos.le
    have hKe : K_both * ε ^ 2 ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg ε)
    linarith only [happ, hll, hμe, hKe]
  · intro l₁ hl₁ l₂ hl₂ j₁ j₂
    let m₁ : ℤ := ((σ_fam l₁ j₁ : ℕ) : ℤ) - (l₁ : ℤ)
    let m₂ : ℤ := ((σ_fam l₂ j₂ : ℕ) : ℤ) - (l₂ : ℤ)
    have hD_eq : D_fam ε = (closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)).comp
        (smoothEllipsoidPull hA hA hB).toLinearMap (smoothEllipsoidPull hA hA hB).toLinearMap := by
      dsimp only [D_fam, biaxialDirFam]
      rw [dite_eq_left haxes]
    have hM_eq : M_fam ε = (closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB)).comp
        (smoothEllipsoidPull hA hA hB).toLinearMap (smoothEllipsoidPull hA hA hB).toLinearMap := by
      dsimp only [M_fam, biaxialMassFam]
      rw [dite_eq_left haxes]
    have happ_el (l : ℕ) (hl : l ≤ L) (j : Fin (2 * l + 1)) :
        |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.val) -
          ((l : ℝ) * ((l : ℝ) + 1) + μ_fam l j * ε)| ≤ C * ε ^ 2 := by
      rw [pulled_ellipsoid_eigenvalue_eq hA hA hB, ← hD_eq, ← hM_eq]
      exact (hblk_top l hl j).trans (mul_le_mul_of_nonneg_right hK_le (sq_nonneg ε))
    have hμ_abs (l : ℕ) (hl : l ≤ L) (j : Fin (2 * l + 1)) : |μ_fam l j| ≤ C := by
      have hm_le : |((σ_fam l j : ℕ) : ℤ) - (l : ℤ)| ≤ (l : ℤ) := by
        have := (σ_fam l j).isLt
        exact abs_le.mpr ⟨by omega, by omega⟩
      exact (hM_sh_bound l hl _ hm_le).trans hM_sh_le
    constructor
    · intro heq_lam
      have hl_eq : l₁ = l₂ := by
        by_contra hne_l
        have hsep : 2 ≤ |(l₁ : ℝ) * ((l₁ : ℝ) + 1) - (l₂ : ℝ) * ((l₂ : ℝ) + 1)| := by
          rcases lt_or_gt_of_ne hne_l with hlt | hgt
          · have hg := sphere_eig_gap_ge_two hlt
            rw [abs_of_nonpos (by linarith only [hg])]
            linarith only [hg]
          · have hg := sphere_eig_gap_ge_two hgt
            rw [abs_of_nonneg (by linarith only [hg])]
            linarith only [hg]
        have ha1 := happ_el l₁ hl₁ j₁
        have ha2 := happ_el l₂ hl₂ j₂
        rw [heq_lam] at ha1
        have hdiff : |(l₁ : ℝ) * ((l₁ : ℝ) + 1) - (l₂ : ℝ) * ((l₂ : ℝ) + 1)| ≤
            (|μ_fam l₁ j₁| + |μ_fam l₂ j₂|) * ε + 2 * C * ε ^ 2 := by
          have htri : |((l₂ : ℝ) * ((l₂ : ℝ) + 1) + μ_fam l₂ j₂ * ε) -
              ((l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_fam l₁ j₁ * ε)| ≤ 2 * (C * ε ^ 2) := by
            calc |((l₂ : ℝ) * ((l₂ : ℝ) + 1) + μ_fam l₂ j₂ * ε) -
                  ((l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_fam l₁ j₁ * ε)|
                = |(laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₂ ^ 2 + j₂.val) -
                    ((l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_fam l₁ j₁ * ε)) -
                  (laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₂ ^ 2 + j₂.val) -
                    ((l₂ : ℝ) * ((l₂ : ℝ) + 1) + μ_fam l₂ j₂ * ε))| := by ring_nf
              _ ≤ _ := (abs_sub _ _).trans (by linarith only [ha1, ha2])
          have hmu_tri : |(μ_fam l₂ j₂ - μ_fam l₁ j₁) * ε| ≤
              (|μ_fam l₁ j₁| + |μ_fam l₂ j₂|) * ε := by
            rw [abs_mul, abs_of_pos hε_pos]
            exact mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (add_comm _ _).le) hε_pos.le
          have hrev : |(l₁ : ℝ) * ((l₁ : ℝ) + 1) - (l₂ : ℝ) * ((l₂ : ℝ) + 1)| ≤
              |((l₂ : ℝ) * ((l₂ : ℝ) + 1) + μ_fam l₂ j₂ * ε) -
                ((l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_fam l₁ j₁ * ε)| +
              |(μ_fam l₂ j₂ - μ_fam l₁ j₁) * ε| := by
            calc |(l₁ : ℝ) * ((l₁ : ℝ) + 1) - (l₂ : ℝ) * ((l₂ : ℝ) + 1)|
                = |(((l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_fam l₁ j₁ * ε) -
                    ((l₂ : ℝ) * ((l₂ : ℝ) + 1) + μ_fam l₂ j₂ * ε)) +
                  (μ_fam l₂ j₂ - μ_fam l₁ j₁) * ε| := by ring_nf
              _ ≤ _ := by rw [abs_sub_comm]; exact abs_add_le _ _
          linarith only [htri, hmu_tri, hrev]
        have hmu_le : (|μ_fam l₁ j₁| + |μ_fam l₂ j₂|) * ε ≤ 2 * (C * ε) := by
          have h1 := hμ_abs l₁ hl₁ j₁
          have h2 := hμ_abs l₂ hl₂ j₂
          have hsum : |μ_fam l₁ j₁| + |μ_fam l₂ j₂| ≤ 2 * C := by linarith only [h1, h2]
          calc (|μ_fam l₁ j₁| + |μ_fam l₂ j₂|) * ε ≤ (2 * C) * ε :=
                mul_le_mul_of_nonneg_right hsum hε_pos.le
            _ = 2 * (C * ε) := by ring
        have hCε2 : C * ε ^ 2 ≤ C * ε := hCε2_top
        linarith only [hsep, hdiff, hmu_le, hCε2, hCε_lt]
      subst hl_eq
      refine ⟨rfl, ?_⟩
      rcases eq_or_ne l₁ 0 with rfl | hl1_ne
      · have hj1 : j₁ = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hj2 : j₂ = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hj1
        subst hj2
        rfl
      · by_contra hm_ne
        have hl1_ge : 1 ≤ l₁ := Nat.pos_of_ne_zero hl1_ne
        have hc2_gap := abs_le_abs_quadModeShift_sub (biaxialBaseConst α β l₁)
          (biaxialQuadCoeff α β l₁) hm_ne
        have hδ_le := (hδ_le_c2 hab hl1_ge hl₁).trans hc2_gap
        have ha1 := happ_el l₁ hl₁ j₁
        have ha2 := happ_el l₁ hl₁ j₂
        rw [heq_lam] at ha1
        have htri : |μ_fam l₁ j₁ - μ_fam l₁ j₂| * ε ≤ 2 * (C * ε ^ 2) := by
          calc |μ_fam l₁ j₁ - μ_fam l₁ j₂| * ε
              = |(μ_fam l₁ j₁ - μ_fam l₁ j₂) * ε| := by rw [abs_mul, abs_of_pos hε_pos]
            _ = |(laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₂.val) -
                  ((l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_fam l₁ j₂ * ε)) -
                (laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₂.val) -
                  ((l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_fam l₁ j₁ * ε))| := by ring_nf
            _ ≤ _ := (abs_sub _ _).trans (by linarith only [ha1, ha2])
        have h1 : δ_gap * ε ≤ |μ_fam l₁ j₁ - μ_fam l₁ j₂| * ε :=
          mul_le_mul_of_nonneg_right hδ_le hε_pos.le
        have h1' : C * ε ^ 2 < (1 / 8) * (δ_gap * ε) := by
          calc C * ε ^ 2 = (C * ε) * ε := by ring
            _ < (δ_gap / 8) * ε := mul_lt_mul_of_pos_right hCε_lt_δ hε_pos
            _ = (1 / 8) * (δ_gap * ε) := by ring
        have hδe_pos : 0 < δ_gap * ε := mul_pos hδ_pos hε_pos
        linarith only [htri, h1, h1', hδe_pos]
    · rintro ⟨rfl, hm_eq⟩
      set m_nat : ℕ := m₁.natAbs
      have hm1_abs : |m₁| = (m_nat : ℤ) := Int.abs_eq_natAbs m₁
      have hm2_abs : |m₂| = (m_nat : ℤ) := hm_eq.symm.trans hm1_abs
      clear_value m_nat
      rcases eq_or_ne m_nat 0 with hm0 | hm_pos
      · have h1 : m₁ = 0 := abs_eq_zero.mp (by simp [hm1_abs, hm0])
        have h2 : m₂ = 0 := abs_eq_zero.mp (by simp [hm2_abs, hm0])
        have hjeq : j₁ = j₂ := (σ_fam l₁).injective (Fin.ext (by omega))
        rw [hjeq]
      · have hm1_ge : 1 ≤ m_nat := Nat.pos_of_ne_zero hm_pos
        have hm_le_l : m_nat ≤ l₁ := by
          have := (σ_fam l₁ j₁).isLt
          have : (m_nat : ℤ) ≤ (l₁ : ℤ) := by
            rw [← hm1_abs]
            exact abs_le.mpr ⟨by omega, by omega⟩
          exact_mod_cast this
        have hl1_ge : 1 ≤ l₁ := le_trans hm1_ge hm_le_l
        have hc2_ne := biaxialQuadCoeff_ne_zero hab hl1_ge
        obtain ⟨j₀, ⟨hj₀_lt, hj₀_iff, hj₀_gap⟩, _⟩ :=
          exists_adjacent_pair_sortedModePerm (biaxialBaseConst α β l₁) hc2_ne hm1_ge hm_le_l
        have hj1_or := (hj₀_iff j₁).mp hm1_abs
        have hj2_or := (hj₀_iff j₂).mp hm2_abs
        suffices hpair : laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₀) =
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₀ + 1) by
          rcases hj1_or with h1 | h1
          · rcases hj2_or with h2 | h2
            · rw [h1, h2]
            · rw [h1, h2, ← Nat.add_assoc]
              exact hpair
          · rcases hj2_or with h2 | h2
            · rw [h1, h2, ← Nat.add_assoc]
              exact hpair.symm
            · rw [h1, h2]
        let μ_m : ℝ := quadModeShift (biaxialBaseConst α β l₁) (biaxialQuadCoeff α β l₁) m_nat
        let α_lo : ℝ := (l₁ : ℝ) * ((l₁ : ℝ) + 1) + (μ_m - δ_gap / 3) * ε
        let α_hi : ℝ := (l₁ : ℝ) * ((l₁ : ℝ) + 1) + (μ_m + δ_gap / 3) * ε
        have hα_lo_eq : α_lo = (l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_m * ε - (1 / 3) * (δ_gap * ε) := by
          dsimp only [α_lo]
          ring
        have hα_hi_eq : α_hi = (l₁ : ℝ) * ((l₁ : ℝ) + 1) + μ_m * ε + (1 / 3) * (δ_gap * ε) := by
          dsimp only [α_hi]
          ring
        have hδe_pos : 0 < δ_gap * ε := mul_pos hδ_pos hε_pos
        have hCε2_lt_d3 : C * ε ^ 2 < (1 / 3) * (δ_gap * ε) := by
          have hc8 : C * ε ^ 2 < (1 / 8) * (δ_gap * ε) := by
            calc C * ε ^ 2 = (C * ε) * ε := by ring
              _ < (δ_gap / 8) * ε := mul_lt_mul_of_pos_right hCε_lt_δ hε_pos
              _ = (1 / 8) * (δ_gap * ε) := by ring
          linarith only [hc8, hδe_pos]
        have hμ_j0 : μ_fam l₁ ⟨j₀, by omega⟩ = μ_m := by
          dsimp only [μ_fam, biaxialSortedShift, biaxialSortedPerm]
          rw [quadModeShift_eq_iff_abs_eq _ hc2_ne, (hj₀_iff ⟨j₀, by omega⟩).mpr (Or.inl rfl),
            abs_of_nonneg (Nat.cast_nonneg m_nat)]
        have hμ_j01 : μ_fam l₁ ⟨j₀ + 1, hj₀_lt⟩ = μ_m := by
          dsimp only [μ_fam, biaxialSortedShift, biaxialSortedPerm]
          rw [quadModeShift_eq_iff_abs_eq _ hc2_ne, (hj₀_iff ⟨j₀ + 1, hj₀_lt⟩).mpr (Or.inr rfl),
            abs_of_nonneg (Nat.cast_nonneg m_nat)]
        have hμ_m_abs : |μ_m| ≤ C := by
          rw [← hμ_j0]
          exact hμ_abs l₁ hl₁ ⟨j₀, by omega⟩
        have hδ_le_2C : δ_gap ≤ 2 * C := by
          have hc2_eq : biaxialQuadCoeff α β l₁ =
              quadModeShift (biaxialBaseConst α β l₁) (biaxialQuadCoeff α β l₁) 1 -
                quadModeShift (biaxialBaseConst α β l₁) (biaxialQuadCoeff α β l₁) 0 := by
            rw [quadModeShift_def, quadModeShift_def]
            ring
          have h1_le : |quadModeShift (biaxialBaseConst α β l₁) (biaxialQuadCoeff α β l₁) 1| ≤ C :=
            (hM_sh_bound l₁ hl₁ 1 (by exact_mod_cast hl1_ge)).trans hM_sh_le
          have h0_le : |quadModeShift (biaxialBaseConst α β l₁) (biaxialQuadCoeff α β l₁) 0| ≤ C :=
            (hM_sh_bound l₁ hl₁ 0 (by positivity)).trans hM_sh_le
          have hc2_le : |biaxialQuadCoeff α β l₁| ≤ 2 * C := by
            rw [hc2_eq]
            exact (abs_sub _ _).trans (by linarith only [h1_le, h0_le])
          exact (hδ_le_c2 hab hl1_ge hl₁).trans hc2_le
        have hm_hi_2ce : μ_m * ε + (1 / 3) * (δ_gap * ε) ≤ 2 * (C * ε) := by
          have h1 : μ_m + δ_gap / 3 ≤ 2 * C :=
            by linarith only [le_abs_self μ_m, hμ_m_abs, hδ_le_2C, hδ_pos]
          calc μ_m * ε + (1 / 3) * (δ_gap * ε) = (μ_m + δ_gap / 3) * ε := by ring
            _ ≤ (2 * C) * ε := mul_le_mul_of_nonneg_right h1 hε_pos.le
            _ = 2 * (C * ε) := by ring
        have hm_lo_53ce : -(5 / 3) * (C * ε) ≤ μ_m * ε - (1 / 3) * (δ_gap * ε) := by
          have h1 : -(C + 2 * C / 3) ≤ μ_m - δ_gap / 3 :=
            by linarith only [neg_abs_le μ_m, hμ_m_abs, hδ_le_2C]
          calc -(5 / 3) * (C * ε) = -(C + 2 * C / 3) * ε := by ring
            _ ≤ (μ_m - δ_gap / 3) * ε := mul_le_mul_of_nonneg_right h1 hε_pos.le
            _ = μ_m * ε - (1 / 3) * (δ_gap * ε) := by ring
        have hα_hi_le_tail : α_hi ≤ (D_fam ε).courantFischer (M_fam ε) ⊤ ((L + 1) ^ 2) := by
          have htl := htl_top ((L + 1) ^ 2) le_rfl
          have hll : (l₁ : ℝ) * ((l₁ : ℝ) + 1) + 2 ≤
              ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) :=
            sphere_eig_gap_ge_two (Nat.lt_succ_of_le hl₁)
          have hk_e : K_both * ε ≤ C * ε := mul_le_mul_of_nonneg_right hK_le hε_pos.le
          linarith only [htl, hll, hm_hi_2ce, hk_e, hCε_lt, hα_hi_eq]
        let D_el := closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)
        let M_el := closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB)
        have hcf_el_top : (D_fam ε).courantFischer (M_fam ε) ⊤ ((L + 1) ^ 2) =
            D_el.courantFischer M_el ⊤ ((L + 1) ^ 2) := by
          rw [← laplaceEigenvalue_eq_smooth
            (nonempty_courantFischerSet_ellipsoid hA hA hB ((L + 1) ^ 2)),
            pulled_ellipsoid_eigenvalue_eq hA hA hB, ← hD_eq, ← hM_eq]
        have hBdd : BddAbove ((D_el - α_hi • M_el).negDefDims ⊤) :=
          (bddAbove_negDefDims_of_le_courantFischer isPosDefOn_closedMassBilinForm
            closedDirichletBilinForm_isNonnegOn (hcf_el_top ▸ hα_hi_le_tail)).1
        have h_lo : α_lo < laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₀) := by
          have ha := (abs_le.mp (happ_el l₁ hl₁ ⟨j₀, by omega⟩)).1
          rw [hμ_j0] at ha
          linarith only [ha, hCε2_lt_d3, hα_lo_eq]
        have h_hi : laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₀ + 1) < α_hi := by
          have ha := (abs_le.mp (happ_el l₁ hl₁ ⟨j₀ + 1, hj₀_lt⟩)).2
          rw [hμ_j01] at ha
          rw [Nat.add_assoc]
          linarith only [ha, hCε2_lt_d3, hα_hi_eq]
        have h_prev (_ : 0 < l₁ ^ 2 + j₀) :
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₀ - 1) ≤ α_lo := by
          rcases eq_or_ne j₀ 0 with rfl | hj₀_ne
          · have hidx : l₁ ^ 2 + 0 - 1 = (l₁ - 1) ^ 2 + 2 * (l₁ - 1) := by
              obtain ⟨k, rfl⟩ : ∃ k, l₁ = k + 1 := ⟨l₁ - 1, by omega⟩
              simp only [add_zero, Nat.add_sub_cancel]
              calc (k + 1) ^ 2 - 1 = (k ^ 2 + 2 * k + 1) - 1 := by
                    congr 1
                    ring
                _ = k ^ 2 + 2 * k := Nat.add_sub_cancel _ 1
            rw [hidx]
            let j_prev : Fin (2 * (l₁ - 1) + 1) := ⟨2 * (l₁ - 1), by omega⟩
            have ha := (abs_le.mp (happ_el (l₁ - 1) (by omega) j_prev)).2
            have hμ_prev : μ_fam (l₁ - 1) j_prev ≤ C :=
              (le_abs_self _).trans (hμ_abs (l₁ - 1) (by omega) j_prev)
            have hdeg_gap : ((l₁ - 1 : ℕ) : ℝ) * (((l₁ - 1 : ℕ) : ℝ) + 1) + 2 ≤
                (l₁ : ℝ) * ((l₁ : ℝ) + 1) :=
              sphere_eig_gap_ge_two (by omega : l₁ - 1 < l₁)
            have hp_e : μ_fam (l₁ - 1) j_prev * ε ≤ C * ε :=
              mul_le_mul_of_nonneg_right hμ_prev hε_pos.le
            linarith only [ha, hdeg_gap, hp_e, hm_lo_53ce, hCε2_top, hCε_lt, hα_lo_eq]
          · have hidx : l₁ ^ 2 + j₀ - 1 = l₁ ^ 2 + (j₀ - 1) := by omega
            rw [hidx]
            let j' : Fin (2 * l₁ + 1) := ⟨j₀ - 1, by omega⟩
            have ha := (abs_le.mp (happ_el l₁ hl₁ j')).2
            have hmono := monotone_quadModeShift_sortedModePerm (biaxialBaseConst α β l₁)
              (biaxialQuadCoeff α β l₁) l₁
            have hle_j0 : μ_fam l₁ j' ≤ μ_m := by
              rw [← hμ_j0]
              exact hmono (show j' ≤ ⟨j₀, by omega⟩ by rw [Fin.le_def]; dsimp [j']; omega)
            have hgap_j' := (hδ_le_c2 hab hl1_ge hl₁).trans
              (hj₀_gap j' (by dsimp [j']; omega) (by dsimp [j']; omega))
            have hμ_j'_le : μ_fam l₁ j' ≤ μ_m - δ_gap := by
              dsimp only [μ_fam, biaxialSortedShift, biaxialSortedPerm, μ_m] at hle_j0 ⊢
              rw [abs_of_nonpos (by linarith only [hle_j0])] at hgap_j'
              linarith only [hgap_j']
            have hj'_e : μ_fam l₁ j' * ε ≤ μ_m * ε - δ_gap * ε := by
              calc μ_fam l₁ j' * ε ≤ (μ_m - δ_gap) * ε :=
                    mul_le_mul_of_nonneg_right hμ_j'_le hε_pos.le
                _ = μ_m * ε - δ_gap * ε := by ring
            linarith only [ha, hj'_e, hCε2_lt_d3, hδe_pos, hα_lo_eq]
        have h_axisym : (D_el - α_lo • M_el).negInertiaIndex (biaxialAxisymSubmodule hA hB L) =
            (D_el - α_hi • M_el).negInertiaIndex (biaxialAxisymSubmodule hA hB L) := by
          have heq_sub (μ : ℝ) : (D_fam ε - μ • M_fam ε) =
              (D_el - μ • M_el).comp (smoothEllipsoidPull hA hA hB).toLinearMap
                (smoothEllipsoidPull hA hA hB).toLinearMap := by
            ext u v
            simp only [hD_eq, hM_eq, D_el, M_el, LinearMap.sub_apply, LinearMap.smul_apply,
              BilinForm.comp_apply]
          have htrans (μ : ℝ) :
              (D_el - μ • M_el).negInertiaIndex (biaxialAxisymSubmodule hA hB L) =
                (D_fam ε - μ • M_fam ε).negInertiaIndex U₀ := by
            rw [← map_sphereAxisymSubmodule hA hB L, heq_sub μ]
            exact (negInertiaIndex_comp_equiv (D_el - μ • M_el)
              (smoothEllipsoidPull hA hA hB) U₀).symm
          rw [htrans α_lo, htrans α_hi]
          have hM_fam_pos : (M_fam ε).IsPosDefOn U₀ := by
            rw [hM_eq]
            exact isPosDefOn_comp_equiv isPosDefOn_closedMassBilinForm
              (smoothEllipsoidPull hA hA hB) U₀
          have hD_fam_nn : (D_fam ε).IsNonnegOn U₀ := by
            rw [hD_eq]
            exact isNonnegOn_comp_equiv closedDirichletBilinForm_isNonnegOn
              (smoothEllipsoidPull hA hA hB) U₀
          have hne_fam (r : ℕ) : ((D_fam ε).courantFischerSet (M_fam ε) U₀ r).Nonempty := by
            obtain ⟨_, W, ⟨hWU, hFin, hDim⟩, rfl⟩ := nonempty_courantFischerSet_sphereAxisym L r
            exact ⟨_, W, ⟨hWU, hFin, hDim⟩, rfl⟩
          have hhi_le_ax : α_hi ≤ (D_fam ε).courantFischer (M_fam ε) U₀ (L + 1) := by
            have hll : (l₁ : ℝ) * ((l₁ : ℝ) + 1) + 2 ≤
                ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) :=
              sphere_eig_gap_ge_two (Nat.lt_succ_of_le hl₁)
            have hk_e : K_both * ε ≤ C * ε := mul_le_mul_of_nonneg_right hK_le hε_pos.le
            linarith only [htl_ax, hll, hm_hi_2ce, hk_e, hCε_lt, hα_hi_eq]
          have hlo_lt_hi : α_lo < α_hi := by
            linarith only [hα_lo_eq, hα_hi_eq, hδe_pos]
          obtain ⟨hBdd_hi, hIdx_hi_le⟩ :=
            bddAbove_negDefDims_of_le_courantFischer hM_fam_pos hD_fam_nn hhi_le_ax
          obtain ⟨hBdd_lo, _⟩ :=
            bddAbove_negDefDims_of_le_courantFischer hM_fam_pos hD_fam_nn
              (hlo_lt_hi.le.trans hhi_le_ax)
          have hiff_le (k : ℕ) : k ≤ (D_fam ε - α_lo • M_fam ε).negInertiaIndex U₀ ↔
              k ≤ (D_fam ε - α_hi • M_fam ε).negInertiaIndex U₀ := by
            rcases eq_or_ne k 0 with rfl | hk_pos
            · simp
            · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
              rw [← courantFischer_lt_iff_negInertiaIndex hM_fam_pos hD_fam_nn (hne_fam r) hBdd_lo,
                ← courantFischer_lt_iff_negInertiaIndex hM_fam_pos hD_fam_nn (hne_fam r) hBdd_hi]
              constructor
              · exact fun h ↦ h.trans hlo_lt_hi
              · intro hlt_hi
                have hr_le_L : r ≤ L := by
                  by_contra hgt
                  have hidx := (courantFischer_lt_iff_negInertiaIndex hM_fam_pos hD_fam_nn
                    (hne_fam r) hBdd_hi).mp hlt_hi
                  omega
                have hax_err : |(D_fam ε).courantFischer (M_fam ε) U₀ r -
                    ((r : ℝ) * ((r : ℝ) + 1) + μ₀ r 0 * ε)| ≤ C * ε ^ 2 :=
                  (hblk_ax r hr_le_L).trans (mul_le_mul_of_nonneg_right hK_le (sq_nonneg ε))
                by_cases hrl : r = l₁
                · subst hrl
                  have h0_ne_m : |(0 : ℤ)| ≠ |(m_nat : ℤ)| := by
                    rw [abs_zero, abs_of_nonneg (Nat.cast_nonneg m_nat)]
                    exact ne_comm.mp (Nat.cast_ne_zero.mpr hm_pos)
                  have hgap0 := (hδ_le_c2 hab hl1_ge hl₁).trans
                    (abs_le_abs_quadModeShift_sub (biaxialBaseConst α β r)
                      (biaxialQuadCoeff α β r) h0_ne_m)
                  have hμ0_le : μ₀ r 0 ≤ μ_m - δ_gap := by
                    have ha1 := (abs_le.mp hax_err).1
                    have hlt_m : μ₀ r 0 * ε < (μ_m + δ_gap) * ε := by
                      rw [add_mul]
                      linarith only [hlt_hi, ha1, hCε2_lt_d3, hδe_pos, hα_hi_eq]
                    have hlt_m' : μ₀ r 0 < μ_m + δ_gap :=
                      (mul_lt_mul_iff_left₀ hε_pos).mp hlt_m
                    dsimp only [μ₀, μ_m] at hlt_m' ⊢
                    rcases le_or_gt
                        (quadModeShift (biaxialBaseConst α β r) (biaxialQuadCoeff α β r) 0 -
                          quadModeShift (biaxialBaseConst α β r) (biaxialQuadCoeff α β r) m_nat) 0
                      with hneg | hpos_d
                    · rw [abs_of_nonpos hneg] at hgap0
                      linarith only [hgap0]
                    · rw [abs_of_pos hpos_d] at hgap0
                      linarith only [hgap0, hlt_m']
                  have h0_e : μ₀ r 0 * ε ≤ μ_m * ε - δ_gap * ε := by
                    calc μ₀ r 0 * ε ≤ (μ_m - δ_gap) * ε :=
                          mul_le_mul_of_nonneg_right hμ0_le hε_pos.le
                      _ = μ_m * ε - δ_gap * ε := by ring
                  have ha2 := (abs_le.mp hax_err).2
                  linarith only [ha2, h0_e, hCε2_lt_d3, hδe_pos, hα_lo_eq]
                · have hμ0_abs : |μ₀ r 0| ≤ C :=
                    (hM_sh_bound r hr_le_L 0 (by positivity)).trans hM_sh_le
                  rcases lt_or_gt_of_ne hrl with hlt_r | hgt_r
                  · have hdeg : (r : ℝ) * ((r : ℝ) + 1) + 2 ≤ (l₁ : ℝ) * ((l₁ : ℝ) + 1) :=
                      sphere_eig_gap_ge_two hlt_r
                    have h0_le_ce : μ₀ r 0 * ε ≤ C * ε :=
                      mul_le_mul_of_nonneg_right (le_abs_self _ |>.trans hμ0_abs) hε_pos.le
                    have ha2 := (abs_le.mp hax_err).2
                    linarith only [ha2, hdeg, h0_le_ce, hm_lo_53ce, hCε2_top, hCε_lt, hα_lo_eq]
                  · exfalso
                    have hdeg : (l₁ : ℝ) * ((l₁ : ℝ) + 1) + 2 ≤ (r : ℝ) * ((r : ℝ) + 1) :=
                      sphere_eig_gap_ge_two hgt_r
                    have h0_ge_ce : -(C * ε) ≤ μ₀ r 0 * ε := by
                      calc -(C * ε) = (-C) * ε := by ring
                        _ ≤ μ₀ r 0 * ε := mul_le_mul_of_nonneg_right
                              (by linarith only [neg_abs_le (μ₀ r 0), hμ0_abs]) hε_pos.le
                    have ha1 := (abs_le.mp hax_err).1
                    linarith only [ha1, hlt_hi, hdeg, h0_ge_ce, hm_hi_2ce, hCε2_top, hCε_lt,
                      hα_hi_eq]
          exact le_antisymm ((hiff_le _).mp le_rfl) ((hiff_le _).mpr le_rfl)
        exact laplaceEigenvalue_biaxial_pair_eq hA hB L (l₁ ^ 2 + j₀) hBdd h_prev h_lo h_hi h_axisym

/-! ### 2. Closed Ground Producers for Biaxial Shift Coefficients -/

/-- Closed `0`-parameter ground producer for `biaxialBaseConst` at `(1, 0, 1)`. -/
def unitBiaxConst : ℝ := biaxialBaseConst 1 0 1

/-- Closed `0`-parameter ground producer for `biaxialQuadCoeff` at `(1, 0, 1)`. -/
def unitBiaxQuad : ℝ := biaxialQuadCoeff 1 0 1

/-- Rational evaluation of the biaxial ground producers `unitBiaxConst` and `unitBiaxQuad`. -/
theorem bridge_ground_producers_eq :
    unitBiaxConst = -8 / 5 ∧ unitBiaxQuad = -8 / 5 := by
  norm_num [unitBiaxConst, unitBiaxQuad, biaxialBaseConst, biaxialQuadCoeff]

end TauCeti.Manifold
