module

public import PaperLib.Geometry.Riemannian.EllipsoidBlock
public import PaperLib.Geometry.Riemannian.EllipsoidForm
public import PaperLib.Geometry.Riemannian.EllipsoidHarm
public import PaperLib.Geometry.Riemannian.EllipsoidMinmax
public import PaperLib.Geometry.Riemannian.EllipsoidSplit

/-!
# Triaxial Ellipsoid Four-Block Variational Perturbation Bridge

Unifies the global metric/form perturbation pullbacks on `UnitSphereTwo` (`EllipsoidForm`),
real solid spherical harmonic ladder operators and Kelvin tridiagonal matrix evaluations
(`EllipsoidLadder`, `EllipsoidHarm`), sorted symmetric tridiagonal and quadratic mode bases
(`EllipsoidBlock`), degenerate Courant–Fischer min-max perturbation bounds (`EllipsoidMinmax`),
and discrete dihedral `D_{2 L + 1}` inertia splitting (`EllipsoidSplit`) to establish full
machine-checked proofs of Eswarathasan–Kolokolnikov's biaxial and triaxial ellipsoid perturbation
theorems (DOI `10.1093/imamat/hxab045`, Theorems 2 and 4).

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

open Bundle LinearMap Manifold MeasureTheory Metric Module MvPolynomial Set TauCeti.Probability
open LinearMap (BilinForm)
open PaperLib.Geometry.Riemannian
  (integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure)
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti
  TauCeti.WithMetric

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Normalized Smooth Spherical Harmonics and Spectral Gap on `S²` -/

/-- Smooth polynomial restriction on `UnitSphereTwo` normalized by `(Vol(S²))^{-1/2}` so that
`closedMassBilinForm (𝓡 2) UnitSphereTwo` matches the `L²(uniformSphereMeasure)` inner product. -/
def normSpherePoly (P : MvPolynomial (Fin 3) ℝ) : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  (Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ • smoothSpherePoly P

/-- Standard `(2 l + 1)`-element smooth spherical harmonic family on `UnitSphereTwo`. -/
def stdHarmBasis (l : ℕ) (j : Fin (2 * l + 1)) : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  if j.val ≤ l then normSpherePoly (realHarmCos l j.val)
  else normSpherePoly (realHarmSin l (j.val - l))

/-- Definitional unfolding of `normSpherePoly`. -/
theorem normSpherePoly_def (P : MvPolynomial (Fin 3) ℝ) :
    normSpherePoly P =
      (Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ • smoothSpherePoly P :=
  rfl

/-- Pointwise evaluation of `normSpherePoly P` on `UnitSphereTwo`. -/
@[simp]
theorem normSpherePoly_apply (P : MvPolynomial (Fin 3) ℝ) (u : UnitSphereTwo) :
    normSpherePoly P u =
      (Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ * sphereEval P u := by
  rw [normSpherePoly_def]
  dsimp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [smoothSpherePoly_apply]

/-- Definitional unfolding of `stdHarmBasis`. -/
theorem stdHarmBasis_def (l : ℕ) (j : Fin (2 * l + 1)) :
    stdHarmBasis l j =
      if j.val ≤ l then normSpherePoly (realHarmCos l j.val)
      else normSpherePoly (realHarmSin l (j.val - l)) :=
  rfl

private theorem totalVol_sphere_pos : 0 < riemannianTotalVolume (𝓡 2) UnitSphereTwo := by
  have hne : smoothSpherePoly 1 ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 ⟨EuclideanSpace.single 0 1, by simp⟩
    simp [smoothSpherePoly_apply] at h1
  have hpos := isPosDefOn_closedMassBilinForm (I := 𝓡 2) (M := UnitSphereTwo)
    (smoothSpherePoly 1) Submodule.mem_top hne
  have heq : closedMassBilinForm (𝓡 2) UnitSphereTwo (smoothSpherePoly 1) (smoothSpherePoly 1) =
      riemannianTotalVolume (𝓡 2) UnitSphereTwo := by
    rw [closedMassBilinForm_apply,
      integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure (d := 2), smul_eq_mul]
    simp [smoothSpherePoly_apply]
  rwa [heq] at hpos

private theorem inv_sqrt_sq_mul_totalVol :
    (Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ *
        ((Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ *
          riemannianTotalVolume (𝓡 2) UnitSphereTwo) = 1 := by
  have hV := totalVol_sphere_pos
  set s : ℝ := Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  have hsq : riemannianTotalVolume (𝓡 2) UnitSphereTwo = s * s := (Real.mul_self_sqrt hV.le).symm
  calc s⁻¹ * (s⁻¹ * riemannianTotalVolume (𝓡 2) UnitSphereTwo)
      = (s⁻¹ * s) * (s⁻¹ * s) := by
        rw [hsq]
        ring
    _ = 1 := by rw [inv_mul_cancel₀ hs, mul_one]

/-- Mass bilinear form on `normSpherePoly` equals the `uniformSphereMeasure` inner product. -/
theorem closedMass_normSpherePoly (P Q : MvPolynomial (Fin 3) ℝ) :
    closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly P) (normSpherePoly Q) =
      ∫ u : UnitSphereTwo, sphereEval P u * sphereEval Q u
        ∂uniformSphereMeasure EllipsoidAmbient := by
  rw [normSpherePoly, normSpherePoly, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, closedMassBilinForm_apply,
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure (d := 2), smul_eq_mul]
  simp only [smoothSpherePoly_apply]
  calc (Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ *
        ((Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ *
          (riemannianTotalVolume (𝓡 2) UnitSphereTwo *
            ∫ u : UnitSphereTwo, sphereEval P u * sphereEval Q u
              ∂uniformSphereMeasure EllipsoidAmbient))
      = ((Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ *
          ((Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹ *
            riemannianTotalVolume (𝓡 2) UnitSphereTwo)) *
          ∫ u : UnitSphereTwo, sphereEval P u * sphereEval Q u
            ∂uniformSphereMeasure EllipsoidAmbient := by ring
    _ = ∫ u : UnitSphereTwo, sphereEval P u * sphereEval Q u
          ∂uniformSphereMeasure EllipsoidAmbient := by rw [inv_sqrt_sq_mul_totalVol, one_mul]

/-- First-order Rayleigh perturbation on `normSpherePoly` equals `harmPertEntry` identically. -/
theorem rayleighPert_normSpherePoly (α β γ : ℝ) {l : ℕ} {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) (hQ : Q ∈ harmonicSubmodule (Fin 3) ℝ l) :
    ellipsoidDirPert α β γ (normSpherePoly P) (normSpherePoly Q) -
        (l : ℝ) * ((l : ℝ) + 1) *
          ellipsoidMassPert α β γ (normSpherePoly P) (normSpherePoly Q) =
      harmPertEntry α β γ l P Q := by
  rw [normSpherePoly, normSpherePoly, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  set c : ℝ := (Real.sqrt (riemannianTotalVolume (𝓡 2) UnitSphereTwo))⁻¹
  calc c * (c * ellipsoidDirPert α β γ (smoothSpherePoly P) (smoothSpherePoly Q)) -
        (l : ℝ) * ((l : ℝ) + 1) *
          (c * (c * ellipsoidMassPert α β γ (smoothSpherePoly P) (smoothSpherePoly Q)))
      = c * (c * (ellipsoidDirPert α β γ (smoothSpherePoly P) (smoothSpherePoly Q) -
          (l : ℝ) * ((l : ℝ) + 1) *
            ellipsoidMassPert α β γ (smoothSpherePoly P) (smoothSpherePoly Q))) := by ring
    _ = (c * (c * riemannianTotalVolume (𝓡 2) UnitSphereTwo)) * harmPertEntry α β γ l P Q := by
        rw [ellipsoidRayleighPert_sphereEval α β γ hP hQ, ← harmPertEntry_def]
        ring
    _ = harmPertEntry α β γ l P Q := by rw [inv_sqrt_sq_mul_totalVol, one_mul]

/-- Weak spherical eigenvalue identity `D₀ (normSpherePoly P) v = l (l + 1) M₀ (normSpherePoly P) v`
for any `P ∈ harmonicSubmodule (Fin 3) ℝ l` and smooth test function `v`. -/
theorem closedDirichlet_normSpherePoly_right {l : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) (v : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    closedDirichletBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly P) v =
      (l : ℝ) * ((l : ℝ) + 1) *
        closedMassBilinForm (𝓡 2) UnitSphereTwo (normSpherePoly P) v := by
  have hraw : closedDirichletBilinForm (𝓡 2) UnitSphereTwo (smoothSpherePoly P) v =
      (l : ℝ) * ((l : ℝ) + 1) *
        closedMassBilinForm (𝓡 2) UnitSphereTwo (smoothSpherePoly P) v := by
    have hsm_eq : smoothSpherePoly P =
        PaperLib.Analysis.Sobolev.SharpSobolev.harmonicSmooth 2 P :=
      ContMDiffMap.ext fun x ↦ by
        rw [smoothSpherePoly_apply, PaperLib.Analysis.Sobolev.SharpSobolev.harmonicSmooth_apply]
    have hcomm : closedDirichletBilinForm (𝓡 2) UnitSphereTwo (smoothSpherePoly P) v =
        SobolevH1.dirichletForm (SobolevH1.ofSmooth v)
          (SobolevH1.ofSmooth (PaperLib.Analysis.Sobolev.SharpSobolev.harmonicSmooth 2 P)) := by
      rw [closedDirichletBilinForm_comm, closedDirichletBilinForm_apply, hsm_eq,
        ← SobolevH1.dirichletForm_ofSmooth]
    rw [hcomm, PaperLib.Analysis.Sobolev.SharpSobolev.dirichletForm_ofSmooth_harmonicSmooth
        (d := 2) hP (SobolevH1.ofSmooth v),
      closedMassBilinForm_apply]
    have hae : (fun x : UnitSphereTwo ↦
          SobolevH1.toLp (SobolevH1.ofSmooth v) x * sphereEval P x) =ᵐ[
        riemannianVolume (𝓡 2) UnitSphereTwo]
        fun x ↦ smoothSpherePoly P x * v x :=
      (SobolevH1.toLp_ofSmooth_ae_eq v).mono fun x hx ↦ by
        dsimp only
        rw [hx, smoothSpherePoly_apply, mul_comm]
    rw [integral_congr_ae hae]
    push_cast
    ring
  rw [normSpherePoly, map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hraw]
  ring

private theorem stdHarmBasis_dirichlet_right (l : ℕ) (j : Fin (2 * l + 1))
    (v : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    closedDirichletBilinForm (𝓡 2) UnitSphereTwo (stdHarmBasis l j) v =
      (l : ℝ) * ((l : ℝ) + 1) *
        closedMassBilinForm (𝓡 2) UnitSphereTwo (stdHarmBasis l j) v := by
  dsimp only [stdHarmBasis]
  split_ifs with hj
  · exact closedDirichlet_normSpherePoly_right (realHarm_mem_harmonicSubmodule l j.val).1 v
  · exact closedDirichlet_normSpherePoly_right (realHarm_mem_harmonicSubmodule l (j.val - l)).2 v

/-- Weak Laplace–Beltrami identity on the degree-`l` spherical harmonic span on `S²`. -/
theorem closedDirichlet_span_stdHarmBasis {l : ℕ} {w : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯}
    (hw : w ∈ Submodule.span ℝ (Set.range (stdHarmBasis l))) (v : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    closedDirichletBilinForm (𝓡 2) UnitSphereTwo w v =
      (l : ℝ) * ((l : ℝ) + 1) * closedMassBilinForm (𝓡 2) UnitSphereTwo w v := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by
      simp only [map_add, LinearMap.add_apply, hx, hy]
      ring)
    (fun c x _ hx ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx]
      ring) hw
  obtain ⟨j, rfl⟩ := hx
  exact stdHarmBasis_dirichlet_right l j v

/-- Strict monotonicity of the spherical degree eigenvalues `l (l + 1)`. -/
theorem sphere_eig_strictMono {l₁ l₂ : ℕ} (hlt : l₁ < l₂) :
    (l₁ : ℝ) * ((l₁ : ℝ) + 1) < (l₂ : ℝ) * ((l₂ : ℝ) + 1) := by
  have h1 : (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have h0 : (0 : ℝ) ≤ (l₁ : ℝ) := Nat.cast_nonneg l₁
  nlinarith

/-- `M₀`-orthogonality of distinct spherical harmonic degree spans on `S²`. -/
theorem closedMass_ortho_of_ne_deg {l₁ l₂ : ℕ} (hne : l₁ ≠ l₂)
    {w₁ w₂ : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯}
    (hw₁ : w₁ ∈ Submodule.span ℝ (Set.range (stdHarmBasis l₁)))
    (hw₂ : w₂ ∈ Submodule.span ℝ (Set.range (stdHarmBasis l₂))) :
    closedMassBilinForm (𝓡 2) UnitSphereTwo w₁ w₂ = 0 := by
  have hd1 := closedDirichlet_span_stdHarmBasis hw₁ w₂
  have hd2 := closedDirichlet_span_stdHarmBasis hw₂ w₁
  rw [closedDirichletBilinForm_comm w₂ w₁, closedMassBilinForm_comm w₂ w₁] at hd2
  have heq : ((l₁ : ℝ) * ((l₁ : ℝ) + 1) - (l₂ : ℝ) * ((l₂ : ℝ) + 1)) *
      closedMassBilinForm (𝓡 2) UnitSphereTwo w₁ w₂ = 0 := by linarith
  have hlam_ne : (l₁ : ℝ) * ((l₁ : ℝ) + 1) - (l₂ : ℝ) * ((l₂ : ℝ) + 1) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [sphere_eig_strictMono hlt]
    · linarith [sphere_eig_strictMono hgt]
  exact (mul_eq_zero.mp heq).resolve_left hlam_ne

private theorem closedMass_stdHarmBasis (l : ℕ) (i j : Fin (2 * l + 1)) :
    closedMassBilinForm (𝓡 2) UnitSphereTwo (stdHarmBasis l i) (stdHarmBasis l j) =
      if i = j then 1 else 0 := by
  have horth := integral_realHarm_orthonormal l
  dsimp only [stdHarmBasis]
  by_cases hi : i.val ≤ l
  · by_cases hj : j.val ≤ l
    · rw [ite_eq_left hi, ite_eq_left hj, closedMass_normSpherePoly, (horth i.val j.val).2.1 hi hj]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
    · rw [ite_eq_left hi, ite_eq_right hj, closedMass_normSpherePoly, (horth i.val (j.val - l)).1,
        ite_eq_right fun (h : i = j) ↦ hj (h ▸ hi)]
  · by_cases hj : j.val ≤ l
    · rw [ite_eq_right hi, ite_eq_left hj, closedMassBilinForm_comm, closedMass_normSpherePoly,
        (horth j.val (i.val - l)).1, ite_eq_right fun (h : i = j) ↦ hi (h ▸ hj)]
    · rw [ite_eq_right hi, ite_eq_right hj, closedMass_normSpherePoly,
        (horth (i.val - l) (j.val - l)).2.2 (by omega) (by omega) (by omega) (by omega)]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : i.val - l ≠ j.val - l := by omega
        simp [hij, hne]

/-- Spectral tail coercivity on `S²`: any smooth function `M₀`-orthogonal to `stdHarmBasis l j`
for all `l ≤ L` satisfies `(L + 1) (L + 2) M₀(z, z) ≤ D₀(z, z)`. -/
theorem sphere_tail_gap_of_ortho_stdHarmBasis (L : ℕ) (z : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯)
    (horth : ∀ l ≤ L, ∀ j : Fin (2 * l + 1),
      closedMassBilinForm (𝓡 2) UnitSphereTwo (stdHarmBasis l j) z = 0) :
    ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) *
        closedMassBilinForm (𝓡 2) UnitSphereTwo z z ≤
      closedDirichletBilinForm (𝓡 2) UnitSphereTwo z z := by
  let M₀ := closedMassBilinForm (𝓡 2) UnitSphereTwo
  let D₀ := closedDirichletBilinForm (𝓡 2) UnitSphereTwo
  by_cases hz0 : z = 0
  · subst hz0
    simp
  have hz_pos : 0 < M₀ z z := isPosDefOn_closedMassBilinForm z Submodule.mem_top hz0
  set s : ℝ := Real.sqrt (M₀ z z)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hz_pos
  have hs_sq : s⁻¹ * (s⁻¹ * M₀ z z) = 1 := by
    have hsq : M₀ z z = s * s := (Real.mul_self_sqrt hz_pos.le).symm
    calc s⁻¹ * (s⁻¹ * M₀ z z)
        = (s⁻¹ * s) * (s⁻¹ * s) := by
          rw [hsq]
          ring
      _ = 1 := by rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
  let ι := ((r : Fin (L + 1)) × Fin (2 * r.val + 1)) ⊕ Unit
  let g : ι → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯
    | Sum.inl ⟨r, j⟩ => stdHarmBasis r.val j
    | Sum.inr () => s⁻¹ • z
  have hg_M (a b : ι) : M₀ (g a) (g b) = if a = b then 1 else 0 := by
    rcases a with ⟨r₁, j₁⟩ | ⟨⟩
    · rcases b with ⟨r₂, j₂⟩ | ⟨⟩
      · by_cases hr : r₁ = r₂
        · subst hr
          dsimp only [g]
          rw [closedMass_stdHarmBasis]
          by_cases hj : j₁ = j₂
          · subst hj
            simp
          · have hne_s : (Sum.inl ⟨r₁, j₁⟩ : ι) ≠ Sum.inl ⟨r₁, j₂⟩ :=
              fun h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)
            rw [ite_eq_right hj, ite_eq_right hne_s]
        · have hne_val : r₁.val ≠ r₂.val := fun h ↦ hr (Fin.ext h)
          have h0 : M₀ (stdHarmBasis r₁.val j₁) (stdHarmBasis r₂.val j₂) = 0 :=
            closedMass_ortho_of_ne_deg hne_val (Submodule.subset_span ⟨j₁, rfl⟩)
              (Submodule.subset_span ⟨j₂, rfl⟩)
          have hne_ab : (Sum.inl ⟨r₁, j₁⟩ : ι) ≠ Sum.inl ⟨r₂, j₂⟩ := by simp [hr]
          dsimp only [g]
          rw [h0, ite_eq_right hne_ab]
      · simp only [g, map_smul, smul_eq_mul, reduceCtorEq, ↓reduceIte]
        rw [horth r₁.val (Nat.lt_succ_iff.mp r₁.isLt) j₁, mul_zero]
    · rcases b with ⟨r₂, j₂⟩ | ⟨⟩
      · simp only [g, map_smul, LinearMap.smul_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte]
        rw [closedMassBilinForm_comm, horth r₂.val (Nat.lt_succ_iff.mp r₂.isLt) j₂, mul_zero]
      · simp only [g, map_smul, LinearMap.smul_apply, smul_eq_mul, ↓reduceIte]
        exact hs_sq
  have hli : LinearIndependent ℝ g := Fintype.linearIndependent_iff.mpr fun a ha k ↦ by
    have hv := congrArg (fun w ↦ M₀ (g k) w) ha
    simp only [map_sum, map_smul, smul_eq_mul, hg_M, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_zero] at hv
    exact hv
  have hcard : Fintype.card ι = (L + 1) ^ 2 + 1 := by
    change Fintype.card (((r : Fin (L + 1)) × Fin (2 * r.val + 1)) ⊕ Unit) = _
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ 2 * r + 1) (L + 1),
      ← blockOffset_def, blockOffset_two_mul_add_one]
  let W := Submodule.span ℝ (Set.range g)
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range g)
  have hdim : Module.finrank ℝ W = (L + 1) ^ 2 + 1 :=
    (finrank_span_eq_card hli).trans hcard
  set c : ℝ := max ((L : ℝ) * ((L : ℝ) + 1)) (D₀ z z / M₀ z z)
  have hg_D_orth {a b : ι} (hab : a ≠ b) : D₀ (g a) (g b) = 0 := by
    rcases a with ⟨r₁, j₁⟩ | ⟨⟩
    · have hm : M₀ (g (Sum.inl ⟨r₁, j₁⟩)) (g b) = 0 :=
        (hg_M (Sum.inl ⟨r₁, j₁⟩) b).trans (ite_eq_right hab)
      dsimp only [g] at hm ⊢
      rw [stdHarmBasis_dirichlet_right r₁.val j₁ (g b), hm, mul_zero]
    · rcases b with ⟨r₂, j₂⟩ | ⟨⟩
      · rw [show D₀ (g (Sum.inr ())) (g (Sum.inl ⟨r₂, j₂⟩)) =
            D₀ (stdHarmBasis r₂.val j₂) (s⁻¹ • z) from closedDirichletBilinForm_comm _ _,
          stdHarmBasis_dirichlet_right, map_smul, smul_eq_mul,
          horth r₂.val (Nat.lt_succ_iff.mp r₂.isLt) j₂, mul_zero, mul_zero]
      · exact absurd rfl hab
  have hg_D_le (a : ι) : D₀ (g a) (g a) ≤ c := by
    rcases a with ⟨r, j⟩ | ⟨⟩
    · dsimp only [g]
      rw [stdHarmBasis_dirichlet_right, closedMass_stdHarmBasis, ite_eq_left rfl, mul_one]
      have hrL : r.val ≤ L := Nat.lt_succ_iff.mp r.isLt
      have hle_L : (r.val : ℝ) * ((r.val : ℝ) + 1) ≤ (L : ℝ) * ((L : ℝ) + 1) := by
        rcases eq_or_lt_of_le hrL with h | h
        · rw [h]
        · exact (sphere_eig_strictMono h).le
      exact hle_L.trans (le_max_left _ _)
    · dsimp only [g]
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      have hdiv : s⁻¹ * (s⁻¹ * D₀ z z) = D₀ z z / M₀ z z := by
        calc s⁻¹ * (s⁻¹ * D₀ z z)
            = D₀ z z * (s⁻¹ * (s⁻¹ * M₀ z z)) / M₀ z z := by
              field_simp [hz_pos.ne']
          _ = D₀ z z / M₀ z z := by rw [hs_sq, mul_one]
      rw [hdiv]
      exact le_max_right _ _
  have hmem_sum (w : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) (hw : w ∈ W) :
      ∃ a : ι → ℝ, ∑ i : ι, a i • g i = w := by
    refine Submodule.span_induction
      (fun x hx ↦ by
        obtain ⟨j, rfl⟩ := hx
        exact ⟨fun i ↦ if i = j then 1 else 0, by simp⟩)
      ⟨0, by simp⟩
      (fun x y _ _ hx hy ↦ by
        obtain ⟨ax, rfl⟩ := hx
        obtain ⟨ay, rfl⟩ := hy
        exact ⟨ax + ay, by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩)
      (fun r x _ hx ↦ by
        obtain ⟨ax, rfl⟩ := hx
        exact ⟨r • ax, by simp [Pi.smul_apply, mul_smul, ← Finset.smul_sum]⟩)
      hw
  have hub (w : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) (hw : w ∈ W) : D₀ w w ≤ c * M₀ w w := by
    obtain ⟨a, rfl⟩ := hmem_sum w hw
    have hm_exp : M₀ (∑ i, a i • g i) (∑ j, a j • g j) = ∑ i : ι, a i ^ 2 := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hg_M,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hd_exp : D₀ (∑ i, a i • g i) (∑ j, a j • g j) = ∑ i : ι, a i ^ 2 * D₀ (g i) (g i) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · ring
      · intro j _ hji
        rw [hg_D_orth hji, mul_zero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hd_exp, hm_exp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc a i ^ 2 * D₀ (g i) (g i) ≤ a i ^ 2 * c :=
          mul_le_mul_of_nonneg_left (hg_D_le i) (sq_nonneg (a i))
      _ = c * a i ^ 2 := mul_comm _ _
  have hne_cf : (D₀.courantFischerSet M₀ ⊤ ((L + 1) ^ 2)).Nonempty :=
    ⟨_, W, ⟨le_top, inferInstance, hdim⟩, rfl⟩
  have hlam : ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) =
      D₀.courantFischer M₀ ⊤ ((L + 1) ^ 2) := by
    have h1 := laplaceEigenvalue_sphere_two (L + 1) 0 (by omega)
    rw [add_zero, laplaceEigenvalue_eq_smooth hne_cf] at h1
    exact h1.symm
  have hle_c : ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) ≤ c :=
    hlam.trans_le (BilinForm.courantFischer_le_of_subspace le_top hdim
      isPosDefOn_closedMassBilinForm
      (BilinForm.bddBelow_courantFischerSet_of_nonneg
        closedDirichletBilinForm_isNonnegOn isPosDefOn_closedMassBilinForm _) hub)
  have hlt_L : (L : ℝ) * ((L : ℝ) + 1) < ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) :=
    sphere_eig_strictMono (Nat.lt_succ_self L)
  rcases le_max_iff.mp hle_c with hbad | hok
  · linarith
  · exact (le_div_iff₀ hz_pos).mp hok

/-- Pullback invariance of the variational Laplace–Beltrami eigenvalues of `Ellipsoid hA hB hC`. -/
theorem pulled_ellipsoid_eigenvalue_eq {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (k : ℕ) :
    laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) k =
      ((closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hB hC)).comp
        (smoothEllipsoidPull hA hB hC).toLinearMap
        (smoothEllipsoidPull hA hB hC).toLinearMap).courantFischer
      ((closedMassBilinForm (𝓡 2) (Ellipsoid hA hB hC)).comp
        (smoothEllipsoidPull hA hB hC).toLinearMap
        (smoothEllipsoidPull hA hB hC).toLinearMap) ⊤ k := by
  rw [laplaceEigenvalue_eq_smooth (nonempty_courantFischerSet_ellipsoid hA hB hC k)]
  have htop : (⊤ : Submodule ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯).map
      (smoothEllipsoidPull hA hB hC).toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact (smoothEllipsoidPull hA hB hC).surjective
  conv_lhs => rw [← htop]
  exact (BilinForm.courantFischer_comp_linearEquiv
    (closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hB hC))
    (closedMassBilinForm (𝓡 2) (Ellipsoid hA hB hC))
    (smoothEllipsoidPull hA hB hC) ⊤ k).symm

private theorem sphere_forms_common (α β γ : ℝ) :
    (closedDirichletBilinForm (𝓡 2) UnitSphereTwo).IsSymm ∧
      (closedMassBilinForm (𝓡 2) UnitSphereTwo).IsSymm ∧
      (ellipsoidDirPert α β γ).IsSymm ∧
      (ellipsoidMassPert α β γ).IsSymm :=
  ⟨⟨fun u v ↦ closedDirichletBilinForm_comm u v⟩,
   ⟨fun u v ↦ closedMassBilinForm_comm u v⟩,
   ⟨ellipsoidDirPert_comm α β γ⟩,
   ⟨ellipsoidMassPert_comm α β γ⟩⟩

/-! ### 2. Triaxial Four-Block Eigenbasis Assembly and Perturbation Bridge -/

/-- Even-block diagonal coefficient for triaxial perturbation matrices `M_{cos,e}`, `M_{sin,e}`. -/
def triCosEvenDiagFn (α β γ : ℝ) (l p : ℕ) : ℝ :=
  -(2 * γ * (l : ℝ) * ((l : ℝ) + 1) +
    (α + β - 2 * γ) *
      (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) *
      ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1))

/-- Even-block off-diagonal coefficient for triaxial perturbation matrices. -/
def triEvenOffFn (α β : ℝ) (l k : ℕ) : ℝ :=
  if k = 0 then
    -(Real.sqrt 2 * (β - α) *
      ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
      Real.sqrt (((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)))
  else
    -((β - α) *
      ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
      Real.sqrt (((l : ℝ) - 2 * (k : ℝ) - 1) * ((l : ℝ) - 2 * (k : ℝ)) *
        ((l : ℝ) + 2 * (k : ℝ) + 1) * ((l : ℝ) + 2 * (k : ℝ) + 2)))

/-- Odd-block cosine diagonal coefficient for triaxial perturbation matrices. -/
def triCosOddDiagFn (α β γ : ℝ) (l k : ℕ) : ℝ :=
  if k = 0 then
    -((3 * α / 2 + β / 2 - 2 * γ) *
        (2 * (l : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2 / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) +
      2 * (l : ℝ) * ((l : ℝ) + 1) * γ)
  else
    -((α + β) *
        (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
        ((l : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + (l : ℝ)) +
      2 * γ *
        ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) *
        (2 * (l : ℝ) ^ 2 - 8 * (k : ℝ) ^ 2 - 8 * (k : ℝ) + 2 * (l : ℝ) - 3))

/-- Odd-block sine diagonal coefficient for triaxial perturbation matrices. -/
def triSinOddDiagFn (α β γ : ℝ) (l k : ℕ) : ℝ :=
  if k = 0 then triCosOddDiagFn β α γ l 0 else triCosOddDiagFn α β γ l k

/-- Odd-block off-diagonal coefficient for triaxial perturbation matrices. -/
def triOddOffFn (α β : ℝ) (l k : ℕ) : ℝ :=
  -((β - α) *
    ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
    Real.sqrt (((l : ℝ) - 2 * (k : ℝ) - 2) * ((l : ℝ) - 2 * (k : ℝ) - 1) *
      ((l : ℝ) + 2 * (k : ℝ) + 2) * ((l : ℝ) + 2 * (k : ℝ) + 3)))

private theorem symTridiag_entry_of_symm {N : ℕ} {f : Fin N → Fin N → ℝ}
    (hsymm : ∀ i j, f i j = f j i) (d : Fin N → ℝ) (o : Fin (N - 1) → ℝ)
    (hdiag : ∀ i : Fin N, f i i = d i)
    (hsucc : ∀ k : Fin (N - 1), f ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ = o k)
    (hzero : ∀ i j : Fin N, i ≠ j → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → f i j = 0)
    (i j : Fin N) :
    f i j = Matrix.symTridiag N d o i j := by
  by_cases hij : i = j
  · subst hij
    rw [Matrix.symTridiag_apply_self, hdiag]
  · by_cases h1 : i.val + 1 = j.val
    · have hk : i.val < N - 1 := by omega
      have hi_eq : (⟨i.val, by omega⟩ : Fin N) = i := rfl
      have hj_eq : (⟨i.val + 1, by omega⟩ : Fin N) = j := Fin.ext h1
      have hm := Matrix.symTridiag_succ d o ⟨i.val, hk⟩
      have hf := hsucc ⟨i.val, hk⟩
      rw [hi_eq, hj_eq] at hm hf
      exact hf.trans hm.symm
    · by_cases h2 : j.val + 1 = i.val
      · have hk : j.val < N - 1 := by omega
        have hj_eq : (⟨j.val, by omega⟩ : Fin N) = j := rfl
        have hi_eq : (⟨j.val + 1, by omega⟩ : Fin N) = i := Fin.ext h2
        have hm := Matrix.symTridiag_pred d o ⟨j.val, hk⟩
        have hf := hsucc ⟨j.val, hk⟩
        rw [hj_eq, hi_eq] at hm hf
        rw [hsymm i j]
        exact hf.trans hm.symm
      · rw [hzero i j hij h1 h2, Matrix.symTridiag_eq_zero_of_dist_gt_one d o hij h1 h2]

private theorem exists_triaxial_degree_basis (α β γ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    let hN : (l / 2 + 1) + l / 2 + (l + 1) / 2 + (l + 1) / 2 = 2 * l + 1 := by omega
    let μ := fourBlockShifts hN
      (fun p ↦ triCosEvenDiagFn α β γ l p.val) (fun p ↦ triEvenOffFn α β l p.val)
      (fun p ↦ triCosEvenDiagFn α β γ l (p.val + 1))
      (fun p ↦ triEvenOffFn α β l (p.val + 1))
      (fun p ↦ triCosOddDiagFn α β γ l p.val) (fun p ↦ triOddOffFn α β l p.val)
      (fun p ↦ triSinOddDiagFn α β γ l p.val) (fun p ↦ triOddOffFn α β l p.val)
    ∃ b : Fin (2 * l + 1) → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯,
      Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range (stdHarmBasis l)) ∧
      (∀ i j : Fin (2 * l + 1),
        closedMassBilinForm (𝓡 2) UnitSphereTwo (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin (2 * l + 1),
        ellipsoidDirPert α β γ (b i) (b j) -
            (l : ℝ) * ((l : ℝ) + 1) * ellipsoidMassPert α β γ (b i) (b j) =
          if i = j then μ i else 0) := by
  intro hN μ
  let M₀ := closedMassBilinForm (𝓡 2) UnitSphereTwo
  let R₁ : BilinForm ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    ellipsoidDirPert α β γ - ((l : ℝ) * ((l : ℝ) + 1)) • ellipsoidMassPert α β γ
  have hM₀_symm : M₀.IsSymm := ⟨fun u v ↦ closedMassBilinForm_comm u v⟩
  have hR₁_symm : R₁.IsSymm := ⟨fun u v ↦ by
    simp only [R₁, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ellipsoidDirPert_comm α β γ u v, ellipsoidMassPert_comm α β γ u v]⟩
  have hR₁_poly {P Q : MvPolynomial (Fin 3) ℝ}
      (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) (hQ : Q ∈ harmonicSubmodule (Fin 3) ℝ l) :
      R₁ (normSpherePoly P) (normSpherePoly Q) = harmPertEntry α β γ l P Q :=
    rayleighPert_normSpherePoly α β γ hP hQ
  let e₁ : Fin (l / 2 + 1) → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    fun p ↦ normSpherePoly (realHarmCos l (2 * p.val))
  let e₂ : Fin (l / 2) → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    fun p ↦ normSpherePoly (realHarmSin l (2 * (p.val + 1)))
  let e₃ : Fin ((l + 1) / 2) → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    fun p ↦ normSpherePoly (realHarmCos l (2 * p.val + 1))
  let e₄ : Fin ((l + 1) / 2) → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    fun p ↦ normSpherePoly (realHarmSin l (2 * p.val + 1))
  have heM₁ (i j : Fin (l / 2 + 1)) : M₀ (e₁ i) (e₁ j) = if i = j then 1 else 0 := by
    rw [closedMass_normSpherePoly, (integral_realHarm_orthonormal l _ _).2.1 (by omega) (by omega)]
    exact if hij : i = j then by simp [hij]
      else by rw [ite_eq_right hij, ite_eq_right fun h ↦ hij (Fin.ext (by omega))]
  have heM₂ (i j : Fin (l / 2)) : M₀ (e₂ i) (e₂ j) = if i = j then 1 else 0 := by
    rw [closedMass_normSpherePoly,
      (integral_realHarm_orthonormal l _ _).2.2 (by omega) (by omega) (by omega) (by omega)]
    exact if hij : i = j then by simp [hij]
      else by rw [ite_eq_right hij, ite_eq_right fun h ↦ hij (Fin.ext (by omega))]
  have heM₃ (i j : Fin ((l + 1) / 2)) : M₀ (e₃ i) (e₃ j) = if i = j then 1 else 0 := by
    rw [closedMass_normSpherePoly, (integral_realHarm_orthonormal l _ _).2.1 (by omega) (by omega)]
    exact if hij : i = j then by simp [hij]
      else by rw [ite_eq_right hij, ite_eq_right fun h ↦ hij (Fin.ext (by omega))]
  have heM₄ (i j : Fin ((l + 1) / 2)) : M₀ (e₄ i) (e₄ j) = if i = j then 1 else 0 := by
    rw [closedMass_normSpherePoly,
      (integral_realHarm_orthonormal l _ _).2.2 (by omega) (by omega) (by omega) (by omega)]
    exact if hij : i = j then by simp [hij]
      else by rw [ite_eq_right hij, ite_eq_right fun h ↦ hij (Fin.ext (by omega))]
  have heR₁ (i j : Fin (l / 2 + 1)) : R₁ (e₁ i) (e₁ j) =
      Matrix.symTridiag (l / 2 + 1) (fun p ↦ triCosEvenDiagFn α β γ l p.val)
        (fun p ↦ triEvenOffFn α β l p.val) i j :=
    symTridiag_entry_of_symm (fun a b ↦ hR₁_symm.eq (e₁ a) (e₁ b)) _ _
      (fun p ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).1
        (realHarm_mem_harmonicSubmodule l _).1).trans
        ((harmPertEntry_triaxial_even_diag α β γ l p.val).1 hl (by omega)))
      (fun p ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).1
        (realHarm_mem_harmonicSubmodule l _).1).trans
        ((harmPertEntry_triaxial_even_offDiag α β γ (l := l) (p := p.val) (by omega)).1))
      (fun a b hab h1 h2 ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).1
        (realHarm_mem_harmonicSubmodule l _).1).trans
        ((harmPertEntry_eq_zero_of_nonadj α β γ l
          (fun h ↦ hab (Fin.ext (by omega))) (by omega) (by omega)).1)) i j
  have heR₂ (i j : Fin (l / 2)) : R₁ (e₂ i) (e₂ j) =
      Matrix.symTridiag (l / 2) (fun p ↦ triCosEvenDiagFn α β γ l (p.val + 1))
        (fun p ↦ triEvenOffFn α β l (p.val + 1)) i j :=
    symTridiag_entry_of_symm (fun a b ↦ hR₁_symm.eq (e₂ a) (e₂ b)) _ _
      (fun p ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).2
        (realHarm_mem_harmonicSubmodule l _).2).trans
        ((harmPertEntry_triaxial_even_diag α β γ l (p.val + 1)).2 (by omega) (by omega)))
      (fun p ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).2
        (realHarm_mem_harmonicSubmodule l _).2).trans (by
          have ho := (harmPertEntry_triaxial_even_offDiag α β γ (l := l) (p := p.val + 1)
            (by omega)).2 (by omega)
          rw [triEvenOffFn, ite_eq_right (by omega)]
          exact ho))
      (fun a b hab h1 h2 ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).2
        (realHarm_mem_harmonicSubmodule l _).2).trans
        ((harmPertEntry_eq_zero_of_nonadj α β γ l
          (fun h ↦ hab (Fin.ext (by omega))) (by omega) (by omega)).2)) i j
  have heR₃ (i j : Fin ((l + 1) / 2)) : R₁ (e₃ i) (e₃ j) =
      Matrix.symTridiag ((l + 1) / 2) (fun p ↦ triCosOddDiagFn α β γ l p.val)
        (fun p ↦ triOddOffFn α β l p.val) i j :=
    symTridiag_entry_of_symm (fun a b ↦ hR₁_symm.eq (e₃ a) (e₃ b)) _ _
      (fun p ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).1
        (realHarm_mem_harmonicSubmodule l _).1).trans
        ((harmPertEntry_triaxial_odd_diag α β γ (l := l) (p := p.val) (by omega)).1))
      (fun p ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).1
        (realHarm_mem_harmonicSubmodule l _).1).trans (by
          rw [show 2 * (p.val + 1) + 1 = 2 * p.val + 3 by omega]
          exact (harmPertEntry_triaxial_odd_offDiag α β γ (l := l) (p := p.val) (by omega)).1))
      (fun a b hab h1 h2 ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).1
        (realHarm_mem_harmonicSubmodule l _).1).trans
        ((harmPertEntry_eq_zero_of_nonadj α β γ l
          (fun h ↦ hab (Fin.ext (by omega))) (by omega) (by omega)).1)) i j
  have heR₄ (i j : Fin ((l + 1) / 2)) : R₁ (e₄ i) (e₄ j) =
      Matrix.symTridiag ((l + 1) / 2) (fun p ↦ triSinOddDiagFn α β γ l p.val)
        (fun p ↦ triOddOffFn α β l p.val) i j :=
    symTridiag_entry_of_symm (fun a b ↦ hR₁_symm.eq (e₄ a) (e₄ b)) _ _
      (fun p ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).2
        (realHarm_mem_harmonicSubmodule l _).2).trans (by
          rw [(harmPertEntry_triaxial_odd_diag α β γ (l := l) (p := p.val) (by omega)).2]
          dsimp only [triSinOddDiagFn, triCosOddDiagFn]
          rcases eq_or_ne p.val 0 with hp0 | hp0
          · simp [hp0]
          · simp [hp0]))
      (fun p ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).2
        (realHarm_mem_harmonicSubmodule l _).2).trans (by
          rw [show 2 * (p.val + 1) + 1 = 2 * p.val + 3 by omega]
          exact (harmPertEntry_triaxial_odd_offDiag α β γ (l := l) (p := p.val) (by omega)).2))
      (fun a b hab h1 h2 ↦ (hR₁_poly (realHarm_mem_harmonicSubmodule l _).2
        (realHarm_mem_harmonicSubmodule l _).2).trans
        ((harmPertEntry_eq_zero_of_nonadj α β γ l
          (fun h ↦ hab (Fin.ext (by omega))) (by omega) (by omega)).2)) i j
  have horth_cs (m₁ m₂ : ℕ) : M₀ (normSpherePoly (realHarmCos l m₁))
      (normSpherePoly (realHarmSin l m₂)) = 0 ∧
      R₁ (normSpherePoly (realHarmCos l m₁)) (normSpherePoly (realHarmSin l m₂)) = 0 :=
    ⟨(closedMass_normSpherePoly _ _).trans (integral_realHarm_orthonormal l m₁ m₂).1,
     (hR₁_poly (realHarm_mem_harmonicSubmodule l m₁).1
       (realHarm_mem_harmonicSubmodule l m₂).2).trans
       (harmPertEntry_realHarmCos_sin_eq_zero α β γ l m₁ m₂).1⟩
  have horth_sc (m₁ m₂ : ℕ) : M₀ (normSpherePoly (realHarmSin l m₁))
      (normSpherePoly (realHarmCos l m₂)) = 0 ∧
      R₁ (normSpherePoly (realHarmSin l m₁)) (normSpherePoly (realHarmCos l m₂)) = 0 :=
    ⟨(closedMassBilinForm_comm _ _).trans (horth_cs m₂ m₁).1,
     (hR₁_poly (realHarm_mem_harmonicSubmodule l m₁).2
       (realHarm_mem_harmonicSubmodule l m₂).1).trans
       (harmPertEntry_realHarmCos_sin_eq_zero α β γ l m₁ m₂).2⟩
  obtain ⟨b, hspan, hbM, hbR⟩ := exists_sorted_eigenbasis_four_symTridiag hM₀_symm hR₁_symm hN
    _ _ e₁ _ _ e₂ _ _ e₃ _ _ e₄ heM₁ heR₁ heM₂ heR₂ heM₃ heR₃ heM₄ heR₄
    (fun i j ↦ horth_cs _ _)
    (fun i j ↦ ⟨(closedMass_normSpherePoly _ _).trans
      ((integral_realHarm_orthonormal l _ _).2.1 (by omega) (by omega) |>.trans
        (ite_eq_right (by omega))),
      (hR₁_poly (realHarm_mem_harmonicSubmodule l _).1
        (realHarm_mem_harmonicSubmodule l _).1).trans
        ((harmPertEntry_eq_zero_of_nonadj α β γ l (by omega) (by omega) (by omega)).1)⟩)
    (fun i j ↦ horth_cs _ _)
    (fun i j ↦ horth_sc _ _)
    (fun i j ↦ ⟨(closedMass_normSpherePoly _ _).trans
      ((integral_realHarm_orthonormal l _ _).2.2 (by omega) (by omega) (by omega) (by omega)
        |>.trans (ite_eq_right (by omega))),
      (hR₁_poly (realHarm_mem_harmonicSubmodule l _).2
        (realHarm_mem_harmonicSubmodule l _).2).trans
        ((harmPertEntry_eq_zero_of_nonadj α β γ l (by omega) (by omega) (by omega)).2)⟩)
    (fun i j ↦ horth_cs _ _)
  have hrange_eq : Set.range e₁ ∪ Set.range e₂ ∪ Set.range e₃ ∪ Set.range e₄ =
      Set.range (stdHarmBasis l) := by
    ext w
    constructor
    · rintro (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
      · refine ⟨⟨2 * p.val, by omega⟩, ?_⟩
        simp [stdHarmBasis, e₁, show 2 * p.val ≤ l by omega]
      · refine ⟨⟨l + 2 * (p.val + 1), by omega⟩, ?_⟩
        have hgt : ¬(l + 2 * (p.val + 1) ≤ l) := by omega
        simp [stdHarmBasis, e₂, hgt]
      · refine ⟨⟨2 * p.val + 1, by omega⟩, ?_⟩
        simp [stdHarmBasis, e₃, show 2 * p.val + 1 ≤ l by omega]
      · refine ⟨⟨l + (2 * p.val + 1), by omega⟩, ?_⟩
        have hgt : ¬(l + (2 * p.val + 1) ≤ l) := by omega
        simp [stdHarmBasis, e₄, hgt]
    · rintro ⟨j, rfl⟩
      dsimp only [stdHarmBasis]
      split_ifs with hj
      · rcases Nat.even_or_odd' j.val with ⟨p, hp | hp⟩
        · left
          left
          left
          refine ⟨⟨p, by omega⟩, ?_⟩
          simp [e₁, hp]
        · left
          right
          refine ⟨⟨p, by omega⟩, ?_⟩
          simp [e₃, hp]
      · set m : ℕ := j.val - l
        have hm1 : 1 ≤ m := by omega
        have hml : m ≤ l := by omega
        rcases Nat.even_or_odd' m with ⟨p, hp | hp⟩
        · left
          left
          right
          refine ⟨⟨p - 1, by omega⟩, ?_⟩
          have hp1 : 1 ≤ p := by omega
          simp [e₂, show p - 1 + 1 = p by omega, ← hp]
        · right
          refine ⟨⟨p, by omega⟩, ?_⟩
          simp [e₄, ← hp]
  exact ⟨b, hspan.trans (by rw [hrange_eq]), hbM, hbR⟩

/-- Bridge proof for Eswarathasan–Kolokolnikov Theorem 4 (triaxial ellipsoid perturbation). -/
theorem ek_triaxial_ellipsoid_perturbation_bridge (L : ℕ) (α β γ : ℝ) :
    ∃ ε₀ > 0, ∃ K > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        ∀ l : ℕ, 1 ≤ l → l ≤ L →
          ∃ μ : Fin (2 * l + 1) → ℝ,
            Multiset.ofList (List.ofFn μ) =
              (Finset.univ : Finset (Fin (l / 2 + 1))).val.map
                  (Matrix.isHermitian_symTridiag (l / 2 +
                      1) (fun p ↦ triCosEvenDiagFn α β γ l p.val)
                    (fun p ↦ triEvenOffFn α β l p.val)).eigenvalues +
                (Finset.univ : Finset (Fin (l / 2))).val.map
                  (Matrix.isHermitian_symTridiag (l / 2)
                    (fun p ↦ triCosEvenDiagFn α β γ l (p.val + 1))
                    (fun p ↦ triEvenOffFn α β l (p.val + 1))).eigenvalues +
                (Finset.univ : Finset (Fin ((l + 1) / 2))).val.map
                  (Matrix.isHermitian_symTridiag ((l + 1) / 2)
                    (fun p ↦ triCosOddDiagFn α β γ l p.val)
                    (fun p ↦ triOddOffFn α β l p.val)).eigenvalues +
                (Finset.univ : Finset (Fin ((l + 1) / 2))).val.map
                  (Matrix.isHermitian_symTridiag ((l + 1) / 2)
                    (fun p ↦ triSinOddDiagFn α β γ l p.val)
                    (fun p ↦ triOddOffFn α β l p.val)).eigenvalues ∧
            ∀ j : Fin (2 * l + 1),
              |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) (l ^ 2 + j.val) -
                ((l : ℝ) * ((l : ℝ) + 1) + μ j * ε)| ≤ K * ε ^ 2 := by
  let M₀ := closedMassBilinForm (𝓡 2) UnitSphereTwo
  let D₀ := closedDirichletBilinForm (𝓡 2) UnitSphereTwo
  let M₁ := ellipsoidMassPert α β γ
  let D₁ := ellipsoidDirPert α β γ
  obtain ⟨ε₁, hε₁, C_rem, hC_rem, hrem⟩ := exists_ellipsoid_form_quad_bounds α β γ
  let C₀ : ℝ := max C_rem (3 * (|α| + |β| + |γ|) + 1)
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC_rem
  let D_fam (ε : ℝ) : BilinForm ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    if h : 0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε then
      (closedDirichletBilinForm (𝓡 2) (Ellipsoid h.1 h.2.1 h.2.2)).comp
        (smoothEllipsoidPull h.1 h.2.1 h.2.2).toLinearMap
        (smoothEllipsoidPull h.1 h.2.1 h.2.2).toLinearMap
    else D₀
  let M_fam (ε : ℝ) : BilinForm ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    if h : 0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε then
      (closedMassBilinForm (𝓡 2) (Ellipsoid h.1 h.2.1 h.2.2)).comp
        (smoothEllipsoidPull h.1 h.2.1 h.2.2).toLinearMap
        (smoothEllipsoidPull h.1 h.2.1 h.2.2).toLinearMap
    else M₀
  let hN_fn (l : ℕ) : (l / 2 + 1) + l / 2 + (l + 1) / 2 + (l + 1) / 2 = 2 * l + 1 := by omega
  let μ_fam (l : ℕ) : Fin (2 * l + 1) → ℝ :=
    if l = 0 then fun _ ↦ 0
    else fourBlockShifts (hN_fn l)
      (fun p ↦ triCosEvenDiagFn α β γ l p.val) (fun p ↦ triEvenOffFn α β l p.val)
      (fun p ↦ triCosEvenDiagFn α β γ l (p.val + 1))
      (fun p ↦ triEvenOffFn α β l (p.val + 1))
      (fun p ↦ triCosOddDiagFn α β γ l p.val) (fun p ↦ triOddOffFn α β l p.val)
      (fun p ↦ triSinOddDiagFn α β γ l p.val) (fun p ↦ triOddOffFn α β l p.val)
  let b_fam (l : ℕ) : Fin (2 * l + 1) → C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
    if hl : l = 0 then stdHarmBasis l
    else Classical.choose (exists_triaxial_degree_basis α β γ (Nat.pos_of_ne_zero hl))
  have hb_spec (l : ℕ) :
      Submodule.span ℝ (Set.range (b_fam l)) = Submodule.span ℝ (Set.range (stdHarmBasis l)) ∧
      (∀ i j, M₀ (b_fam l i) (b_fam l j) = if i = j then 1 else 0) ∧
      (∀ i j, D₁ (b_fam l i) (b_fam l j) -
          (l : ℝ) * ((l : ℝ) + 1) * M₁ (b_fam l i) (b_fam l j) =
        if i = j then μ_fam l i else 0) := by
    by_cases hl : l = 0
    · subst hl
      refine ⟨rfl, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi0
        subst hj0
        simp only [b_fam, ↓reduceDIte, stdHarmBasis, le_rfl, ↓reduceIte, M₀,
          closedMass_normSpherePoly]
        exact (integral_realHarm_orthonormal 0 0 0).2.1 le_rfl le_rfl
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi0
        subst hj0
        simp only [b_fam, μ_fam, ↓reduceDIte, ↓reduceIte, stdHarmBasis, le_rfl,
          Nat.cast_zero, zero_mul, sub_zero]
        have hr := rayleighPert_normSpherePoly α β γ
          (realHarm_mem_harmonicSubmodule 0 0).1 (realHarm_mem_harmonicSubmodule 0 0).1
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hr
        exact hr.trans (harmPertEntry_zero_realHarmCos α β γ)
    · have hspec := Classical.choose_spec
        (exists_triaxial_degree_basis α β γ (Nat.pos_of_ne_zero hl))
      simpa only [b_fam, μ_fam, hl, ↓reduceDIte, ↓reduceIte] using hspec
  obtain ⟨hD₀_symm, hM₀_symm, hD₁_symm, hM₁_symm⟩ := sphere_forms_common α β γ
  obtain ⟨ε₀, ⟨hε₀_pos, hε₀_le⟩, K, hK_pos, hall⟩ :=
    courantFischer_sphereBlock_firstOrder_approx ⊤ D₀ M₀ D₁ M₁ D_fam M_fam L
      (fun l ↦ (l : ℝ) * ((l : ℝ) + 1)) b_fam μ_fam hD₀_symm hM₀_symm hD₁_symm hM₁_symm
      isPosDefOn_closedMassBilinForm closedDirichletBilinForm_isNonnegOn
      (fun l _ ↦ ⟨by positivity, sphere_eig_strictMono (Nat.lt_succ_self l)⟩)
      (fun _ _ _ ↦ Submodule.mem_top)
      (fun l _ ↦ by
        dsimp only [μ_fam]
        split_ifs with hl
        · exact monotone_const
        · exact monotone_fourBlockShifts _ _ _ _ _ _ _ _ _)
      (fun l₁ _ l₂ _ j₁ j₂ ↦ by
        by_cases hll : l₁ = l₂
        · subst hll
          simpa [Fin.ext_iff] using (hb_spec l₁).2.1 j₁ j₂
        · rw [ite_eq_right fun h ↦ hll h.1]
          exact closedMass_ortho_of_ne_deg hll
            ((hb_spec l₁).1 ▸ Submodule.subset_span ⟨j₁, rfl⟩)
            ((hb_spec l₂).1 ▸ Submodule.subset_span ⟨j₂, rfl⟩))
      (fun l _ j v _ ↦ closedDirichlet_span_stdHarmBasis
        ((hb_spec l).1 ▸ Submodule.subset_span ⟨j, rfl⟩) v)
      (fun l _ i j ↦ (hb_spec l).2.2 i j)
      (fun z _ hz ↦ sphere_tail_gap_of_ortho_stdHarmBasis L z fun l hl j ↦ by
        have hmem : stdHarmBasis l j ∈ Submodule.span ℝ (Set.range (b_fam l)) := by
          rw [(hb_spec l).1]
          exact Submodule.subset_span ⟨j, rfl⟩
        refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero]) hmem
        obtain ⟨k, rfl⟩ := hw
        exact hz l hl k)
      hC₀ hε₁
      (fun ε hε_pos hε_lt u _ ↦ by
        obtain ⟨hpos, hquad⟩ := hrem ε hε_pos hε_lt
        have haxes : 0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε := ⟨hpos 0, hpos 1, hpos 2⟩
        dsimp only [M_fam]
        rw [dite_eq_left haxes]
        dsimp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]
        exact (hquad haxes.1 haxes.2.1 haxes.2.2 u).1.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε))
            (closedMassBilinForm_isNonnegOn u Submodule.mem_top)))
      (fun ε hε_pos hε_lt u _ ↦ by
        obtain ⟨hpos, hquad⟩ := hrem ε hε_pos hε_lt
        have haxes : 0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε := ⟨hpos 0, hpos 1, hpos 2⟩
        dsimp only [D_fam]
        rw [dite_eq_left haxes]
        dsimp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]
        exact (hquad haxes.1 haxes.2.1 haxes.2.2 u).2.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε))
            (closedDirichletBilinForm_isNonnegOn u Submodule.mem_top)))
      (fun u _ v _ ↦ (abs_ellipsoidMassPert_le α β γ u v).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (le_trans (by linarith [abs_nonneg α, abs_nonneg β, abs_nonneg γ])
              (le_max_right _ _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
      (fun u _ v _ ↦ (abs_ellipsoidDirPert_le α β γ u v).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (le_trans (by linarith) (le_max_right _ _)) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)))
  refine ⟨ε₀, hε₀_pos, K, hK_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_lt_ε₁ : ε < ε₁ := hε_lt.trans_le hε₀_le
  obtain ⟨hpos, _⟩ := hrem ε hε_pos hε_lt_ε₁
  have haxes : 0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε := ⟨hpos 0, hpos 1, hpos 2⟩
  obtain ⟨hblk, _⟩ := hall ε ⟨hε_pos, hε_lt⟩
  refine ⟨haxes, fun hA hB hC l hl1 hlL ↦ ?_⟩
  have hl_ne : l ≠ 0 := by omega
  refine ⟨μ_fam l, ?_, fun j ↦ ?_⟩
  · dsimp only [μ_fam]
    rw [ite_eq_right hl_ne]
    exact ofList_ofFn_fourBlockShifts _ _ _ _ _ _ _ _ _
  · have heig := pulled_ellipsoid_eigenvalue_eq hA hB hC (l ^ 2 + j.val)
    have hD_eq : D_fam ε = (closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hB hC)).comp
        (smoothEllipsoidPull hA hB hC).toLinearMap (smoothEllipsoidPull hA hB hC).toLinearMap := by
      dsimp only [D_fam]
      rw [dite_eq_left haxes]
    have hM_eq : M_fam ε = (closedMassBilinForm (𝓡 2) (Ellipsoid hA hB hC)).comp
        (smoothEllipsoidPull hA hB hC).toLinearMap (smoothEllipsoidPull hA hB hC).toLinearMap := by
      dsimp only [M_fam]
      rw [dite_eq_left haxes]
    rw [heig, ← hD_eq, ← hM_eq]
    exact hblk l hlL j

/-! ### 3. Closed Ground Producers for Spherical Harmonics -/

/-- Closed `0`-parameter ground producer for `normSpherePoly` on `1`. -/
def normSphereOne : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ := normSpherePoly 1

/-- Closed `0`-parameter ground producer for `stdHarmBasis` at `(0, 0)`. -/
def stdHarmZero : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ := stdHarmBasis 0 0

/-- Closed `0`-parameter ground producer for `triCosEvenDiagFn` at `(1, 0, 0, 1, 0)`. -/
def unitTriCosEvenDiag : ℝ := triCosEvenDiagFn 1 0 0 1 0

/-- Closed `0`-parameter ground producer for `triEvenOffFn` at `(0, 1, 2, 0)`. -/
def unitTriEvenOff : ℝ := triEvenOffFn 0 1 2 0

/-- Closed `0`-parameter ground producer for `triCosOddDiagFn` at `(1, 0, 0, 1, 0)`. -/
def unitTriCosOddDiag : ℝ := triCosOddDiagFn 1 0 0 1 0

/-- Closed `0`-parameter ground producer for `triSinOddDiagFn` at `(1, 0, 0, 1, 0)`. -/
def unitTriSinOddDiag : ℝ := triSinOddDiagFn 1 0 0 1 0

/-- Closed `0`-parameter ground producer for `triOddOffFn` at `(1, 1, 3, 0)`. -/
def unitTriOddOff : ℝ := triOddOffFn 1 1 3 0

/-- Concrete evaluations of the spherical and tridiagonal ground producers in `EllipsoidTriax`. -/
theorem triax_ground_producers_eq :
    closedMassBilinForm (𝓡 2) UnitSphereTwo normSphereOne normSphereOne = 1 ∧
      closedMassBilinForm (𝓡 2) UnitSphereTwo stdHarmZero stdHarmZero = 1 ∧
      unitTriCosEvenDiag + unitTriCosOddDiag + unitTriSinOddDiag + unitTriOddOff =
        -4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [normSphereOne, closedMass_normSpherePoly]
    simp
  · rw [stdHarmZero, stdHarmBasis_def, ite_eq_left (by simp : (0 : Fin 1).val ≤ 0),
      closedMass_normSpherePoly]
    exact (integral_realHarm_orthonormal 0 0 0).2.1 le_rfl le_rfl
  · simp only [unitTriCosEvenDiag, unitTriCosOddDiag, unitTriSinOddDiag, unitTriOddOff,
      triCosEvenDiagFn, triCosOddDiagFn, triSinOddDiagFn, triOddOffFn, sub_self, zero_mul, neg_zero]
    norm_num

end TauCeti.Manifold
