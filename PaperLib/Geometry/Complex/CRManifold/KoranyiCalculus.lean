module

public import PaperLib.Geometry.Complex.CRManifold.HeisenbergCommutators

/-!
# Analytic CR Maps, Coframe Chain Expansions, and Exact CR Jacobians on `CRHeisenberg 1`

This module develops analytic CR functions and CR maps on `CRHeisenberg 1`: explicit coframe
expansions of Euclidean Fréchet derivatives and directional operators in the contact coframe
$(dz, d\overline{z}, \omega_{\mathbb{H}})$ with $\omega_{\mathbb{H}} = dt - i\overline{z}\,dz +
i z\,d\overline{z}$, $(1, 0)$ and $(0, 1)$ CR chain rules, the Reeb (`vertTC`) chain rule on $C^2$
CR maps, and the exact $3 \times 3$ Euclidean Jacobian determinant formula
$\det D(\kappa_1 \circ g \circ \kappa_1^{-1})(\kappa_1(p)) = |(Z g_1)(p)|^4$.

## Main declarations

- `CRHeisenberg.IsAnalyticCRFunctionOn`, `CRHeisenberg.IsAnalyticCRMapOn`.
- `CRHeisenberg.fderiv_euclidCoords_coframe`, `CRHeisenberg.fderiv_coords_comp_euclid`,
  `CRHeisenberg.fderiv_comp_euclid_coframe`, `CRHeisenberg.leftXC_comp_eq_coframe`,
  `CRHeisenberg.leftYC_comp_eq_coframe`, `CRHeisenberg.vertTC_comp_eq_coframe`,
  `CRHeisenberg.crZ1_comp_eq_coframe`, `CRHeisenberg.crZBar1_comp_eq_coframe`,
  `CRHeisenberg.crZBar1_complexPotential_comp`.
- `CRHeisenberg.crZ1_comp_of_crMap`, `CRHeisenberg.crZBar1_comp_of_crMap`,
  `CRHeisenberg.IsAnalyticCRMapOn.crZ1_comp`, `CRHeisenberg.IsAnalyticCRMapOn.crZBar1_comp`,
  `CRHeisenberg.IsAnalyticCRFunctionOn.comp_crMap`, `CRHeisenberg.IsAnalyticCRMapOn.comp`.
- `CRHeisenberg.euclidJacobianDet`, `CRHeisenberg.IsAnalyticCRMapOn.vertTC_complexPotential_sub`,
  `CRHeisenberg.IsAnalyticCRMapOn.vertTC_comp`,
  `CRHeisenberg.IsAnalyticCRMapOn.euclidJacobianDet_eq`.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace CRHeisenberg

/-! ### Analytic CR Functions, CR Maps, and Coframe Chain Expansions on `CRHeisenberg 1` -/

section CRMapsAndChainRule

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation "MDiffC" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ)
local notation "MDiffH" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3)

/-- A function `f : CRHeisenberg 1 → ℂ` is an **analytic CR function** on `U` if `f` is $C^1$ on `U`
and $(\overline{Z} f)(p) = 0$ for every $p \in U$. -/
def IsAnalyticCRFunctionOn (U : Set (CRHeisenberg 1)) (f : CRHeisenberg 1 → ℂ) : Prop :=
  ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 1 f U ∧ ∀ p ∈ U, crZBar1 f p = 0

/-- Definitional unfolding of `CRHeisenberg.IsAnalyticCRFunctionOn`. -/
theorem isAnalyticCRFunctionOn_def (U : Set (CRHeisenberg 1)) (f : CRHeisenberg 1 → ℂ) :
    IsAnalyticCRFunctionOn U f =
      (ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 1 f U ∧ ∀ p ∈ U, crZBar1 f p = 0) := rfl

@[simp, grind =] theorem isAnalyticCRFunctionOn_iff {U : Set (CRHeisenberg 1)}
    {f : CRHeisenberg 1 → ℂ} : IsAnalyticCRFunctionOn U f ↔
      ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 1 f U ∧ ∀ p ∈ U, crZBar1 f p = 0 := Iff.rfl

/-- A map `g : CRHeisenberg 1 → CRHeisenberg 1` is an **analytic CR map** on `U` if `g` is $C^1$ on
`U` and both `zCoord ∘ g` and `complexPotential ∘ g` are annihilated by `crZBar1` on `U`. -/
def IsAnalyticCRMapOn (U : Set (CRHeisenberg 1)) (g : CRHeisenberg 1 → CRHeisenberg 1) : Prop :=
  ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 1 g U ∧
    (∀ p ∈ U, crZBar1 (zCoord ∘ g) p = 0) ∧ ∀ p ∈ U, crZBar1 (complexPotential ∘ g) p = 0

/-- Definitional unfolding of `CRHeisenberg.IsAnalyticCRMapOn`. -/
theorem isAnalyticCRMapOn_def (U : Set (CRHeisenberg 1)) (g : CRHeisenberg 1 → CRHeisenberg 1) :
    IsAnalyticCRMapOn U g = (ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 1 g U ∧
      (∀ p ∈ U, crZBar1 (zCoord ∘ g) p = 0) ∧ ∀ p ∈ U, crZBar1 (complexPotential ∘ g) p = 0) := rfl

@[simp, grind =] theorem isAnalyticCRMapOn_iff {U : Set (CRHeisenberg 1)}
    {g : CRHeisenberg 1 → CRHeisenberg 1} : IsAnalyticCRMapOn U g ↔
      ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 1 g U ∧
      (∀ p ∈ U, crZBar1 (zCoord ∘ g) p = 0) ∧ ∀ p ∈ U, crZBar1 (complexPotential ∘ g) p = 0 :=
  Iff.rfl

/-- `zCoord` is an analytic CR function on every subset `U` of `CRHeisenberg 1`. -/
theorem isAnalyticCRFunctionOn_zCoord (U : Set (CRHeisenberg 1)) :
    IsAnalyticCRFunctionOn U zCoord := ⟨contMDiff_zCoord.contMDiffOn, fun p _ ↦ crZBar1_zCoord p⟩

/-- `complexPotential` is an analytic CR function on every subset `U` of `CRHeisenberg 1`. -/
theorem isAnalyticCRFunctionOn_complexPotential (U : Set (CRHeisenberg 1)) :
    IsAnalyticCRFunctionOn U complexPotential :=
  ⟨contMDiff_complexPotential.contMDiffOn, fun p _ ↦ crZBar1_complexPotential p⟩

/-- The identity map is an analytic CR map on every subset `U` of `CRHeisenberg 1`. -/
theorem IsAnalyticCRMapOn.id (U : Set (CRHeisenberg 1)) : IsAnalyticCRMapOn U id :=
  ⟨contMDiffOn_id, fun p _ ↦ crZBar1_zCoord p, fun p _ ↦ crZBar1_complexPotential p⟩

private lemma euclid3_decomp (w : Euclid3) :
    w = w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      w 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by ext i; fin_cases i <;> simp

/-- Expansion of the Euclidean Fréchet derivative of `F : CRHeisenberg 1 → ℂ` at `q` in the
Heisenberg contact coframe $(dz, d\overline{z}, dt - i \overline{z}\,dz + i z\,d\overline{z})$. -/
theorem fderiv_euclidCoords_coframe {F : CRHeisenberg 1 → ℂ} {q : CRHeisenberg 1}
    (hF : MDiffC F q) (w : Euclid3) :
    fderiv ℝ (F ∘ (euclidCoords 1).symm) (euclidCoords 1 q) w =
      crZ1 F q * ((w 0 : ℂ) + Complex.I * (w 1 : ℂ)) +
        crZBar1 F q * ((w 0 : ℂ) - Complex.I * (w 1 : ℂ)) +
        vertTC F q * ((w 2 : ℂ) - Complex.I * star q.zCoord * ((w 0 : ℂ) + Complex.I * (w 1 : ℂ)) +
          Complex.I * q.zCoord * ((w 0 : ℂ) - Complex.I * (w 1 : ℂ))) := by
  let DF := fderiv ℝ (F ∘ (euclidCoords 1).symm) (euclidCoords 1 q)
  have hX := leftXC_zero_eq_fderiv_euclidCoords hF
  have hY := leftYC_zero_eq_fderiv_euclidCoords hF
  have hT := vertTC_eq_fderiv_euclidCoords hF
  have hZX := leftXC_eq_crZ_add_crZBar 0 F q
  have hZY := leftYC_eq_I_mul_crZ_sub_crZBar 0 F q
  rw [crZ_eq_crZ1, crZBar_eq_crZBar1] at hZX hZY
  have hw := congrArg DF (euclid3_decomp w)
  simp only [DF, map_add, map_smul, Complex.real_smul] at hw
  set x0 : ℝ := q.zCoord.re; set y0 : ℝ := q.zCoord.im
  have hz : q.zCoord = (x0 : ℂ) + Complex.I * (y0 : ℂ) := by apply Complex.ext <;> simp [x0, y0]
  have hconj : star q.zCoord = (x0 : ℂ) - Complex.I * (y0 : ℂ) := by
    apply Complex.ext <;> simp [x0, y0]
  have hd0 : DF (EuclideanSpace.single 0 1) = crZ1 F q + crZBar1 F q - 2 * (y0 : ℂ) * vertTC F q :=
    by linear_combination -hX + hZX + 2 * (y0 : ℂ) * hT
  have hd1 : DF (EuclideanSpace.single 1 1) =
      Complex.I * (crZ1 F q - crZBar1 F q) + 2 * (x0 : ℂ) * vertTC F q := by
    linear_combination -hY + hZY - 2 * (x0 : ℂ) * hT
  change DF w = _
  rw [hw, hd0, hd1, show fderiv ℝ (F ∘ (euclidCoords 1).symm) (euclidCoords 1 q)
    (EuclideanSpace.single 2 1) = vertTC F q from hT.symm, hconj, hz]
  linear_combination vertTC F q * (-2 * (y0 : ℂ) * (w 0 : ℂ) + 2 * (x0 : ℂ) * (w 1 : ℂ)) *
    Complex.I_sq

/-- Coordinate Fréchet derivatives of `zCoord ∘ g`, `conj ∘ zCoord ∘ g`, and `vert ∘ g` expressed
in terms of `fderiv ℝ (euclidCoords 1 ∘ g ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v`. -/
theorem fderiv_coords_comp_euclid {g : CRHeisenberg 1 → CRHeisenberg 1} {p : CRHeisenberg 1}
    (hg : MDiffH g p) (v : Euclid3) :
    let w := fderiv ℝ (euclidCoords 1 ∘ g ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v
    fderiv ℝ ((zCoord ∘ g) ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v =
        (w 0 : ℂ) + Complex.I * (w 1 : ℂ) ∧
      fderiv ℝ (((starRingEnd ℂ) ∘ zCoord ∘ g) ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v =
        (w 0 : ℂ) - Complex.I * (w 1 : ℂ) ∧
      fderiv ℝ ((Complex.ofReal ∘ CRHeisenberg.vert ∘ g) ∘ (euclidCoords 1).symm)
        (euclidCoords 1 p) v = (w 2 : ℂ) := by
  let gE : Euclid3 → Euclid3 := euclidCoords 1 ∘ g ∘ (euclidCoords 1).symm
  have hgE : DifferentiableAt ℝ gE (euclidCoords 1 p) :=
    (mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp
      (((contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero (g p)).comp p hg)
  have hd : ∀ i : Fin 3, HasFDerivAt (fun u : Euclid3 ↦ (gE u i : ℂ))
      (Complex.ofRealCLM.comp ((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).comp
        (fderiv ℝ gE (euclidCoords 1 p)))) (euclidCoords 1 p) := fun i ↦
    Complex.ofRealCLM.hasFDerivAt.comp (euclidCoords 1 p)
      ((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp _ hgE.hasFDerivAt)
  refine ⟨?_, ?_, ?_⟩
  · rw [show (zCoord ∘ g) ∘ (euclidCoords 1).symm = fun u ↦ (gE u 0 : ℂ) + Complex.I * (gE u 1 : ℂ)
      by funext u; apply Complex.ext <;> simp [gE],
      ((hd 0).fun_add ((hd 1).const_mul Complex.I)).fderiv]; rfl
  · rw [show ((starRingEnd ℂ) ∘ zCoord ∘ g) ∘ (euclidCoords 1).symm =
      fun u ↦ (gE u 0 : ℂ) - Complex.I * (gE u 1 : ℂ) by funext u; apply Complex.ext <;> simp [gE],
      ((hd 0).fun_sub ((hd 1).const_mul Complex.I)).fderiv]; rfl
  · rw [show (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) ∘ (euclidCoords 1).symm =
      fun u ↦ (gE u 2 : ℂ) by funext u; simp [gE], (hd 2).fderiv]; rfl

/-- Coframe chain expansion of the Euclidean Fréchet derivative of `F ∘ g` on `CRHeisenberg 1`. -/
theorem fderiv_comp_euclid_coframe {g : CRHeisenberg 1 → CRHeisenberg 1}
    {F : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hg : MDiffH g p) (hF : MDiffC F (g p))
    (v : Euclid3) :
    fderiv ℝ ((F ∘ g) ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v =
      let dz := fderiv ℝ ((zCoord ∘ g) ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v
      let dzb := fderiv ℝ (((starRingEnd ℂ) ∘ zCoord ∘ g) ∘ (euclidCoords 1).symm)
        (euclidCoords 1 p) v
      let dt := fderiv ℝ ((Complex.ofReal ∘ CRHeisenberg.vert ∘ g) ∘ (euclidCoords 1).symm)
        (euclidCoords 1 p) v
      crZ1 F (g p) * dz + crZBar1 F (g p) * dzb +
        vertTC F (g p) * (dt - Complex.I * star (g p).zCoord * dz +
          Complex.I * (g p).zCoord * dzb) := by
  let gE : Euclid3 → Euclid3 := euclidCoords 1 ∘ g ∘ (euclidCoords 1).symm
  have hgE : DifferentiableAt ℝ gE (euclidCoords 1 p) :=
    (mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp
      (((contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero (g p)).comp p hg)
  have hFE : DifferentiableAt ℝ (F ∘ (euclidCoords 1).symm) (gE (euclidCoords 1 p)) := by
    simpa [gE] using (mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hF
  rw [show (F ∘ g) ∘ (euclidCoords 1).symm = (F ∘ (euclidCoords 1).symm) ∘ gE from funext fun u ↦
      congrArg F ((euclidCoords 1).symm_apply_apply (g ((euclidCoords 1).symm u))).symm,
    fderiv_comp _ hFE hgE, ContinuousLinearMap.comp_apply,
    show gE (euclidCoords 1 p) = euclidCoords 1 (g p) by simp [gE],
    fderiv_euclidCoords_coframe hF (fderiv ℝ gE (euclidCoords 1 p) v)]
  obtain ⟨hdz, hdzb, hdt⟩ := fderiv_coords_comp_euclid hg v
  dsimp only; rw [hdz, hdzb, hdt]

private lemma mdiff_coords_of_mdiff {g : CRHeisenberg 1 → CRHeisenberg 1} {p : CRHeisenberg 1}
    (hg : MDiffH g p) :
    MDiffC (zCoord ∘ g) p ∧ MDiffC ((starRingEnd ℂ) ∘ zCoord ∘ g) p ∧
      MDiffC (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p := by
  have hz : MDiffC (zCoord ∘ g) p :=
    ((contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero (g p)).comp p hg
  exact ⟨hz, (Complex.conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hz,
    (Complex.ofRealCLM.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p
      (((contMDiff_vert_one (k := 1)).mdifferentiable one_ne_zero (g p)).comp p hg)⟩

/-- Coframe chain expansion of `leftXC 0 (F ∘ g) p` on `CRHeisenberg 1`. -/
theorem leftXC_comp_eq_coframe {g : CRHeisenberg 1 → CRHeisenberg 1}
    {F : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hg : MDiffH g p) (hF : MDiffC F (g p)) :
    leftXC 0 (F ∘ g) p = crZ1 F (g p) * leftXC 0 (zCoord ∘ g) p +
      crZBar1 F (g p) * leftXC 0 ((starRingEnd ℂ) ∘ zCoord ∘ g) p +
      vertTC F (g p) * (leftXC 0 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p -
        Complex.I * star (g p).zCoord * leftXC 0 (zCoord ∘ g) p +
        Complex.I * (g p).zCoord * leftXC 0 ((starRingEnd ℂ) ∘ zCoord ∘ g) p) := by
  obtain ⟨hz, hzb, ht⟩ := mdiff_coords_of_mdiff hg
  let v : Euclid3 := EuclideanSpace.single (0 : Fin 3) 1 +
    (2 * p.zCoord.im) • EuclideanSpace.single (2 : Fin 3) 1
  have hv : ∀ {h : CRHeisenberg 1 → ℂ}, MDiffC h p →
      leftXC 0 h p = fderiv ℝ (h ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v := fun hh ↦ by
    rw [leftXC_zero_eq_fderiv_euclidCoords hh]
    simp only [v, map_add, map_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hv (hF.comp p hg), hv hz, hv hzb, hv ht]; exact fderiv_comp_euclid_coframe hg hF v

/-- Coframe chain expansion of `leftYC 0 (F ∘ g) p` on `CRHeisenberg 1`. -/
theorem leftYC_comp_eq_coframe {g : CRHeisenberg 1 → CRHeisenberg 1}
    {F : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hg : MDiffH g p) (hF : MDiffC F (g p)) :
    leftYC 0 (F ∘ g) p = crZ1 F (g p) * leftYC 0 (zCoord ∘ g) p +
      crZBar1 F (g p) * leftYC 0 ((starRingEnd ℂ) ∘ zCoord ∘ g) p +
      vertTC F (g p) * (leftYC 0 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p -
        Complex.I * star (g p).zCoord * leftYC 0 (zCoord ∘ g) p +
        Complex.I * (g p).zCoord * leftYC 0 ((starRingEnd ℂ) ∘ zCoord ∘ g) p) := by
  obtain ⟨hz, hzb, ht⟩ := mdiff_coords_of_mdiff hg
  let v : Euclid3 := EuclideanSpace.single (1 : Fin 3) 1 -
    (2 * p.zCoord.re) • EuclideanSpace.single (2 : Fin 3) 1
  have hv : ∀ {h : CRHeisenberg 1 → ℂ}, MDiffC h p →
      leftYC 0 h p = fderiv ℝ (h ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v := fun hh ↦ by
    rw [leftYC_zero_eq_fderiv_euclidCoords hh]
    simp only [v, map_sub, map_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hv (hF.comp p hg), hv hz, hv hzb, hv ht]; exact fderiv_comp_euclid_coframe hg hF v

/-- Coframe chain expansion of `vertTC (F ∘ g) p` on `CRHeisenberg 1`. -/
theorem vertTC_comp_eq_coframe {g : CRHeisenberg 1 → CRHeisenberg 1} {F : CRHeisenberg 1 → ℂ}
    {p : CRHeisenberg 1} (hg : MDiffH g p) (hF : MDiffC F (g p)) :
    vertTC (F ∘ g) p = crZ1 F (g p) * vertTC (zCoord ∘ g) p +
      crZBar1 F (g p) * vertTC ((starRingEnd ℂ) ∘ zCoord ∘ g) p +
      vertTC F (g p) * (vertTC (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p -
        Complex.I * star (g p).zCoord * vertTC (zCoord ∘ g) p +
        Complex.I * (g p).zCoord * vertTC ((starRingEnd ℂ) ∘ zCoord ∘ g) p) := by
  obtain ⟨hz, hzb, ht⟩ := mdiff_coords_of_mdiff hg
  rw [vertTC_eq_fderiv_euclidCoords (hF.comp p hg), vertTC_eq_fderiv_euclidCoords hz,
    vertTC_eq_fderiv_euclidCoords hzb, vertTC_eq_fderiv_euclidCoords ht]
  exact fderiv_comp_euclid_coframe hg hF (EuclideanSpace.single 2 1)

/-- Coframe chain expansion of `crZ1 (F ∘ g) p` on `CRHeisenberg 1`. -/
theorem crZ1_comp_eq_coframe {g : CRHeisenberg 1 → CRHeisenberg 1} {F : CRHeisenberg 1 → ℂ}
    {p : CRHeisenberg 1} (hg : MDiffH g p) (hF : MDiffC F (g p)) :
    crZ1 (F ∘ g) p = crZ1 F (g p) * crZ1 (zCoord ∘ g) p +
      crZBar1 F (g p) * crZ1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p +
      vertTC F (g p) * (crZ1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p -
        Complex.I * star (g p).zCoord * crZ1 (zCoord ∘ g) p +
        Complex.I * (g p).zCoord * crZ1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p) := by
  simp only [crZ1_def, crZ_def, leftXC_comp_eq_coframe hg hF, leftYC_comp_eq_coframe hg hF]; ring

/-- Coframe chain expansion of `crZBar1 (F ∘ g) p` on `CRHeisenberg 1`. -/
theorem crZBar1_comp_eq_coframe {g : CRHeisenberg 1 → CRHeisenberg 1} {F : CRHeisenberg 1 → ℂ}
    {p : CRHeisenberg 1} (hg : MDiffH g p) (hF : MDiffC F (g p)) :
    crZBar1 (F ∘ g) p = crZ1 F (g p) * crZBar1 (zCoord ∘ g) p +
      crZBar1 F (g p) * crZBar1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p +
      vertTC F (g p) * (crZBar1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p -
        Complex.I * star (g p).zCoord * crZBar1 (zCoord ∘ g) p +
        Complex.I * (g p).zCoord * crZBar1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p) := by
  simp only [crZBar1_def, crZBar_def, leftXC_comp_eq_coframe hg hF, leftYC_comp_eq_coframe hg hF]
  ring

/-- Expansion of `crZBar1 (complexPotential ∘ g) p` into vertical and horizontal components. -/
theorem crZBar1_complexPotential_comp {g : CRHeisenberg 1 → CRHeisenberg 1}
    {p : CRHeisenberg 1} (hg : MDiffH g p) :
    crZBar1 (complexPotential ∘ g) p = crZBar1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p +
      Complex.I * ((g p).zCoord * crZBar1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p +
        star (g p).zCoord * crZBar1 (zCoord ∘ g) p) := by
  obtain ⟨hz, hzb, ht⟩ := mdiff_coords_of_mdiff hg
  have hImul : MDiffC (fun q ↦ Complex.I * ((zCoord ∘ g) q * ((starRingEnd ℂ) ∘ zCoord ∘ g) q))
      p := by
    rw [mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)]
    exact (differentiableAt_const _).mul
      (((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hz).mul
        ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hzb))
  have hEq : complexPotential ∘ g = fun q ↦ (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) q +
      Complex.I * ((zCoord ∘ g) q * ((starRingEnd ℂ) ∘ zCoord ∘ g) q) :=
    funext fun q ↦ complexPotential_eq_vert_add_mul_conj (g q)
  rw [hEq, crZBar1_add ht hImul, crZBar1_const_mul, crZBar1_mul hz hzb]; rfl

/-- Pointwise `(0, 1)` CR chain rule: if `g` satisfies the CR map equations at `p`, then
`crZBar1 (F ∘ g) p = star (crZ1 (zCoord ∘ g) p) * crZBar1 F (g p)`. -/
theorem crZBar1_comp_of_crMap {g : CRHeisenberg 1 → CRHeisenberg 1} {F : CRHeisenberg 1 → ℂ}
    {p : CRHeisenberg 1} (hg : MDiffH g p) (hz : crZBar1 (zCoord ∘ g) p = 0)
    (hu : crZBar1 (complexPotential ∘ g) p = 0) (hF : MDiffC F (g p)) :
    crZBar1 (F ∘ g) p = star (crZ1 (zCoord ∘ g) p) * crZBar1 F (g p) := by
  have hu' := (crZBar1_complexPotential_comp hg).symm.trans hu
  have hzb : crZBar1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p = star (crZ1 (zCoord ∘ g) p) :=
    (star_crZ1 (zCoord ∘ g) p).symm
  rw [hz, mul_zero, add_zero, hzb] at hu'
  rw [crZBar1_comp_eq_coframe hg hF, hz, hzb]; linear_combination vertTC F (g p) * hu'

/-- Pointwise `(1, 0)` CR chain rule: if `g` satisfies the CR map equations at `p`, then
`crZ1 (F ∘ g) p = crZ1 (zCoord ∘ g) p * crZ1 F (g p)`. -/
theorem crZ1_comp_of_crMap {g : CRHeisenberg 1 → CRHeisenberg 1} {F : CRHeisenberg 1 → ℂ}
    {p : CRHeisenberg 1} (hg : MDiffH g p) (hz : crZBar1 (zCoord ∘ g) p = 0)
    (hu : crZBar1 (complexPotential ∘ g) p = 0) (hF : MDiffC F (g p)) :
    crZ1 (F ∘ g) p = crZ1 (zCoord ∘ g) p * crZ1 F (g p) := by
  have hu' := (crZBar1_complexPotential_comp hg).symm.trans hu
  have hzb : crZBar1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p = star (crZ1 (zCoord ∘ g) p) :=
    (star_crZ1 (zCoord ∘ g) p).symm
  rw [hz, mul_zero, add_zero, hzb] at hu'
  have h_star_u := congrArg star hu'
  have ht_star : star (crZBar1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p) =
      crZ1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p := by
    rw [star_crZBar1]; congr 1; ext q; simp
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_conj,
    star_zero] at h_star_u
  change star (crZBar1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p) + _ = 0 at h_star_u
  rw [ht_star] at h_star_u
  have hzb_z : crZ1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p = 0 := by
    have hs := star_crZBar1 (zCoord ∘ g) p; rw [hz, star_zero] at hs; exact hs.symm
  rw [crZ1_comp_eq_coframe hg hF, hzb_z]; simp only [Complex.star_def]
  linear_combination vertTC F (g p) * h_star_u

/-- Open-set `(1, 0)` CR chain rule for an analytic CR map `g` on `U`. -/
theorem IsAnalyticCRMapOn.crZ1_comp {U : Set (CRHeisenberg 1)}
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg : IsAnalyticCRMapOn U g) (hU : IsOpen U)
    {p : CRHeisenberg 1} (hp : p ∈ U) {F : CRHeisenberg 1 → ℂ} (hF : MDiffC F (g p)) :
    crZ1 (F ∘ g) p = crZ1 (zCoord ∘ g) p * crZ1 F (g p) :=
  crZ1_comp_of_crMap ((hg.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero)
    (hg.2.1 p hp) (hg.2.2 p hp) hF

/-- Open-set `(0, 1)` CR chain rule for an analytic CR map `g` on `U`. -/
theorem IsAnalyticCRMapOn.crZBar1_comp {U : Set (CRHeisenberg 1)}
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg : IsAnalyticCRMapOn U g) (hU : IsOpen U)
    {p : CRHeisenberg 1} (hp : p ∈ U) {F : CRHeisenberg 1 → ℂ} (hF : MDiffC F (g p)) :
    crZBar1 (F ∘ g) p = star (crZ1 (zCoord ∘ g) p) * crZBar1 F (g p) :=
  crZBar1_comp_of_crMap ((hg.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero)
    (hg.2.1 p hp) (hg.2.2 p hp) hF

/-- Pullback of an analytic CR function along an analytic CR map between open sets. -/
theorem IsAnalyticCRFunctionOn.comp_crMap {U V : Set (CRHeisenberg 1)} {F : CRHeisenberg 1 → ℂ}
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hF : IsAnalyticCRFunctionOn V F)
    (hg : IsAnalyticCRMapOn U g) (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo g U V) :
    IsAnalyticCRFunctionOn U (F ∘ g) :=
  ⟨hF.1.comp hg.1 hmaps, fun p hp ↦ by
    rw [hg.crZBar1_comp hU hp ((hF.1.contMDiffAt (hV.mem_nhds (hmaps hp))).mdifferentiableAt
      one_ne_zero), hF.2 (g p) (hmaps hp), mul_zero]⟩

/-- Composition closure of analytic CR maps between open subsets of `CRHeisenberg 1`. -/
theorem IsAnalyticCRMapOn.comp {U V : Set (CRHeisenberg 1)}
    {g₂ g₁ : CRHeisenberg 1 → CRHeisenberg 1} (hg₂ : IsAnalyticCRMapOn V g₂)
    (hg₁ : IsAnalyticCRMapOn U g₁) (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo g₁ U V) :
    IsAnalyticCRMapOn U (g₂ ∘ g₁) :=
  ⟨hg₂.1.comp hg₁.1 hmaps,
    (IsAnalyticCRFunctionOn.comp_crMap ⟨contMDiff_zCoord.comp_contMDiffOn hg₂.1, hg₂.2.1⟩
      hg₁ hU hV hmaps).2,
    (IsAnalyticCRFunctionOn.comp_crMap ⟨contMDiff_complexPotential.comp_contMDiffOn hg₂.1, hg₂.2.2⟩
      hg₁ hU hV hmaps).2⟩

end CRMapsAndChainRule

/-! ### `C²` CR Maps, Reeb Chain Rule, and Exact `3 × 3` CR Jacobian Determinant -/

section CRJacobian

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation "MDiffC" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ)
local notation "MDiffH" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3)
local notation "CMDiff2C" => ContMDiffAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2
local notation "CMDiff2H" => ContMDiffAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 2

/-- Real $3 \times 3$ Euclidean Jacobian determinant
$\det D(\kappa_1 \circ g \circ \kappa_1^{-1})(\kappa_1(p))$ of `g : CRHeisenberg 1 → CRHeisenberg 1`
at `p`. -/
noncomputable def euclidJacobianDet (g : CRHeisenberg 1 → CRHeisenberg 1) (p : CRHeisenberg 1) :
    ℝ :=
  LinearMap.det
    (fderiv ℝ (euclidCoords 1 ∘ g ∘ (euclidCoords 1).symm) (euclidCoords 1 p)).toLinearMap

/-- Definitional unfolding of `CRHeisenberg.euclidJacobianDet`. -/
theorem euclidJacobianDet_def (g : CRHeisenberg 1 → CRHeisenberg 1) (p : CRHeisenberg 1) :
    euclidJacobianDet g p = LinearMap.det
      (fderiv ℝ (euclidCoords 1 ∘ g ∘ (euclidCoords 1).symm) (euclidCoords 1 p)).toLinearMap := rfl

private lemma mdiff_crZ1_of_contMDiffAt_two {h : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hh : CMDiff2C h p) : MDiffC (crZ1 h) p := by
  have hmd : ∀ᶠ q in 𝓝 p, MDiffC h q :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hh).mono fun _ hq ↦
      (hq.of_le one_le_two).mdifferentiableAt one_ne_zero
  have hDF := ((contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp hh).fderiv_right
    (m := 1) (by norm_num)
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ω (fun v : Euclid3 ↦ v i) := fun i ↦
    (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).contDiff
  let VX : Euclid3 → Euclid3 := fun v ↦
    EuclideanSpace.single (0 : Fin 3) 1 + (2 * v 1) • EuclideanSpace.single (2 : Fin 3) 1
  let VY : Euclid3 → Euclid3 := fun v ↦
    EuclideanSpace.single (1 : Fin 3) 1 - (2 * v 0) • EuclideanSpace.single (2 : Fin 3) 1
  have hmk : ∀ (V : Euclid3 → Euclid3), ContDiff ℝ ω V →
      MDiffC (fun q ↦ fderiv ℝ (h ∘ (euclidCoords 1).symm) (euclidCoords 1 q)
        (V (euclidCoords 1 q))) p := fun V hV ↦
    (mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr <|
      (((hDF.clm_apply (hV.contDiffAt.of_le le_top)).differentiableAt
        one_ne_zero).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          simp only [Function.comp_apply, Homeomorph.apply_symm_apply]))
  have hX : leftXC 0 h =ᶠ[𝓝 p] fun q ↦
      fderiv ℝ (h ∘ (euclidCoords 1).symm) (euclidCoords 1 q) (VX (euclidCoords 1 q)) :=
    hmd.mono fun q hq ↦ by
      rw [leftXC_zero_eq_fderiv_euclidCoords hq]
      simp only [VX, map_add, map_smul, euclidCoords_apply, coords_one_one, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hY : leftYC 0 h =ᶠ[𝓝 p] fun q ↦
      fderiv ℝ (h ∘ (euclidCoords 1).symm) (euclidCoords 1 q) (VY (euclidCoords 1 q)) :=
    hmd.mono fun q hq ↦ by
      rw [leftYC_zero_eq_fderiv_euclidCoords hq]
      simp only [VY, map_sub, map_smul, euclidCoords_apply, coords_one_zero, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hdX := hX.symm.mdifferentiableAt_iff.mp
    (hmk VX (contDiff_const.add ((contDiff_const.mul (hcoord 1)).smul contDiff_const)))
  have hdY := hY.symm.mdifferentiableAt_iff.mp
    (hmk VY (contDiff_const.sub ((contDiff_const.mul (hcoord 0)).smul contDiff_const)))
  rw [mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)]
  exact (differentiableAt_const _).mul
    (((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hdX).sub
      ((differentiableAt_const _).mul
        ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hdY)))

/-- For an analytic CR map `g` on an open set `U` that is $C^2$ at `p ∈ U`,
`vertTC (complexPotential ∘ g) p - 2 i z̄(g p) vertTC (zCoord ∘ g) p` equals
`‖crZ1 (zCoord ∘ g) p‖ ^ 2`. -/
theorem IsAnalyticCRMapOn.vertTC_complexPotential_sub {U : Set (CRHeisenberg 1)}
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg : IsAnalyticCRMapOn U g) (hU : IsOpen U)
    {p : CRHeisenberg 1} (hp : p ∈ U) (hg2 : CMDiff2H g p) :
    vertTC (complexPotential ∘ g) p -
        2 * Complex.I * star (g p).zCoord * vertTC (zCoord ∘ g) p =
      (‖crZ1 (zCoord ∘ g) p‖ ^ 2 : ℝ) := by
  have hU_nhds : U ∈ 𝓝 p := hU.mem_nhds hp
  have hz2 : CMDiff2C (zCoord ∘ g) p := contMDiff_zCoord.contMDiffAt.comp p hg2
  have hu2 : CMDiff2C (complexPotential ∘ g) p :=
    contMDiff_complexPotential.contMDiffAt.comp p hg2
  have hz_zb_ev : crZBar1 (zCoord ∘ g) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    eventually_of_mem hU_nhds fun q hq ↦ hg.2.1 q hq
  have hu_zb_ev : crZBar1 (complexPotential ∘ g) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    eventually_of_mem hU_nhds fun q hq ↦ hg.2.2 q hq
  have hz_comm := crZ1_crZBar1_sub_crZBar1_crZ1 hz2
  rw [crZ1_def, Filter.EventuallyEq.crZ_eq hz_zb_ev 0, crZ_const, zero_sub] at hz_comm
  have hu_comm := crZ1_crZBar1_sub_crZBar1_crZ1 hu2
  rw [crZ1_def, Filter.EventuallyEq.crZ_eq hu_zb_ev 0, crZ_const, zero_sub] at hu_comm
  have hu_z_ev : crZ1 (complexPotential ∘ g) =ᶠ[𝓝 p]
      fun q ↦ 2 * Complex.I * (crZ1 (zCoord ∘ g) q * ((starRingEnd ℂ) ∘ zCoord ∘ g) q) :=
    eventually_of_mem hU_nhds fun q hq ↦ by
      rw [hg.crZ1_comp hU hq ((contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero _),
        crZ1_complexPotential]; dsimp [Complex.star_def]; ring
  have hd_psi : MDiffC (crZ1 (zCoord ∘ g)) p := mdiff_crZ1_of_contMDiffAt_two hz2
  have hd_sz : MDiffC ((starRingEnd ℂ) ∘ zCoord ∘ g) p :=
    (mdiff_coords_of_mdiff ((hg2.of_le one_le_two).mdifferentiableAt one_ne_zero)).2.1
  rw [crZBar1_def, Filter.EventuallyEq.crZBar_eq hu_z_ev 0, crZBar_eq_crZBar1,
    crZBar1_const_mul, crZBar1_mul hd_psi hd_sz] at hu_comm
  have hsz_zb : crZBar1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p = star (crZ1 (zCoord ∘ g) p) :=
    (star_crZ1 (zCoord ∘ g) p).symm
  have hnorm : crZ1 (zCoord ∘ g) p * star (crZ1 (zCoord ∘ g) p) =
      ((‖crZ1 (zCoord ∘ g) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsz_zb] at hu_comm; dsimp only [Function.comp_apply] at hu_comm
  have h1 : -2 * Complex.I * (vertTC (complexPotential ∘ g) p -
        2 * Complex.I * star (g p).zCoord * vertTC (zCoord ∘ g) p -
        ((‖crZ1 (zCoord ∘ g) p‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    simp only [Complex.star_def] at *
    linear_combination -hu_comm + 2 * Complex.I * (starRingEnd ℂ) (g p).zCoord * hz_comm -
      2 * Complex.I * hnorm
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))

private lemma reeb_vertTC_eq_complexPotential_sub {g : CRHeisenberg 1 → CRHeisenberg 1}
    {p : CRHeisenberg 1} (hg : MDiffH g p) :
    vertTC (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p -
        Complex.I * star (g p).zCoord * vertTC (zCoord ∘ g) p +
        Complex.I * (g p).zCoord * vertTC ((starRingEnd ℂ) ∘ zCoord ∘ g) p =
      vertTC (complexPotential ∘ g) p -
        2 * Complex.I * star (g p).zCoord * vertTC (zCoord ∘ g) p := by
  obtain ⟨hz, hzb, ht⟩ := mdiff_coords_of_mdiff hg
  have hImul : MDiffC (fun q ↦ Complex.I * ((zCoord ∘ g) q * ((starRingEnd ℂ) ∘ zCoord ∘ g) q))
      p := by
    rw [mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)]
    exact (differentiableAt_const _).mul
      (((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hz).mul
        ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hzb))
  have hEq : complexPotential ∘ g = fun q ↦ (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) q +
      Complex.I * ((zCoord ∘ g) q * ((starRingEnd ℂ) ∘ zCoord ∘ g) q) :=
    funext fun q ↦ complexPotential_eq_vert_add_mul_conj (g q)
  rw [hEq, vertTC_add (n := 1) ht hImul, vertTC_const_mul, vertTC_mul (n := 1) hz hzb]
  simp only [Function.comp_apply, Complex.star_def]; ring

/-- Reeb (`vertTC`) chain rule along a $C^2$ analytic CR map `g` on an open set `U`. -/
theorem IsAnalyticCRMapOn.vertTC_comp {U : Set (CRHeisenberg 1)}
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg : IsAnalyticCRMapOn U g) (hU : IsOpen U)
    {p : CRHeisenberg 1} (hp : p ∈ U) (hg2 : CMDiff2H g p) {F : CRHeisenberg 1 → ℂ}
    (hF : MDiffC F (g p)) :
    -2 * Complex.I * vertTC (F ∘ g) p =
      (‖crZ1 (zCoord ∘ g) p‖ ^ 2 : ℝ) * (-2 * Complex.I * vertTC F (g p)) +
        crZ1 ((starRingEnd ℂ) ∘ crZ1 (zCoord ∘ g)) p * crZBar1 F (g p) -
        crZBar1 (crZ1 (zCoord ∘ g)) p * crZ1 F (g p) := by
  have hg1 : MDiffH g p := (hg2.of_le one_le_two).mdifferentiableAt one_ne_zero
  have hz2 : CMDiff2C (zCoord ∘ g) p := contMDiff_zCoord.contMDiffAt.comp p hg2
  have hz_zb_ev : crZBar1 (zCoord ∘ g) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ hg.2.1 q hq
  have hz_comm := crZ1_crZBar1_sub_crZBar1_crZ1 hz2
  rw [crZ1_def, Filter.EventuallyEq.crZ_eq hz_zb_ev 0, crZ_const, zero_sub] at hz_comm
  have hTzb : -2 * Complex.I * vertTC ((starRingEnd ℂ) ∘ zCoord ∘ g) p =
      crZ1 ((starRingEnd ℂ) ∘ crZ1 (zCoord ∘ g)) p := by
    have hs := congrArg star hz_comm
    simp only [star_neg, star_mul', star_ofNat, Complex.star_def, Complex.conj_I] at hs
    have hs1 : (starRingEnd ℂ) (crZBar1 (crZ1 (zCoord ∘ g)) p) =
        crZ1 ((starRingEnd ℂ) ∘ crZ1 (zCoord ∘ g)) p := star_crZBar1 (crZ1 (zCoord ∘ g)) p
    have hs2 : (starRingEnd ℂ) (vertTC (zCoord ∘ g) p) =
        vertTC ((starRingEnd ℂ) ∘ zCoord ∘ g) p := star_vertTC (zCoord ∘ g) p
    rw [hs1, hs2] at hs; linear_combination hs
  rw [vertTC_comp_eq_coframe hg1 hF, reeb_vertTC_eq_complexPotential_sub hg1,
    hg.vertTC_complexPotential_sub hU hp hg2]
  linear_combination crZ1 F (g p) * hz_comm.symm + crZBar1 F (g p) * hTzb

private noncomputable def heisFrameLinear (r : CRHeisenberg 1) : (Fin 3 → ℝ) →ₗ[ℝ] Euclid3 where
  toFun u := u 0 • (EuclideanSpace.single (0 : Fin 3) 1 +
      (2 * r.zCoord.im) • EuclideanSpace.single (2 : Fin 3) 1) +
    u 1 • (EuclideanSpace.single (1 : Fin 3) 1 -
      (2 * r.zCoord.re) • EuclideanSpace.single (2 : Fin 3) 1) +
    u 2 • EuclideanSpace.single (2 : Fin 3) 1
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp; ring

private noncomputable def heisCoframeLinear (r : CRHeisenberg 1) : Euclid3 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun w i := match i with
    | 0 => w 0 | 1 => w 1 | 2 => w 2 - 2 * r.zCoord.im * w 0 + 2 * r.zCoord.re * w 1
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp; ring

private noncomputable def heisFrameEquiv (r : CRHeisenberg 1) : (Fin 3 → ℝ) ≃ₗ[ℝ] Euclid3 :=
  LinearEquiv.ofLinearMap (heisFrameLinear r) (heisCoframeLinear r)
    (by ext w i; fin_cases i <;> simp [heisFrameLinear, heisCoframeLinear]; ring)
    (by apply LinearMap.ext; intro u; ext i
        fin_cases i <;> simp [heisFrameLinear, heisCoframeLinear]; ring)

private lemma det_euclid_to_heisCoframe (r : CRHeisenberg 1) :
    LinearMap.det ((heisCoframeLinear r).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toLinearEquiv.toLinearMap) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, heisCoframeLinear]

/-- **Exact CR Jacobian theorem**: for an analytic CR map `g` on an open set `U` that is $C^2$ at
`p ∈ U`, the real $3 \times 3$ Euclidean Jacobian determinant at `p` equals
`‖crZ1 (zCoord ∘ g) p‖ ^ 4`. -/
theorem IsAnalyticCRMapOn.euclidJacobianDet_eq {U : Set (CRHeisenberg 1)}
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg : IsAnalyticCRMapOn U g) (hU : IsOpen U)
    {p : CRHeisenberg 1} (hp : p ∈ U) (hg2 : CMDiff2H g p) :
    euclidJacobianDet g p = ‖crZ1 (zCoord ∘ g) p‖ ^ 4 := by
  let gE : Euclid3 → Euclid3 := euclidCoords 1 ∘ g ∘ (euclidCoords 1).symm
  let L : Euclid3 →ₗ[ℝ] Euclid3 := (fderiv ℝ gE (euclidCoords 1 p)).toLinearMap
  let e0 : (Fin 3 → ℝ) ≃ₗ[ℝ] Euclid3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toLinearEquiv
  let M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    (heisCoframeLinear (g p)).comp (L.comp (heisFrameLinear p))
  have hdet_eq : LinearMap.det L = LinearMap.det M := by
    have hL_conj : LinearMap.det L =
        LinearMap.det (e0.symm.toLinearMap.comp (L.comp e0.toLinearMap)) :=
      (LinearMap.det_conj L e0.symm).symm
    have h1 := det_euclid_to_heisCoframe p
    have h2 := det_euclid_to_heisCoframe (g p)
    have h1' : LinearMap.det (e0.symm.toLinearMap.comp (heisFrameLinear p)) = 1 := by
      have hm := LinearMap.det_comp ((heisCoframeLinear p).comp e0.toLinearMap)
        (e0.symm.toLinearMap.comp (heisFrameLinear p))
      have hid : ((heisCoframeLinear p).comp e0.toLinearMap).comp
          (e0.symm.toLinearMap.comp (heisFrameLinear p)) = LinearMap.id := by
        apply LinearMap.ext; intro u; ext i
        change (heisFrameEquiv p).symm ((heisFrameEquiv p) u) i = u i; simp
      rw [hid, LinearMap.det_id, h1, one_mul] at hm; exact hm.symm
    have hprod : M = ((heisCoframeLinear (g p)).comp e0.toLinearMap).comp
        ((e0.symm.toLinearMap.comp (L.comp e0.toLinearMap)).comp
          (e0.symm.toLinearMap.comp (heisFrameLinear p))) := by
      apply LinearMap.ext; intro u; ext i; simp [M, e0]
    rw [hprod, LinearMap.det_comp, LinearMap.det_comp, h2, h1', one_mul, mul_one, ← hL_conj]
  have hg1 : MDiffH g p := (hg2.of_le one_le_two).mdifferentiableAt one_ne_zero
  obtain ⟨hz, _, ht⟩ := mdiff_coords_of_mdiff hg1
  have hdz_eval : ∀ v : Euclid3,
      fderiv ℝ ((zCoord ∘ g) ∘ (euclidCoords 1).symm) (euclidCoords 1 p) v =
        (L v 0 : ℂ) + Complex.I * (L v 1 : ℂ) := fun v ↦ (fderiv_coords_comp_euclid hg1 v).1
  have hdt_eval : ∀ v : Euclid3,
      fderiv ℝ ((Complex.ofReal ∘ CRHeisenberg.vert ∘ g) ∘ (euclidCoords 1).symm)
        (euclidCoords 1 p) v = (L v 2 : ℂ) := fun v ↦ (fderiv_coords_comp_euclid hg1 v).2.2
  set ψ := crZ1 (zCoord ∘ g) p
  have hX_z : leftXC 0 (zCoord ∘ g) p = ψ := by
    rw [leftXC_eq_crZ_add_crZBar, crZ_eq_crZ1, crZBar_eq_crZBar1, hg.2.1 p hp, add_zero]
  have hY_z : leftYC 0 (zCoord ∘ g) p = Complex.I * ψ := by
    rw [leftYC_eq_I_mul_crZ_sub_crZBar, crZ_eq_crZ1, crZBar_eq_crZBar1, hg.2.1 p hp, sub_zero]
  have hu' := (crZBar1_complexPotential_comp hg1).symm.trans (hg.2.2 p hp)
  have hzb_psi : crZBar1 ((starRingEnd ℂ) ∘ zCoord ∘ g) p = star ψ :=
    (star_crZ1 (zCoord ∘ g) p).symm
  rw [hg.2.1 p hp, mul_zero, add_zero, hzb_psi] at hu'
  have hZB_t : crZBar1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p =
      -Complex.I * (g p).zCoord * star ψ := by linear_combination hu'
  have hZ_t : crZ1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p =
      Complex.I * star (g p).zCoord * ψ := by
    have hs := congrArg star hZB_t
    have hst : star (crZBar1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p) =
        crZ1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p := by
      rw [star_crZBar1]; congr 1; ext q; simp
    rw [hst] at hs
    simpa only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_conj,
      neg_neg, mul_comm, mul_left_comm, mul_assoc] using hs
  have hX_t : leftXC 0 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p =
      (2 * ((g p).zCoord.im * ψ.re - (g p).zCoord.re * ψ.im) : ℝ) := by
    rw [leftXC_eq_crZ_add_crZBar, crZ_eq_crZ1, crZBar_eq_crZBar1, hZ_t, hZB_t]
    apply Complex.ext <;> simp; ring
  have hY_t : leftYC 0 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p =
      (2 * (-(g p).zCoord.im * ψ.im - (g p).zCoord.re * ψ.re) : ℝ) := by
    rw [leftYC_eq_I_mul_crZ_sub_crZBar, crZ_eq_crZ1, crZBar_eq_crZBar1, hZ_t, hZB_t]
    apply Complex.ext <;> simp; ring
  have hvX : heisFrameLinear p (Pi.single 0 1) = EuclideanSpace.single (0 : Fin 3) 1 +
      (2 * p.zCoord.im) • EuclideanSpace.single (2 : Fin 3) 1 := by
    ext i; fin_cases i <;> simp [heisFrameLinear]
  have hvY : heisFrameLinear p (Pi.single 1 1) = EuclideanSpace.single (1 : Fin 3) 1 -
      (2 * p.zCoord.re) • EuclideanSpace.single (2 : Fin 3) 1 := by
    ext i; fin_cases i <;> simp [heisFrameLinear]
  have hvT : heisFrameLinear p (Pi.single 2 1) = EuclideanSpace.single (2 : Fin 3) 1 := by
    ext i; fin_cases i <;> simp [heisFrameLinear]
  have hLX_z : (L (heisFrameLinear p (Pi.single 0 1)) 0 : ℂ) +
      Complex.I * (L (heisFrameLinear p (Pi.single 0 1)) 1 : ℂ) = ψ := by
    rw [← hdz_eval, hvX, map_add, map_smul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ← leftXC_zero_eq_fderiv_euclidCoords hz, hX_z]
  have hLY_z : (L (heisFrameLinear p (Pi.single 1 1)) 0 : ℂ) +
      Complex.I * (L (heisFrameLinear p (Pi.single 1 1)) 1 : ℂ) = Complex.I * ψ := by
    rw [← hdz_eval, hvY, map_sub, map_smul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ← leftYC_zero_eq_fderiv_euclidCoords hz, hY_z]
  have hLX_t : L (heisFrameLinear p (Pi.single 0 1)) 2 =
      2 * ((g p).zCoord.im * ψ.re - (g p).zCoord.re * ψ.im) :=
    Complex.ofReal_injective <| by
      rw [← hdt_eval, hvX, map_add, map_smul, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_ofNat, ← leftXC_zero_eq_fderiv_euclidCoords ht, hX_t]
  have hLY_t : L (heisFrameLinear p (Pi.single 1 1)) 2 =
      2 * (-(g p).zCoord.im * ψ.im - (g p).zCoord.re * ψ.re) :=
    Complex.ofReal_injective <| by
      rw [← hdt_eval, hvY, map_sub, map_smul, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_ofNat, ← leftYC_zero_eq_fderiv_euclidCoords ht, hY_t]
  have hM00 : M (Pi.single 0 1) 0 = ψ.re := by
    simpa [M, heisCoframeLinear] using congrArg Complex.re hLX_z
  have hM10 : M (Pi.single 0 1) 1 = ψ.im := by
    simpa [M, heisCoframeLinear] using congrArg Complex.im hLX_z
  have hM20 : M (Pi.single 0 1) 2 = 0 := by
    change L (heisFrameLinear p (Pi.single 0 1)) 2 -
      2 * (g p).zCoord.im * M (Pi.single 0 1) 0 + 2 * (g p).zCoord.re * M (Pi.single 0 1) 1 = 0
    rw [hLX_t, hM00, hM10]; ring
  have hM01 : M (Pi.single 1 1) 0 = -ψ.im := by
    simpa [M, heisCoframeLinear] using congrArg Complex.re hLY_z
  have hM11 : M (Pi.single 1 1) 1 = ψ.re := by
    simpa [M, heisCoframeLinear] using congrArg Complex.im hLY_z
  have hM21 : M (Pi.single 1 1) 2 = 0 := by
    change L (heisFrameLinear p (Pi.single 1 1)) 2 -
      2 * (g p).zCoord.im * M (Pi.single 1 1) 0 + 2 * (g p).zCoord.re * M (Pi.single 1 1) 1 = 0
    rw [hLY_t, hM01, hM11]; ring
  have hM22 : M (Pi.single 2 1) 2 = ‖ψ‖ ^ 2 := by
    have hreeb := (reeb_vertTC_eq_complexPotential_sub hg1).trans
      (hg.vertTC_complexPotential_sub hU hp hg2)
    have hTz_eval : vertTC (zCoord ∘ g) p = (L (EuclideanSpace.single 2 1) 0 : ℂ) +
        Complex.I * (L (EuclideanSpace.single 2 1) 1 : ℂ) := by
      rw [vertTC_eq_fderiv_euclidCoords hz, hdz_eval]
    have hTzb_eval : vertTC ((starRingEnd ℂ) ∘ zCoord ∘ g) p =
        (L (EuclideanSpace.single 2 1) 0 : ℂ) -
          Complex.I * (L (EuclideanSpace.single 2 1) 1 : ℂ) := by
      change vertTC (fun q ↦ star ((zCoord ∘ g) q)) p = _
      rw [← star_vertTC (zCoord ∘ g) p, hTz_eval]; apply Complex.ext <;> simp
    have hTt_eval : vertTC (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p =
        (L (EuclideanSpace.single 2 1) 2 : ℂ) := by
      rw [vertTC_eq_fderiv_euclidCoords ht, hdt_eval]
    have hre := congrArg Complex.re hreeb
    rw [hTz_eval, hTzb_eval, hTt_eval] at hre
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.sub_im, sq] at hre
    change L (heisFrameLinear p (Pi.single 2 1)) 2 -
      2 * (g p).zCoord.im * L (heisFrameLinear p (Pi.single 2 1)) 0 +
      2 * (g p).zCoord.re * L (heisFrameLinear p (Pi.single 2 1)) 1 = ‖ψ‖ ^ 2
    rw [hvT, sq]; linarith
  have hsq : ψ.re ^ 2 + ψ.im ^ 2 = ‖ψ‖ ^ 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
  rw [euclidJacobianDet_def, show (fderiv ℝ (euclidCoords 1 ∘ g ∘ (euclidCoords 1).symm)
      (euclidCoords 1 p)).toLinearMap = L from rfl, hdet_eq, ← LinearMap.det_toMatrix',
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply, hM00, hM10, hM20, hM01, hM11, hM21, hM22]
  nlinarith [hsq]

end CRJacobian

end CRHeisenberg
