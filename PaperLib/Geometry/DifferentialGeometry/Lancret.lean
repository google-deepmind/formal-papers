module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Planarity of Space Curves, Generalized Helices, and Lancret's Theorem

Building on the Frenet–Serret moving frame in
`PaperLib.Geometry.DifferentialGeometry.FrenetSerret`, this module characterizes planar space
curves and generalized helices on open intervals in `EuclideanSpace ℝ (Fin 3)` and constructs
canonical space-curve witnesses:

1. Vanishing Frenet torsion $\tau_\gamma = 0$ on an open interval $(a, b)$ with $\kappa_\gamma > 0$
   characterizes curves lying in an affine plane (`frenetTorsion_eq_zero_on_Ioo_iff_planar`).
2. Generalized helices (`InnerProductGeometry.IsGeneralizedHelixOn`) are characterized by Lancret's
   theorem (`isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const`): $\gamma$ makes a constant
   angle with a fixed unit axis vector if and only if $\tau_\gamma / \kappa_\gamma$ is constant on
   $(a, b)$.
3. Circular helices (`InnerProductGeometry.circularHelix`) and the twisted cubic
   (`InnerProductGeometry.twistedCubicCurve`) exhibit domain-authentic planar, non-planar helical,
   and non-helical curves in $\mathbb{R}^3$.

## Main declarations

- `InnerProductGeometry.frenetTorsion_eq_zero_on_Ioo_iff_planar`: vanishing-torsion planarity
  characterization on open intervals.
- `InnerProductGeometry.IsGeneralizedHelixOn`,
  `InnerProductGeometry.isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const`: generalized
  helices and Lancret's theorem.
- `InnerProductGeometry.circularHelix`, `InnerProductGeometry.frenetCurvature_circularHelix`,
  `InnerProductGeometry.frenetTorsion_circularHelix`,
  `InnerProductGeometry.isGeneralizedHelixOn_circularHelix`,
  `InnerProductGeometry.not_planar_circularHelix_of_ne_zero`: circular helix invariants and
  non-planarity for $h \neq 0$.
- `InnerProductGeometry.twistedCubicCurve`,
  `InnerProductGeometry.not_isGeneralizedHelixOn_twistedCubicCurve`,
  `InnerProductGeometry.exists_isGeneralizedHelixOn_nonplanar`,
  `InnerProductGeometry.exists_not_isGeneralizedHelixOn`: non-helical twisted cubic and separating
  witnesses.

## Source correspondence

-
  `InnerProductGeometry.IsGeneralizedHelixOn`,
  `InnerProductGeometry.isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const`
-
  `InnerProductGeometry.frenetTorsion_eq_zero_on_Ioo_iff_planar`,
  `InnerProductGeometry.IsGeneralizedHelixOn`, `InnerProductGeometry.isGeneralizedHelixOn_def`,
  `InnerProductGeometry.isGeneralizedHelixOn_iff`, `InnerProductGeometry.IsGeneralizedHelixOn.mono`,
  `InnerProductGeometry.isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const`,
  `InnerProductGeometry.circularHelix`, `InnerProductGeometry.circularHelix_def`,
  `InnerProductGeometry.circularHelix_apply_zero`, `InnerProductGeometry.circularHelix_apply_one`,
  `InnerProductGeometry.circularHelix_apply_two`, `InnerProductGeometry.contDiff_circularHelix`,
  `InnerProductGeometry.deriv_circularHelix_ne_zero`,
  `InnerProductGeometry.frenetCurvature_circularHelix`,
  `InnerProductGeometry.frenetTorsion_circularHelix`,
  `InnerProductGeometry.isGeneralizedHelixOn_circularHelix`,
  `InnerProductGeometry.exists_planar_unit_vector_circularHelix_zero`,
  `InnerProductGeometry.not_planar_circularHelix_of_ne_zero`,
  `InnerProductGeometry.twistedCubicCurve`, `InnerProductGeometry.twistedCubicCurve_def`,
  `InnerProductGeometry.twistedCubicCurve_apply_zero`,
  `InnerProductGeometry.twistedCubicCurve_apply_one`,
  `InnerProductGeometry.twistedCubicCurve_apply_two`,
  `InnerProductGeometry.contDiff_twistedCubicCurve`,
  `InnerProductGeometry.frenetCurvature_twistedCubicCurve_pos`,
  `InnerProductGeometry.torsion_div_curvature_twistedCubicCurve_one_ne_two`,
  `InnerProductGeometry.not_isGeneralizedHelixOn_twistedCubicCurve`,
  `InnerProductGeometry.exists_isGeneralizedHelixOn_nonplanar`,
  `InnerProductGeometry.exists_not_isGeneralizedHelixOn`

## References

* Dmitry Fuchs, Ivan Izmestiev, Matteo Raffaelli, Gudrun Szewieczek, Serge Tabachnikov,
  *Differential geometry of space curves: Forgotten chapters*, arXiv:2212.09716 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace InnerProductGeometry

private lemma apply_eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

section SpaceCurves

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]
  ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³))
      (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂


/-- **Planarity characterization**: for a $C^3$ space curve $\gamma$ on an open interval $(a, b)$
containing $t_0$ with $\kappa_\gamma(t) > 0$ for all $t \in (a, b)$, the torsion vanishes
identically on $(a, b)$ if and only if $\gamma((a, b))$ lies in an affine plane through
$\gamma(t_0)$ orthogonal to some unit vector $u \in \mathbb{R}^3$. -/
theorem frenetTorsion_eq_zero_on_Ioo_iff_planar {γ : ℝ → ℝ³} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    (∀ t ∈ Ioo a b, frenetTorsion γ t = 0) ↔
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∀ t ∈ Ioo a b, ⟪γ t - γ t₀, u⟫ = 0 := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  refine ⟨fun hτ ↦ ?_, fun ⟨u, hu1, hplane⟩ t ht ↦ ?_⟩
  · have hB_has : ∀ s ∈ Ioo a b, HasDerivAt (curveBinormal γ) 0 s := fun s hs ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      simpa [hτ s hs] using hasDerivAt_curveBinormal (hγ.contDiffAt (hopen.mem_nhds hs)) hreg hacc
    have hB_const : ∀ s ∈ Ioo a b, curveBinormal γ s = curveBinormal γ t₀ := fun s hs ↦
      apply_eq_of_hasDerivAt_zero_Ioo hB_has hs ht₀
    obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
    refine ⟨curveBinormal γ t₀, norm_curveBinormal hreg₀ hacc₀, fun t ht ↦ ?_⟩
    let f : ℝ → ℝ := fun s ↦ ⟪γ s - γ t₀, curveBinormal γ t₀⟫
    have hf_has : ∀ s ∈ Ioo a b, HasDerivAt f 0 s := fun s hs ↦ by
      have hγs := ((hγ.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hds : deriv γ s = ‖deriv γ s‖ • curveTangent γ s := by
        rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hregs), one_smul]
      refine ((hγs.sub_const (γ t₀)).inner ℝ
        (hasDerivAt_const s (curveBinormal γ t₀))).congr_deriv ?_
      rw [inner_zero_right, zero_add, ← hB_const s hs, hds, real_inner_smul_left,
        inner_curveTangent_curveBinormal, mul_zero]
    exact (apply_eq_of_hasDerivAt_zero_Ioo hf_has ht ht₀).trans (by simp [f])
  · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (hopen.mem_nhds ht)
    have hd1_zero : ∀ s ∈ Ioo a b, ⟪deriv γ s, u⟫ = 0 := fun s hs ↦ by
      have hγs := ((hγ.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      have hin : HasDerivAt (fun r ↦ ⟪γ r - γ t₀, u⟫) ⟪deriv γ s, u⟫ s := by
        simpa using (hγs.sub_const (γ t₀)).inner ℝ (hasDerivAt_const s u)
      exact hin.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hplane))
    have hd2_zero : ∀ s ∈ Ioo a b, ⟪deriv (deriv γ) s, u⟫ = 0 := fun s hs ↦ by
      have hds := (((hγ.contDiffAt (hopen.mem_nhds hs)).derivWithin (m := 2)
        (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      have hin : HasDerivAt (fun r ↦ ⟪deriv γ r, u⟫) ⟪deriv (deriv γ) s, u⟫ s := by
        simpa using hds.inner ℝ (hasDerivAt_const s u)
      exact hin.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hd1_zero))
    have hd3_zero : ⟪deriv (deriv (deriv γ)) t, u⟫ = 0 := by
      have hddt := ((((hγt.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
        (by norm_num))).differentiableAt one_ne_zero).hasDerivAt
      have hin : HasDerivAt (fun r ↦ ⟪deriv (deriv γ) r, u⟫)
          ⟪deriv (deriv (deriv γ)) t, u⟫ t := by
        simpa using hddt.inner ℝ (hasDerivAt_const t u)
      exact hin.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds ht) hd2_zero))
    have hTu : ⟪curveTangent γ t, u⟫ = 0 := by
      rw [curveTangent_def, real_inner_smul_left, hd1_zero t ht, mul_zero]
    have hNu : ⟪principalNormal γ t, u⟫ = 0 := by
      rw [principalNormal_def, curveNormalAccel_def, real_inner_smul_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, hd2_zero t ht, hd1_zero t ht]; ring
    have hu_eq : u = ⟪curveBinormal γ t, u⟫ • curveBinormal γ t := by
      simpa [← curveBinormal_def, hNu] using ((TauCeti.cross_orthonormal (norm_curveTangent hreg)
        (norm_principalNormal hacc) (inner_curveTangent_principalNormal γ t)).2.2.2 u).mp hTu
    have hBu_ne : ⟪curveBinormal γ t, u⟫ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hu_eq; rw [hu_eq, norm_zero] at hu1; norm_num at hu1
    let W : ℝ³ := toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))
    have hW0 : W ≠ 0 := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
    have hW_inner : ⟪W, deriv (deriv (deriv γ)) t⟫ = 0 := by
      have h1 : ⟪deriv (deriv (deriv γ)) t, u⟫ =
          ⟪curveBinormal γ t, u⟫ * ‖W‖⁻¹ * ⟪W, deriv (deriv (deriv γ)) t⟫ := by
        nth_rw 1 [hu_eq]
        rw [curveBinormal_eq_crossProduct_deriv γ t, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm _ W]; ring
      rw [hd3_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left
        (mul_ne_zero hBu_ne (inv_ne_zero (norm_ne_zero_iff.mpr hW0)))
    rw [frenetTorsion_eq_inner_crossProduct_div hγt hreg hacc]
    change ⟪W, deriv (deriv (deriv γ)) t⟫ / ‖W‖ ^ 2 = 0
    rw [hW_inner, zero_div]

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a *generalized helix* on a parameter set
$s \subseteq \mathbb{R}$ if there exist a unit axis vector $u \in \mathbb{R}^3$ ($\|u\| = 1$) and a
constant $c \in \mathbb{R}$ such that $\langle T_\gamma(t), u \rangle = c$ for all $t \in s$. -/
def IsGeneralizedHelixOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ t ∈ s, ⟪curveTangent γ t, u⟫ = c

/-- Definitional unfolding of `InnerProductGeometry.IsGeneralizedHelixOn`. -/
lemma isGeneralizedHelixOn_def (γ : ℝ → ℝ³) (s : Set ℝ) :
    IsGeneralizedHelixOn γ s =
      (∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ t ∈ s, ⟪curveTangent γ t, u⟫ = c) := by
  rfl

/-- Logical characterization of `InnerProductGeometry.IsGeneralizedHelixOn`. -/
@[simp, grind =]
lemma isGeneralizedHelixOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} :
    IsGeneralizedHelixOn γ s ↔
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ t ∈ s, ⟪curveTangent γ t, u⟫ = c := by
  rfl

/-- Restriction of a generalized helix to a subset of parameters remains a generalized helix. -/
theorem IsGeneralizedHelixOn.mono {γ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : IsGeneralizedHelixOn γ s₂) (hsub : s₁ ⊆ s₂) :
    IsGeneralizedHelixOn γ s₁ := by
  rcases h with ⟨u, hu, c, hc⟩
  exact ⟨u, hu, c, fun t ht ↦ hc t (hsub ht)⟩

/-- **Lancret's theorem**: for a $C^3$ space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ on a
nonempty open interval $(a, b)$ ($a < b$) with $\kappa_\gamma(t) > 0$ for all $t \in (a, b)$,
$\gamma$ is a generalized helix on $(a, b)$ if and only if the ratio
$\tau_\gamma(t) / \kappa_\gamma(t)$ is constant on $(a, b)$. -/
theorem isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    IsGeneralizedHelixOn γ (Ioo a b) ↔
      ∃ r : ℝ, ∀ t ∈ Ioo a b, frenetTorsion γ t / frenetCurvature γ t = r := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨fun ⟨u, hu1, c, hc⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hNu : ∀ s ∈ Ioo a b, ⟪principalNormal γ s, u⟫ = 0 := fun s hs ↦ by
      obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hTs := hasDerivAt_curveTangent
        ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) hregs
      have hin : HasDerivAt (fun q ↦ ⟪curveTangent γ q, u⟫)
          ((‖deriv γ s‖ * frenetCurvature γ s) * ⟪principalNormal γ s, u⟫) s := by
        simpa [real_inner_smul_left] using hTs.inner ℝ (hasDerivAt_const s u)
      have h0 := hin.unique ((hasDerivAt_const s c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hc))
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_pos (norm_pos_iff.mpr hregs) (hκ s hs)).ne'
    have hBu_has : ∀ s ∈ Ioo a b, HasDerivAt (fun q ↦ ⟪curveBinormal γ q, u⟫) 0 s := fun s hs ↦ by
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hBs := hasDerivAt_curveBinormal (hγ.contDiffAt (hopen.mem_nhds hs)) hregs haccs
      simpa [real_inner_smul_left, hNu s hs] using hBs.inner ℝ (hasDerivAt_const s u)
    let d : ℝ := ⟪curveBinormal γ t₀, u⟫
    have hBu_const : ∀ s ∈ Ioo a b, ⟪curveBinormal γ s, u⟫ = d := fun s hs ↦
      apply_eq_of_hasDerivAt_zero_Ioo hBu_has hs ht₀
    have hrel : ∀ s ∈ Ioo a b, frenetTorsion γ s * d = c * frenetCurvature γ s := fun s hs ↦ by
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hNs := hasDerivAt_principalNormal (hγ.contDiffAt (hopen.mem_nhds hs)) hregs haccs
      have hin : HasDerivAt (fun q ↦ ⟪principalNormal γ q, u⟫)
          (-(‖deriv γ s‖ * frenetCurvature γ s) * ⟪curveTangent γ s, u⟫ +
            (‖deriv γ s‖ * frenetTorsion γ s) * ⟪curveBinormal γ s, u⟫) s := by
        simpa [inner_add_left, real_inner_smul_left] using hNs.inner ℝ (hasDerivAt_const s u)
      have h0 := hin.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hNu))
      rw [hc s hs, hBu_const s hs] at h0
      have hfactor : ‖deriv γ s‖ * (frenetTorsion γ s * d - c * frenetCurvature γ s) = 0 := by
        linarith
      linarith [(mul_eq_zero.mp hfactor).resolve_left (norm_ne_zero_iff.mpr hregs)]
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      have hc0 : c = 0 := by
        have h0 := hrel t₀ ht₀; rw [hd0, mul_zero] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_right (hκ t₀ ht₀).ne'
      obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
      have hb := ((TauCeti.cross_orthonormal (norm_curveTangent hreg₀)
        (norm_principalNormal hacc₀) (inner_curveTangent_principalNormal γ t₀)).2.2.2 u).mp
        ((hc t₀ ht₀).trans hc0)
      have hu0 : u = 0 := by
        simpa [← curveBinormal_def, hNu t₀ ht₀, show ⟪curveBinormal γ t₀, u⟫ = 0 from hd0] using hb
      rw [hu0, norm_zero] at hu1; norm_num at hu1
    refine ⟨c / d, fun t ht ↦ ?_⟩
    have hκt : frenetCurvature γ t ≠ 0 := (hκ t ht).ne'
    have ht_rel := hrel t ht
    field_simp [hκt, hd_ne]; linarith
  · let α : ℝ := (√(1 + r ^ 2))⁻¹
    have h1r : 0 < 1 + r ^ 2 := by positivity
    let U : ℝ → ℝ³ := fun s ↦ (α * r) • curveTangent γ s + α • curveBinormal γ s
    have hU_has : ∀ s ∈ Ioo a b, HasDerivAt U 0 s := fun s hs ↦ by
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
      have hTs := (hasDerivAt_curveTangent (hγs.of_le (by norm_num)) hregs).const_smul (α * r)
      have hBs := (hasDerivAt_curveBinormal hγs hregs haccs).const_smul α
      refine (hTs.add hBs).congr_deriv ?_
      rw [smul_smul, smul_smul, ← add_smul, (div_eq_iff (hκ s hs).ne').mp (hr s hs)]
      have hcoeff : α * r * (‖deriv γ s‖ * frenetCurvature γ s) +
          α * -(‖deriv γ s‖ * (r * frenetCurvature γ s)) = 0 := by ring
      rw [hcoeff, zero_smul]
    have hU_const : ∀ s ∈ Ioo a b, U s = U t₀ := fun s hs ↦
      apply_eq_of_hasDerivAt_zero_Ioo hU_has hs ht₀
    obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
    have hU_norm : ‖U t₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq]
      simp only [U, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_curveTangent_curveBinormal, inner_curveBinormal_curveTangent]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_curveTangent hreg₀,
        norm_curveBinormal hreg₀ hacc₀]
      have hα2 : α ^ 2 * (1 + r ^ 2) = 1 := by
        dsimp [α]; rw [inv_pow, Real.sq_sqrt h1r.le, inv_mul_cancel₀ h1r.ne']
      linarith
    refine ⟨U t₀, hU_norm, α * r, fun t ht ↦ ?_⟩
    obtain ⟨hregt, _⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    rw [← hU_const t ht]
    simp only [U, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_curveTangent hregt, inner_curveTangent_curveBinormal]
    ring

/-! ### Explicit Space Curve Witnesses: Circular Helix and Non-Helical Twisted Cubic -/

/-- The circular helix $\gamma_{r, h}(t) = (r \cos t, r \sin t, h t) \in \mathbb{R}^3$ with radius
$r \in \mathbb{R}$ and pitch parameter $h \in \mathbb{R}$. -/
noncomputable def circularHelix (r h t : ℝ) : ℝ³ :=
  toLp 2 ![r * Real.cos t, r * Real.sin t, h * t]

/-- Definitional unfolding of `InnerProductGeometry.circularHelix`. -/
lemma circularHelix_def (r h t : ℝ) :
    circularHelix r h t = toLp 2 ![r * Real.cos t, r * Real.sin t, h * t] := by
  rfl

/-- First coordinate of `InnerProductGeometry.circularHelix`. -/
@[simp, grind =]
lemma circularHelix_apply_zero (r h t : ℝ) : (circularHelix r h t).ofLp 0 = r * Real.cos t := by
  rfl

/-- Second coordinate of `InnerProductGeometry.circularHelix`. -/
@[simp, grind =]
lemma circularHelix_apply_one (r h t : ℝ) : (circularHelix r h t).ofLp 1 = r * Real.sin t := by
  rfl

/-- Third coordinate of `InnerProductGeometry.circularHelix`. -/
@[simp, grind =]
lemma circularHelix_apply_two (r h t : ℝ) : (circularHelix r h t).ofLp 2 = h * t := by
  rfl

/-- The circular helix `InnerProductGeometry.circularHelix r h` is $C^n$ for every $n$. -/
theorem contDiff_circularHelix (r h : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (circularHelix r h) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const.mul contDiff_id

private lemma deriv_circularHelix (r h t : ℝ) :
    deriv (circularHelix r h) t = toLp 2 ![-r * Real.sin t, r * Real.cos t, h] := by
  rw [funext (circularHelix_def r h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul r).congr_deriv (by ring))
    (((hasDerivAt_id' t).const_mul h).congr_deriv (by ring))).deriv

private lemma deriv_deriv_circularHelix (r h t : ℝ) :
    deriv (deriv (circularHelix r h)) t = toLp 2 ![-r * Real.cos t, -r * Real.sin t, 0] := by
  rw [funext (deriv_circularHelix r h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_sin t).const_mul (-r)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (hasDerivAt_const t h)).deriv

private lemma deriv3_circularHelix (r h t : ℝ) :
    deriv (deriv (deriv (circularHelix r h))) t =
      toLp 2 ![r * Real.sin t, -r * Real.cos t, 0] := by
  rw [funext (deriv_deriv_circularHelix r h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul (-r)).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul (-r)).congr_deriv (by ring))
    (hasDerivAt_const t (0 : ℝ))).deriv

private lemma norm_deriv_circularHelix (r h t : ℝ) :
    ‖deriv (circularHelix r h) t‖ = √(r ^ 2 + h ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), deriv_circularHelix, norm_sq_toLp_vec3]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

private lemma cross_deriv_circularHelix (r h t : ℝ) :
    toLp 2 (ofLp (deriv (circularHelix r h) t) ⨯₃
      ofLp (deriv (deriv (circularHelix r h)) t)) =
      toLp 2 ![h * r * Real.sin t, -h * r * Real.cos t, r ^ 2] := by
  rw [deriv_circularHelix, deriv_deriv_circularHelix]
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
  · dsimp only [Fin.mk_one, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

private lemma norm_cross_deriv_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    ‖toLp 2 (ofLp (deriv (circularHelix r h) t) ⨯₃
      ofLp (deriv (deriv (circularHelix r h)) t))‖ = r * √(r ^ 2 + h ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), cross_deriv_circularHelix, norm_sq_toLp_vec3]
  linear_combination h ^ 2 * r ^ 2 * Real.sin_sq_add_cos_sq t

/-- For $r > 0$, the circular helix $\gamma_{r, h}$ is regular at every $t \in \mathbb{R}$. -/
theorem deriv_circularHelix_ne_zero {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    deriv (circularHelix r h) t ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_deriv_circularHelix]
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- For $r > 0$, the Frenet curvature of the circular helix $\gamma_{r, h}$ is the positive
constant $r / (r^2 + h^2)$. -/
@[simp, grind =]
theorem frenetCurvature_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    frenetCurvature (circularHelix r h) t = r / (r ^ 2 + h ^ 2) := by
  rw [frenetCurvature_eq_norm_crossProduct_div, norm_cross_deriv_circularHelix hr,
    norm_deriv_circularHelix]
  have hs_pos : 0 < r ^ 2 + h ^ 2 := by positivity
  have hsq : √(r ^ 2 + h ^ 2) ^ 3 = (r ^ 2 + h ^ 2) * √(r ^ 2 + h ^ 2) := by
    rw [pow_succ, Real.sq_sqrt hs_pos.le]
  have hsqrt_ne : √(r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  rw [hsq]
  field_simp [hs_pos.ne', hsqrt_ne]

/-- For $r > 0$, the Frenet torsion of the circular helix $\gamma_{r, h}$ is the constant
$h / (r^2 + h^2)$. -/
@[simp, grind =]
theorem frenetTorsion_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    frenetTorsion (circularHelix r h) t = h / (r ^ 2 + h ^ 2) := by
  have hreg := deriv_circularHelix_ne_zero hr h t
  have hs_pos : 0 < r ^ 2 + h ^ 2 := by positivity
  have hW_ne : toLp 2 (ofLp (deriv (circularHelix r h) t) ⨯₃
      ofLp (deriv (deriv (circularHelix r h)) t)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cross_deriv_circularHelix hr]
    exact mul_ne_zero hr.ne' (Real.sqrt_pos.mpr hs_pos).ne'
  have hacc := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr hW_ne
  rw [frenetTorsion_eq_inner_crossProduct_div (contDiff_circularHelix r h).contDiffAt hreg hacc,
    norm_cross_deriv_circularHelix hr, mul_pow, Real.sq_sqrt hs_pos.le,
    cross_deriv_circularHelix, deriv3_circularHelix, inner_toLp_vec3]
  have hnum : h * r * Real.sin t * (r * Real.sin t) +
      -h * r * Real.cos t * (-r * Real.cos t) + r ^ 2 * 0 = h * r ^ 2 := by
    linear_combination h * r ^ 2 * Real.sin_sq_add_cos_sq t
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [hnum]; field_simp [hr2, hs_pos.ne']

private lemma norm_unitVec_e3 : ‖(toLp 2 ![0, 0, (1 : ℝ)] : ℝ³)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, norm_sq_toLp_vec3]; norm_num

/-- For any $r, h \in \mathbb{R}$, the circular helix $\gamma_{r, h}$ is a generalized helix on
every parameter set $s \subseteq \mathbb{R}$ with axis $e_3 = (0, 0, 1)$. -/
theorem isGeneralizedHelixOn_circularHelix (r h : ℝ) (s : Set ℝ) :
    IsGeneralizedHelixOn (circularHelix r h) s := by
  refine ⟨toLp 2 ![0, 0, 1], norm_unitVec_e3, (√(r ^ 2 + h ^ 2))⁻¹ * h, fun t _ ↦ ?_⟩
  rw [curveTangent_def, real_inner_smul_left, norm_deriv_circularHelix, deriv_circularHelix,
    inner_toLp_vec3]; ring

/-- At pitch $h = 0$, the circular helix $\gamma_{r, 0}$ lies in the plane through
$\gamma_{r, 0}(t_0)$ orthogonal to $e_3 = (0, 0, 1)$. -/
theorem exists_planar_unit_vector_circularHelix_zero (r t₀ : ℝ) :
    ∃ u : ℝ³, ‖u‖ = 1 ∧ ∀ t : ℝ, ⟪circularHelix r 0 t - circularHelix r 0 t₀, u⟫ = 0 := by
  refine ⟨toLp 2 ![0, 0, 1], norm_unitVec_e3, fun t ↦ ?_⟩
  rw [inner_sub_left, circularHelix_def, circularHelix_def, inner_toLp_vec3, inner_toLp_vec3]
  ring

/-- For $r > 0$ and nonzero pitch $h \neq 0$, the circular helix $\gamma_{r, h}$ does not lie in
any affine plane on any open interval $(a, b)$ containing $t_0$. -/
theorem not_planar_circularHelix_of_ne_zero {r h a b t₀ : ℝ}
    (hr : 0 < r) (hh : h ≠ 0) (ht₀ : t₀ ∈ Ioo a b) :
    ¬ ∃ u : ℝ³, ‖u‖ = 1 ∧ ∀ t ∈ Ioo a b,
        ⟪circularHelix r h t - circularHelix r h t₀, u⟫ = 0 := by
  intro hpl
  have hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature (circularHelix r h) t := fun t _ ↦ by
    rw [frenetCurvature_circularHelix hr]; positivity
  have hτ0 := (frenetTorsion_eq_zero_on_Ioo_iff_planar ht₀
    (contDiff_circularHelix r h).contDiffOn hκ).mpr hpl t₀ ht₀
  rw [frenetTorsion_circularHelix hr] at hτ0
  have hs_pos : 0 < r ^ 2 + h ^ 2 := by positivity
  exact hh ((div_eq_zero_iff.mp hτ0).resolve_right hs_pos.ne')

/-- The twisted cubic space curve $\eta(t) = (t, t^2 / 2, t^3 / 3) \in \mathbb{R}^3$. -/
noncomputable def twistedCubicCurve (t : ℝ) : ℝ³ :=
  toLp 2 ![t, t ^ 2 / 2, t ^ 3 / 3]

/-- Definitional unfolding of `InnerProductGeometry.twistedCubicCurve`. -/
lemma twistedCubicCurve_def (t : ℝ) :
    twistedCubicCurve t = toLp 2 ![t, t ^ 2 / 2, t ^ 3 / 3] := by
  rfl

/-- First coordinate of `InnerProductGeometry.twistedCubicCurve`. -/
@[simp, grind =]
lemma twistedCubicCurve_apply_zero (t : ℝ) : (twistedCubicCurve t).ofLp 0 = t := by
  rfl

/-- Second coordinate of `InnerProductGeometry.twistedCubicCurve`. -/
@[simp, grind =]
lemma twistedCubicCurve_apply_one (t : ℝ) : (twistedCubicCurve t).ofLp 1 = t ^ 2 / 2 := by
  rfl

/-- Third coordinate of `InnerProductGeometry.twistedCubicCurve`. -/
@[simp, grind =]
lemma twistedCubicCurve_apply_two (t : ℝ) : (twistedCubicCurve t).ofLp 2 = t ^ 3 / 3 := by
  rfl

/-- The twisted cubic `InnerProductGeometry.twistedCubicCurve` is $C^n$ for every $n$. -/
theorem contDiff_twistedCubicCurve {n : WithTop ℕ∞} : ContDiff ℝ n twistedCubicCurve := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_id
  · exact (contDiff_id.pow 2).div_const 2
  · exact (contDiff_id.pow 3).div_const 3

private lemma deriv_twistedCubicCurve (t : ℝ) :
    deriv twistedCubicCurve t = toLp 2 ![1, t, t ^ 2] := by
  rw [funext twistedCubicCurve_def]
  exact (hasDerivAt_vec3 (hasDerivAt_id' t)
    (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
    (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring))).deriv

private lemma deriv_deriv_twistedCubicCurve (t : ℝ) :
    deriv (deriv twistedCubicCurve) t = toLp 2 ![0, 1, 2 * t] := by
  rw [funext deriv_twistedCubicCurve]
  exact (hasDerivAt_vec3 (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id' t)
    ((hasDerivAt_pow 2 t).congr_deriv (by ring))).deriv

private lemma deriv3_twistedCubicCurve (t : ℝ) :
    deriv (deriv (deriv twistedCubicCurve)) t = toLp 2 ![0, 0, 2] := by
  rw [funext deriv_deriv_twistedCubicCurve]
  exact (hasDerivAt_vec3 (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (1 : ℝ))
    (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))).deriv

private lemma cross_deriv_twistedCubicCurve (t : ℝ) :
    toLp 2 (ofLp (deriv twistedCubicCurve t) ⨯₃
      ofLp (deriv (deriv twistedCubicCurve) t)) = toLp 2 ![t ^ 2, -2 * t, 1] := by
  rw [deriv_twistedCubicCurve, deriv_deriv_twistedCubicCurve]
  ext i
  fin_cases i <;>
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ofLp_toLp, cross_apply,
      Matrix.cons_val]; ring

private lemma norm_deriv_twistedCubicCurve (t : ℝ) :
    ‖deriv twistedCubicCurve t‖ = √(1 + t ^ 2 + t ^ 4) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), deriv_twistedCubicCurve, norm_sq_toLp_vec3]; ring

private lemma norm_cross_deriv_twistedCubicCurve (t : ℝ) :
    ‖toLp 2 (ofLp (deriv twistedCubicCurve t) ⨯₃
      ofLp (deriv (deriv twistedCubicCurve) t))‖ = √(1 + 4 * t ^ 2 + t ^ 4) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), cross_deriv_twistedCubicCurve, norm_sq_toLp_vec3]
  ring

/-- The twisted cubic $\eta(t) = (t, t^2/2, t^3/3)$ has strictly positive Frenet curvature at every
$t \in \mathbb{R}$. -/
theorem frenetCurvature_twistedCubicCurve_pos (t : ℝ) :
    0 < frenetCurvature twistedCubicCurve t := by
  rw [frenetCurvature_eq_norm_crossProduct_div, norm_cross_deriv_twistedCubicCurve,
    norm_deriv_twistedCubicCurve]
  have h1 : 0 < √(1 + 4 * t ^ 2 + t ^ 4) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < √(1 + t ^ 2 + t ^ 4) := Real.sqrt_pos.mpr (by positivity)
  positivity

private lemma sq_torsion_div_curvature_twistedCubicCurve (t : ℝ) :
    (frenetTorsion twistedCubicCurve t / frenetCurvature twistedCubicCurve t) ^ 2 =
      4 * (1 + t ^ 2 + t ^ 4) ^ 3 / (1 + 4 * t ^ 2 + t ^ 4) ^ 3 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (frenetCurvature_twistedCubicCurve_pos t)
  rw [frenetTorsion_eq_inner_crossProduct_div contDiff_twistedCubicCurve.contDiffAt hreg hacc,
    frenetCurvature_eq_norm_crossProduct_div, norm_cross_deriv_twistedCubicCurve,
    norm_deriv_twistedCubicCurve, cross_deriv_twistedCubicCurve,
    deriv3_twistedCubicCurve, inner_toLp_vec3]
  have ha : 0 < 1 + t ^ 2 + t ^ 4 := by positivity
  have hb : 0 < 1 + 4 * t ^ 2 + t ^ 4 := by positivity
  have hpa : (√(1 + t ^ 2 + t ^ 4) ^ 3) ^ 2 = (1 + t ^ 2 + t ^ 4) ^ 3 := by
    rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt ha.le]
  rw [Real.sq_sqrt hb.le, div_pow, div_pow, div_pow, hpa, Real.sq_sqrt hb.le]
  field_simp [ha.ne', hb.ne']; ring

/-- On the twisted cubic $\eta(t) = (t, t^2/2, t^3/3)$, the torsion-to-curvature ratio takes
distinct values at $t = 1$ and $t = 2$. -/
theorem torsion_div_curvature_twistedCubicCurve_one_ne_two :
    frenetTorsion twistedCubicCurve 1 / frenetCurvature twistedCubicCurve 1 ≠
      frenetTorsion twistedCubicCurve 2 / frenetCurvature twistedCubicCurve 2 := by
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [sq_torsion_div_curvature_twistedCubicCurve 1,
    sq_torsion_div_curvature_twistedCubicCurve 2] at hsq
  norm_num at hsq

/-- The twisted cubic $\eta(t) = (t, t^2/2, t^3/3)$ is not a generalized helix on $(0, 3)$. -/
theorem not_isGeneralizedHelixOn_twistedCubicCurve :
    ¬ IsGeneralizedHelixOn twistedCubicCurve (Ioo 0 3) := by
  intro hhel
  obtain ⟨r, hr⟩ := (isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const (by norm_num)
    contDiff_twistedCubicCurve.contDiffOn
    (fun t _ ↦ frenetCurvature_twistedCubicCurve_pos t)).mp hhel
  exact torsion_div_curvature_twistedCubicCurve_one_ne_two
    ((hr 1 ⟨by norm_num, by norm_num⟩).trans (hr 2 ⟨by norm_num, by norm_num⟩).symm)

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 3)`: there exists a $C^3$ space curve with
strictly positive curvature and nonvanishing torsion on $(0, 3)$ that is a generalized helix on
$(0, 3)$. -/
theorem exists_isGeneralizedHelixOn_nonplanar :
    ∃ γ : ℝ → ℝ³, ContDiff ℝ 3 γ ∧
      (∀ t ∈ Ioo (0 : ℝ) 3, 0 < frenetCurvature γ t ∧ frenetTorsion γ t ≠ 0) ∧
      IsGeneralizedHelixOn γ (Ioo 0 3) := by
  refine ⟨circularHelix 1 1, contDiff_circularHelix 1 1, fun t _ ↦ ?_,
    isGeneralizedHelixOn_circularHelix 1 1 (Ioo 0 3)⟩
  rw [frenetCurvature_circularHelix zero_lt_one, frenetTorsion_circularHelix zero_lt_one]
  constructor <;> norm_num

/-- Nontrivial negative witness on `EuclideanSpace ℝ (Fin 3)`: there exists a $C^3$ space curve with
strictly positive curvature on $(0, 3)$ that is not a generalized helix on $(0, 3)$. -/
theorem exists_not_isGeneralizedHelixOn :
    ∃ γ : ℝ → ℝ³, ContDiff ℝ 3 γ ∧
      (∀ t ∈ Ioo (0 : ℝ) 3, 0 < frenetCurvature γ t) ∧
      ¬ IsGeneralizedHelixOn γ (Ioo 0 3) :=
  ⟨twistedCubicCurve, contDiff_twistedCubicCurve,
    fun t _ ↦ frenetCurvature_twistedCubicCurve_pos t,
    not_isGeneralizedHelixOn_twistedCubicCurve⟩

end SpaceCurves

end InnerProductGeometry
