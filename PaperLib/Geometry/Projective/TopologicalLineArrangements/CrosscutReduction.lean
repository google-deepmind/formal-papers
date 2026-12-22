module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Melchior
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline
public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.PathConnected

import PaperLib.Geometry.Projective.TopologicalLineArrangements.PseudolineLift

/-!
# Stereographic Reduction of Topological Line Arrangements to Antipodal Crosscut Systems

This module defines planar antipodal crosscut systems inside a Jordan domain in $\mathbb{C}$ and
proves that every finite non-pencil topological line arrangement in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is incidence-isomorphic to an antipodal crosscut system:

1. **Antipodal crosscut systems (`PaperLib.LineArrangement.AntipodalCrosscut`)**: A Jordan curve
   $C \subseteq \mathbb{C}$ parameterized by $S^1 \simeq_t C$, together with $n \ge 2$ injective
   crosscuts joining antipodal parameter points $\exp(i\theta_j)$ and $-\exp(i\theta_j)$
   ($\theta_j \in (0, \pi)$) through $\mathrm{Int}(C)$ that meet pairwise uniquely inside
   $\mathrm{Int}(C)$ when $\theta_j \neq \theta_k$ and are internally disjoint when
   $\theta_j = \theta_k$.
2. **Stereographic reduction**: Using the antipodal spherical lift and hemisphere decomposition
   from `PseudolineLift`, every finite non-pencil topological line arrangement $\mathcal{A}$ in
   $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with $|\mathcal{A}| \ge 2$ is incidence-isomorphic to
   an `AntipodalCrosscut n` with $n + 1 = |\mathcal{A}|$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.LineArrangement.AntipodalCrosscut`: planar carrier for an antipodal crosscut
  arrangement inside a Jordan curve in $\mathbb{C}$, together with `affineVertices`, `VertexIndex`,
  and `MemVertex`.

## Main results

- `PaperLib.LineArrangement.exists_antipodalCrosscut_of_isTopologicalLineArrangement`: incidence
  reduction of finite non-pencil topological line arrangements in
  $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ to `AntipodalCrosscut`.

## References

- B. Grünbaum, *Arrangements and Spreads*, CBMS Regional Conference Series in Mathematics, vol. 10,
  American Mathematical Society, Providence, RI, 1972, Chapter 3, ISBN 978-0-8218-1659-2.
- J. E. Goodman, *Proof of a conjecture of Burr, Grünbaum, and Sloane*, Discrete Mathematics 32
  (1980), 27–35, doi:10.1016/0012-365X(80)90096-5.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open Metric Set Topology TauCeti LineArrangement
open scoped LinearAlgebra.Projectivization unitInterval

namespace PaperLib.LineArrangement

/-! ### 1. Circle Angle Helpers -/

section CircleAngleHelpers

private abbrev Sphere2 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private noncomputable abbrev rp2Mk : Sphere2 → TauCeti.RealProjectiveSpace 2 :=
  TauCeti.RealProjectiveSpace.mk 2

private lemma circle_exp_pi : Circle.exp Real.pi = (-1 : Circle) :=
  Subtype.ext Complex.exp_pi_mul_I

private lemma circle_exp_add_pi (θ : ℝ) : Circle.exp (θ + Real.pi) = -Circle.exp θ := by
  rw [Circle.exp_add, circle_exp_pi, mul_neg_one]

private lemma circle_exp_neg_pi : Circle.exp (-Real.pi) = (-1 : Circle) := by
  rw [Circle.exp_neg, circle_exp_pi]; apply Subtype.ext; simp

private lemma circle_neg_ne_self (z : Circle) : -z ≠ z := by
  intro h
  have hval : -(z : ℂ) = (z : ℂ) := congrArg Subtype.val h
  have hz0 : (z : ℂ) = 0 :=
    (mul_eq_zero.mp (by linear_combination -hval : (2 : ℂ) * (z : ℂ) = 0)).resolve_left two_ne_zero
  exact Circle.coe_ne_zero z hz0

private lemma circle_exp_ne_one_and_neg_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Circle.exp θ ≠ 1 ∧ Circle.exp θ ≠ -1 := by
  refine ⟨fun h1 ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h1
    have hgt : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by nlinarith [hθ.1, Real.pi_pos])
    have hlt : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [hθ.2, Real.pi_pos])
    omega
  · rw [← circle_exp_pi] at hneg
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hneg
    have hgt : (-1 : ℤ) < m := by
      exact_mod_cast (show (-1 : ℝ) < m by nlinarith [hθ.1, Real.pi_pos])
    have hlt : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by nlinarith [hθ.2, Real.pi_pos])
    omega

private lemma circle_exp_eq_or_neg_eq_iff_of_mem_Ioo {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioo 0 Real.pi) (h₂ : θ₂ ∈ Set.Ioo 0 Real.pi) :
    (Circle.exp θ₁ = Circle.exp θ₂ ∨ Circle.exp θ₁ = -Circle.exp θ₂) ↔ θ₁ = θ₂ := by
  refine ⟨?_, fun h ↦ Or.inl (by rw [h])⟩
  rintro (heq | hneg)
  · exact ((Circle.exp_injOn_Icc (a := 0) (b := Real.pi) (by linarith [Real.pi_pos])).mono
      Set.Ioo_subset_Icc_self) h₁ h₂ heq
  · rw [← circle_exp_add_pi] at hneg
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hneg
    have hgt : (-1 : ℤ) < m := by
      exact_mod_cast (show (-1 : ℝ) < m by nlinarith [h₁.1, h₂.2, Real.pi_pos])
    have hlt : m < 0 := by
      exact_mod_cast (show (m : ℝ) < 0 by nlinarith [h₁.2, h₂.1, Real.pi_pos])
    omega

private lemma exists_angle_mem_Ioo_of_ne_one_neg_one {z : Circle} (h1 : z ≠ 1) (hn1 : z ≠ -1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi, Circle.exp θ = z ∨ Circle.exp θ = -z := by
  have hle : (z : ℂ).arg ≤ Real.pi := Complex.arg_le_pi z
  have hlt : -Real.pi < (z : ℂ).arg := Complex.neg_pi_lt_arg z
  have hne0 : (z : ℂ).arg ≠ 0 := fun h0 ↦ h1 (Circle.arg_eq_zero.mp h0)
  have hnepi : (z : ℂ).arg ≠ Real.pi := fun hp ↦ by
    have := Circle.exp_arg z; rw [hp, circle_exp_pi] at this; exact hn1 this.symm
  rcases lt_or_gt_of_ne hne0 with h | h
  · exact ⟨(z : ℂ).arg + Real.pi, ⟨by linarith, by linarith⟩,
      Or.inr (by rw [circle_exp_add_pi, Circle.exp_arg])⟩
  · exact ⟨(z : ℂ).arg, ⟨h, lt_of_le_of_ne hle hnepi⟩, Or.inl (Circle.exp_arg z)⟩

end CircleAngleHelpers

/-! ### 2. Antipodal Crosscut Systems in the Complex Plane -/

section AntipodalCrosscut

/-- An **antipodal crosscut system** of size `n ≥ 2` in $\mathbb{C}$: a Jordan curve `curve`
parameterized by `param : Circle ≃ₜ ↥curve`, angles `angle : Fin n → ℝ` in $(0, \pi)$ not all
equal, and `n` injective paths `arc i` connecting the antipodal boundary points
`param (Circle.exp (angle i))` and `param (-Circle.exp (angle i))` through `jordanInside curve`,
such that two crosscuts are internally disjoint if they share an angle and meet at a unique
interior point otherwise. -/
structure AntipodalCrosscut (n : ℕ) where
  /-- There are at least two crosscuts (corresponding to `n + 1 ≥ 3` lines). -/
  two_le : 2 ≤ n
  /-- The ambient Jordan curve representing the distinguished line at infinity. -/
  curve : Set ℂ
  /-- Homeomorphism parameterizing `curve` by the unit circle `Circle`. -/
  param : Circle ≃ₜ ↥curve
  /-- Polar angle in $(0, \pi)$ selecting the antipodal endpoint pair of each crosscut. -/
  angle : Fin n → ℝ
  /-- Every crosscut angle lies strictly between $0$ and $\pi$. -/
  angle_mem : ∀ i : Fin n, angle i ∈ Set.Ioo (0 : ℝ) Real.pi
  /-- The $i$-th crosscut path from `param (Circle.exp (angle i))` to
  `param (-Circle.exp (angle i))`. -/
  arc : (i : Fin n) → Path ((param (Circle.exp (angle i)) : ℂ))
                           ((param (-Circle.exp (angle i)) : ℂ))
  /-- Each crosscut path is injective. -/
  arc_injective : ∀ i : Fin n, Function.Injective (arc i)
  /-- Every open interior point of a crosscut lies in `TauCeti.jordanInside curve`. -/
  arc_interior : ∀ (i : Fin n) (t : unitInterval), t ∈ Set.Ioo (0 : unitInterval) 1 →
    arc i t ∈ TauCeti.jordanInside curve
  /-- Distinct crosscuts sharing the same boundary angle are disjoint on their open interiors. -/
  disjoint_of_angle_eq : ∀ {i j : Fin n}, i ≠ j → angle i = angle j →
    Disjoint (arc i '' Set.Ioo (0 : unitInterval) 1)
             (arc j '' Set.Ioo (0 : unitInterval) 1)
  /-- Crosscuts with distinct boundary angles intersect at a unique open interior point. -/
  existsUnique_of_angle_ne : ∀ {i j : Fin n}, angle i ≠ angle j →
    ∃! z : ℂ, z ∈ arc i '' Set.Ioo (0 : unitInterval) 1 ∧
              z ∈ arc j '' Set.Ioo (0 : unitInterval) 1
  /-- Not all crosscuts share the same boundary angle (non-pencil condition). -/
  exists_angle_ne : ∃ i j : Fin n, angle i ≠ angle j

namespace AntipodalCrosscut

variable {n : ℕ} (C : AntipodalCrosscut n)

/-- The bounding curve of an `AntipodalCrosscut` is a Jordan curve in $\mathbb{C}$. -/
theorem isJordanCurve_curve : TauCeti.IsJordanCurve C.curve :=
  TauCeti.isJordanCurve_iff.mpr ⟨C.param.symm⟩

/-- The starting endpoint `C.arc i 0` of every crosscut lies on `C.curve`. -/
theorem arc_zero_mem_curve (i : Fin n) : C.arc i 0 ∈ C.curve := by
  rw [(C.arc i).source]; exact (C.param (Circle.exp (C.angle i))).property

/-- The terminal endpoint `C.arc i 1` of every crosscut lies on `C.curve`. -/
theorem arc_one_mem_curve (i : Fin n) : C.arc i 1 ∈ C.curve := by
  rw [(C.arc i).target]; exact (C.param (-Circle.exp (C.angle i))).property

/-- Every open interior point of a crosscut lies outside `C.curve`. -/
theorem arc_interior_notMem_curve (i : Fin n) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) : C.arc i t ∉ C.curve :=
  Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self C.curve) (C.arc_interior i t ht)

/-- The open interior of every crosscut is disjoint from `C.curve`. -/
theorem disjoint_arc_interior_curve (i : Fin n) :
    Disjoint (C.arc i '' Set.Ioo (0 : unitInterval) 1) C.curve :=
  Set.disjoint_left.mpr fun _ ⟨_, ht, h⟩ ↦ h ▸ C.arc_interior_notMem_curve i ht

/-- A point `C.arc i t` lies on `C.curve` if and only if `t = 0` or `t = 1`. -/
@[simp, grind =]
theorem arc_mem_curve_iff (i : Fin n) (t : unitInterval) :
    C.arc i t ∈ C.curve ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun ht ↦ ?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ C.arc_zero_mem_curve i)
    (fun h1 ↦ h1 ▸ C.arc_one_mem_curve i)⟩
  by_contra hne
  push Not at hne
  exact C.arc_interior_notMem_curve i
    ⟨lt_of_le_of_ne t.property.1 (Ne.symm hne.1), lt_of_le_of_ne t.property.2 hne.2⟩ ht

/-- The two endpoints of every crosscut are distinct. -/
theorem arc_zero_ne_arc_one (i : Fin n) : C.arc i 0 ≠ C.arc i 1 := by
  rw [(C.arc i).source, (C.arc i).target]
  exact fun h ↦ (circle_neg_ne_self _).symm (C.param.injective (Subtype.ext h))

/-- The set of affine intersection vertices of `C`, consisting of all points `z : ℂ` lying in the
open interiors of at least two distinct crosscuts. -/
def affineVertices : Set ℂ :=
  {z : ℂ | ∃ i j : Fin n, i ≠ j ∧
    z ∈ C.arc i '' Set.Ioo (0 : unitInterval) 1 ∧
    z ∈ C.arc j '' Set.Ioo (0 : unitInterval) 1}

/-- Definitional equality for `AntipodalCrosscut.affineVertices`. -/
lemma affineVertices_def :
    C.affineVertices =
      {z : ℂ | ∃ i j : Fin n, i ≠ j ∧
        z ∈ C.arc i '' Set.Ioo (0 : unitInterval) 1 ∧
        z ∈ C.arc j '' Set.Ioo (0 : unitInterval) 1} := by rfl

/-- Membership characterization for `AntipodalCrosscut.affineVertices`. -/
lemma mem_affineVertices_iff {z : ℂ} :
    z ∈ C.affineVertices ↔ ∃ i j : Fin n, i ≠ j ∧
      z ∈ C.arc i '' Set.Ioo (0 : unitInterval) 1 ∧
      z ∈ C.arc j '' Set.Ioo (0 : unitInterval) 1 := Iff.rfl

/-- Every affine vertex lies in `TauCeti.jordanInside C.curve`. -/
theorem affineVertices_subset_jordanInside : C.affineVertices ⊆ TauCeti.jordanInside C.curve := by
  rintro z ⟨i, _, _, ⟨_, ht, rfl⟩, _⟩
  exact C.arc_interior i _ ht

/-- The set `C.affineVertices` of interior intersection vertices is finite. -/
theorem finite_affineVertices : C.affineVertices.Finite := by
  have hsub : C.affineVertices ⊆
      ⋃ p : {p : Fin n × Fin n // C.angle p.1 ≠ C.angle p.2},
        (C.arc p.val.1 '' Set.Ioo (0 : unitInterval) 1 ∩
          C.arc p.val.2 '' Set.Ioo (0 : unitInterval) 1) := by
    rintro z ⟨i, j, hij, hzi, hzj⟩
    have hang : C.angle i ≠ C.angle j := fun heq ↦
      Set.disjoint_left.mp (C.disjoint_of_angle_eq hij heq) hzi hzj
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hang⟩, hzi, hzj⟩
  refine (Set.finite_iUnion fun p ↦ ?_).subset hsub
  obtain ⟨z₀, hz₀, huniq⟩ := C.existsUnique_of_angle_ne p.property
  have heq : C.arc p.val.1 '' Set.Ioo (0 : unitInterval) 1 ∩
      C.arc p.val.2 '' Set.Ioo (0 : unitInterval) 1 = {z₀} :=
    Set.ext fun z ↦ ⟨fun hz ↦ huniq z hz, fun hz ↦ hz.symm ▸ hz₀⟩
  rw [heq]; exact Set.finite_singleton z₀

/-- The vertex index type of `C`: affine interior vertices on the left, and boundary angle classes
(vertices on the curve at infinity) on the right. -/
abbrev VertexIndex : Type :=
  ↥C.affineVertices ⊕ ↥(Set.range C.angle)

/-- Incidence relation between vertex indices `v : C.VertexIndex` and line indices `a : Fin (n + 1)`
where `i.castSucc` indexes the $i$-th crosscut and `Fin.last n` indexes the bounding curve. -/
def MemVertex (v : C.VertexIndex) (a : Fin (n + 1)) : Prop :=
  match v with
  | .inl z => Fin.lastCases False (fun i ↦ z.val ∈ C.arc i '' Set.Ioo (0 : unitInterval) 1) a
  | .inr θ => Fin.lastCases True (fun i ↦ C.angle i = θ.val) a

/-- Definitional unfolding of `AntipodalCrosscut.MemVertex`. -/
lemma memVertex_def (v : C.VertexIndex) (a : Fin (n + 1)) :
    C.MemVertex v a =
      match v with
      | .inl z => Fin.lastCases False (fun i ↦ z.val ∈ C.arc i '' Set.Ioo (0 : unitInterval) 1) a
      | .inr θ => Fin.lastCases True (fun i ↦ C.angle i = θ.val) a := by rfl

/-- Incidence of an affine vertex with the `i`-th crosscut. -/
@[simp, grind =]
lemma memVertex_inl_castSucc (z : ↥C.affineVertices) (i : Fin n) :
    C.MemVertex (.inl z) i.castSucc ↔ z.val ∈ C.arc i '' Set.Ioo (0 : unitInterval) 1 := by
  simp [MemVertex]

/-- No affine vertex lies on the bounding curve (`Fin.last n`). -/
@[simp]
lemma not_memVertex_inl_last (z : ↥C.affineVertices) :
    ¬ C.MemVertex (.inl z) (Fin.last n) := by
  simp [MemVertex]

/-- Incidence of a boundary angle vertex with the `i`-th crosscut. -/
@[simp, grind =]
lemma memVertex_inr_castSucc (θ : ↥(Set.range C.angle)) (i : Fin n) :
    C.MemVertex (.inr θ) i.castSucc ↔ C.angle i = θ.val := by
  simp [MemVertex]

/-- Every boundary angle vertex lies on the bounding curve (`Fin.last n`). -/
@[simp]
lemma memVertex_inr_last (θ : ↥(Set.range C.angle)) :
    C.MemVertex (.inr θ) (Fin.last n) := by
  simp [MemVertex]

end AntipodalCrosscut

end AntipodalCrosscut

/-! ### 3. Stereographic Reduction of Topological Line Arrangements -/

section StereographicReduction

private lemma exists_crosscut_of_pseudoline
    {L₀ L₁ : Set (TauCeti.RealProjectiveSpace 2)}
    (hL₁ : TopologicalSpace.IsPseudoline L₁)
    {p₁ : TauCeti.RealProjectiveSpace 2}
    (hp₁_L₁ : p₁ ∈ L₁)
    (hp₁_uniq : ∀ x, x ∈ L₁ → x ∈ L₀ → x = p₁)
    {Hpos Hneg : Set Sphere2}
    (hHpos_open : IsOpen Hpos) (hHneg_open : IsOpen Hneg)
    (hH_disj : Disjoint Hpos Hneg) (hH_neg : Hneg = Neg.neg '' Hpos)
    (hH_union : Hpos ∪ Hneg = (rp2Mk ⁻¹' L₀)ᶜ)
    {q₀ : Sphere2} (hq₀_Hneg : q₀ ∈ Hneg)
    {curve : Set ℂ}
    (hjordanInside_eq : TauCeti.jordanInside curve = sphere2StereoEmb q₀ ⁻¹' Hpos)
    (param : Circle ≃ₜ ↥curve) (eLift0 : Circle ≃ₜ ↥(rp2Mk ⁻¹' L₀))
    (heLift0_anti : ∀ z : Circle, (eLift0 (-z) : Sphere2) = -(eLift0 z : Sphere2))
    (w₀ : Circle)
    (hparam_emb : ∀ z : Circle, sphere2StereoEmb q₀ (param z : ℂ) = (eLift0 (w₀ * z)).val)
    {θ : ℝ} (hθ_mk : rp2Mk (eLift0 (w₀ * Circle.exp θ)).val = p₁) :
    ∃ (γ : Path ((param (Circle.exp θ) : ℂ)) ((param (-Circle.exp θ) : ℂ))),
      Function.Injective γ ∧
      (∀ t : I, t ∈ Set.Ioo (0 : I) 1 → γ t ∈ TauCeti.jordanInside curve) ∧
      (∀ z : ℂ, z ∈ γ '' Set.Ioo (0 : I) 1 ↔
        z ∈ TauCeti.jordanInside curve ∧ rp2Mk (sphere2StereoEmb q₀ z) ∈ L₁) := by
  have hq₀_notL₀ : q₀ ∉ rp2Mk ⁻¹' L₀ := by
    have hmem : q₀ ∈ (rp2Mk ⁻¹' L₀)ᶜ := hH_union ▸ Or.inr hq₀_Hneg
    exact hmem
  obtain ⟨eLift1, heLift1_anti⟩ := exists_antipodal_homeomorph_circle_preimage_of_isPseudoline hL₁
  let a₁ : Sphere2 := (eLift0 (w₀ * Circle.exp θ)).val
  have ha₁_L₁ : a₁ ∈ rp2Mk ⁻¹' L₁ := by change rp2Mk a₁ ∈ L₁; rw [hθ_mk]; exact hp₁_L₁
  let v₁ : Circle := eLift1.symm ⟨a₁, ha₁_L₁⟩
  have hv₁ : (eLift1 v₁).val = a₁ := congrArg Subtype.val (eLift1.apply_symm_apply ⟨a₁, ha₁_L₁⟩)
  have hneg_v₁ : (eLift1 (-v₁)).val = -a₁ := by rw [heLift1_anti, hv₁]
  have h_not_L₀ : ∀ t : I, t ∈ Set.Ioo (0 : I) 1 →
      (eLift1 (v₁ * Circle.exp (Real.pi * (t : ℝ)))).val ∉ rp2Mk ⁻¹' L₀ := by
    intro t ht hmemL₀
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hmk_eq : rp2Mk (eLift1 (v₁ * Circle.exp (Real.pi * (t : ℝ)))).val = rp2Mk a₁ :=
      (hp₁_uniq _ (eLift1 _).property hmemL₀).trans hθ_mk.symm
    have hne := circle_exp_ne_one_and_neg_one_of_mem_Ioo
      ⟨mul_pos Real.pi_pos ht0, by nlinarith [ht1, Real.pi_pos]⟩
    rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 2 _ _).mp hmk_eq with heq | hneg
    · rw [← hv₁] at heq
      exact hne.1 (mul_left_cancel ((eLift1.injective (Subtype.ext heq)).trans (mul_one v₁).symm))
    · rw [← hneg_v₁] at hneg
      exact hne.2
        (mul_left_cancel ((eLift1.injective (Subtype.ext hneg)).trans (mul_neg_one v₁).symm))
  let α_pos : Set Sphere2 :=
    (fun t : I ↦ (eLift1 (v₁ * Circle.exp (Real.pi * (t : ℝ)))).val) '' Set.Ioo (0 : I) 1
  have hα_sub : α_pos ⊆ Hpos ∪ Hneg := by
    rw [hH_union]; rintro _ ⟨t, ht, rfl⟩; exact h_not_L₀ t ht
  have hIoo_conn : IsConnected (Set.Ioo (0 : I) 1) :=
    ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩, by change (0 : ℝ) < 1 / 2; norm_num,
      by change (1 / 2 : ℝ) < 1; norm_num⟩, isPreconnected_Ioo⟩
  have hα_conn : IsConnected α_pos := hIoo_conn.image _
    (continuous_subtypeVal.comp <| eLift1.continuous.comp <|
      continuous_const.mul <| Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtypeVal)).continuousOn
  have hsign_ex : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t : I, t ∈ Set.Ioo (0 : I) 1 →
        (eLift1 (v₁ * Circle.exp (s * Real.pi * (t : ℝ)))).val ∈ Hpos := by
    rcases hα_conn.isPreconnected.subset_or_subset hHpos_open hHneg_open hH_disj hα_sub with
        hsub | hsub
    · exact ⟨1, Or.inl rfl, fun t ht ↦ by simpa using hsub ⟨t, ht, rfl⟩⟩
    · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
      have ht0 : (0 : ℝ) < t := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      let t' : I := ⟨1 - (t : ℝ), by linarith [t.property.2], by linarith [t.property.1]⟩
      have ht' : t' ∈ Set.Ioo (0 : I) 1 :=
        ⟨by change (0 : ℝ) < 1 - t; linarith, by change 1 - (t : ℝ) < 1; linarith⟩
      obtain ⟨y, hy, hy_eq⟩ := hH_neg ▸ hsub ⟨t', ht', rfl⟩
      dsimp only at hy_eq
      have hexp_rel : Circle.exp (-1 * Real.pi * (t : ℝ)) = -Circle.exp (Real.pi * (t' : ℝ)) := by
        rw [show -1 * Real.pi * (t : ℝ) = Real.pi * (t' : ℝ) + (-Real.pi) by
              change -1 * Real.pi * (t : ℝ) = Real.pi * (1 - (t : ℝ)) + (-Real.pi); ring,
            Circle.exp_add, circle_exp_neg_pi, mul_neg_one]
      rw [hexp_rel, mul_neg, heLift1_anti, ← hy_eq, neg_neg]
      exact hy
  obtain ⟨s, hs, hs_Hpos⟩ := hsign_ex
  have hexp_s1 : Circle.exp (s * Real.pi) = -1 := by
    rcases hs with rfl | rfl
    · simpa using circle_exp_pi
    · simpa using circle_exp_neg_pi
  let rawPath : I → Sphere2 := fun t ↦ (eLift1 (v₁ * Circle.exp (s * Real.pi * (t : ℝ)))).val
  have hraw_ne_q₀ : ∀ t : I, rawPath t ≠ q₀ := fun t ht_eq ↦ by
    by_cases ht0 : t = 0
    · subst ht0; exact hq₀_notL₀ ((by simpa [rawPath, hv₁] using ht_eq : a₁ =
        q₀) ▸ (eLift0 _).property)
    · by_cases ht1 : t = 1
      · subst ht1
        have h1eq : -a₁ = q₀ := by simpa [rawPath, hexp_s1, hneg_v₁] using ht_eq
        have : -a₁ ∈ rp2Mk ⁻¹' L₀ := by
          change TauCeti.RealProjectiveSpace.mk 2 (-a₁) ∈ L₀
          rw [TauCeti.RealProjectiveSpace.mk_neg]; exact (eLift0 _).property
        exact hq₀_notL₀ (h1eq ▸ this)
      · exact Set.disjoint_left.mp hH_disj
          (hs_Hpos t ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩)
          (by change rawPath t ∈ Hneg; rwa [ht_eq])
  have hraw_cont : Continuous rawPath :=
    continuous_subtypeVal.comp <| eLift1.continuous.comp <|
      continuous_const.mul <| Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtypeVal)
  let γ : Path ((param (Circle.exp θ) : ℂ)) ((param (-Circle.exp θ) : ℂ)) :=
    { toFun := fun t ↦ sphere2StereoHomeomorph q₀ ⟨rawPath t, hraw_ne_q₀ t⟩
      continuous_toFun := (sphere2StereoHomeomorph q₀).continuous.comp (hraw_cont.subtype_mk _)
      source' := injective_sphere2StereoEmb q₀ <| by
        rw [sphere2StereoEmb_sphere2StereoHomeomorph, hparam_emb]; simp [rawPath, hv₁, a₁]
      target' := injective_sphere2StereoEmb q₀ <| by
        rw [sphere2StereoEmb_sphere2StereoHomeomorph, hparam_emb]
        simp [rawPath, hexp_s1, hneg_v₁, a₁, mul_neg, heLift0_anti] }
  have hγ_emb : ∀ t : I, sphere2StereoEmb q₀ (γ t) = rawPath t :=
    fun t ↦ sphere2StereoEmb_sphere2StereoHomeomorph q₀ ⟨rawPath t, hraw_ne_q₀ t⟩
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h ↦ by
    have hraw_eq : rawPath t₁ = rawPath t₂ := by rw [← hγ_emb t₁, ← hγ_emb t₂, h]
    have hexp_eq : Circle.exp (s * Real.pi * (t₁ : ℝ)) = Circle.exp (s * Real.pi * (t₂ : ℝ)) :=
      mul_left_cancel (eLift1.injective (Subtype.ext hraw_eq))
    rcases hs with rfl | rfl
    · have h1 : Real.pi * (t₁ : ℝ) ∈ Set.Icc 0 Real.pi :=
        ⟨mul_nonneg Real.pi_pos.le t₁.property.1, by nlinarith [t₁.property.2, Real.pi_pos]⟩
      have h2 : Real.pi * (t₂ : ℝ) ∈ Set.Icc 0 Real.pi :=
        ⟨mul_nonneg Real.pi_pos.le t₂.property.1, by nlinarith [t₂.property.2, Real.pi_pos]⟩
      have := (Circle.exp_injOn_Icc (a := 0) (b := Real.pi) (by linarith [Real.pi_pos]))
        h1 h2 (by simpa using hexp_eq)
      exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero this)
    · have h1 : -Real.pi * (t₁ : ℝ) ∈ Set.Icc (-Real.pi) 0 :=
        ⟨by nlinarith [t₁.property.2, Real.pi_pos], by nlinarith [t₁.property.1, Real.pi_pos]⟩
      have h2 : -Real.pi * (t₂ : ℝ) ∈ Set.Icc (-Real.pi) 0 :=
        ⟨by nlinarith [t₂.property.2, Real.pi_pos], by nlinarith [t₂.property.1, Real.pi_pos]⟩
      have := (Circle.exp_injOn_Icc (a := -Real.pi) (b := 0) (by linarith [Real.pi_pos]))
        h1 h2 (by simpa using hexp_eq)
      exact Subtype.ext (by nlinarith [Real.pi_pos])
  have hγ_int : ∀ t : I, t ∈ Set.Ioo (0 : I) 1 → γ t ∈ TauCeti.jordanInside curve := fun t ht ↦ by
    rw [hjordanInside_eq, Set.mem_preimage, hγ_emb]; exact hs_Hpos t ht
  have hγ_char : ∀ z : ℂ, z ∈ γ '' Set.Ioo (0 : I) 1 ↔
      z ∈ TauCeti.jordanInside curve ∧ rp2Mk (sphere2StereoEmb q₀ z) ∈ L₁ := by
    intro z
    refine ⟨fun ⟨t, ht, htz⟩ ↦ htz ▸ ⟨hγ_int t ht, hγ_emb t ▸
        (eLift1 _).property⟩, fun ⟨hzI, hzL⟩ ↦ ?_⟩
    rw [hjordanInside_eq, Set.mem_preimage] at hzI
    let w : Circle := v₁⁻¹ * eLift1.symm ⟨sphere2StereoEmb q₀ z, hzL⟩
    have hw_eq : (eLift1 (v₁ * w)).val = sphere2StereoEmb q₀ z := by simp [w, mul_inv_cancel_left]
    have hw_ne1 : w ≠ 1 := fun h1 ↦ by
      rw [h1, mul_one, hv₁] at hw_eq
      exact (hH_union ▸ Or.inl hzI : sphere2StereoEmb q₀ z ∈ (rp2Mk ⁻¹' L₀)ᶜ) (hw_eq ▸
          (eLift0 _).property)
    have hw_nen1 : w ≠ -1 := fun hn1 ↦ by
      rw [hn1, mul_neg_one, hneg_v₁] at hw_eq
      have : -a₁ ∈ rp2Mk ⁻¹' L₀ := by
        change TauCeti.RealProjectiveSpace.mk 2 (-a₁) ∈ L₀
        rw [TauCeti.RealProjectiveSpace.mk_neg]; exact (eLift0 _).property
      exact (hH_union ▸ Or.inl hzI : sphere2StereoEmb q₀ z ∈ (rp2Mk ⁻¹' L₀)ᶜ) (hw_eq ▸ this)
    obtain ⟨φ, hφ_mem, hφ_pos | hφ_neg⟩ := exists_angle_mem_Ioo_of_ne_one_neg_one hw_ne1 hw_nen1
    · have hdiv_pos : 0 < φ / Real.pi := div_pos hφ_mem.1 Real.pi_pos
      have hdiv_lt : φ / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hφ_mem.2
      let t₁ : I := ⟨φ / Real.pi, hdiv_pos.le, hdiv_lt.le⟩
      have ht₁ : t₁ ∈ Set.Ioo (0 : I) 1 := ⟨hdiv_pos, hdiv_lt⟩
      rcases hs with rfl | rfl
      · refine ⟨t₁, ht₁, injective_sphere2StereoEmb q₀ ?_⟩
        rw [hγ_emb]
        change (eLift1 (v₁ * Circle.exp (1 * Real.pi * (φ / Real.pi)))).val = sphere2StereoEmb q₀ z
        rw [one_mul, mul_div_cancel₀ _ Real.pi_ne_zero, hφ_pos, hw_eq]
      · exfalso
        let t₂ : I := ⟨1 - φ / Real.pi, by linarith, by linarith⟩
        have ht₂ : t₂ ∈ Set.Ioo (0 : I) 1 :=
          ⟨by change (0 : ℝ) < 1 - φ / Real.pi; linarith,
           by change 1 - φ / Real.pi < 1; linarith⟩
        have hrel : -1 * Real.pi * (t₂ : ℝ) = φ + (-Real.pi) := by
          change -1 * Real.pi * (1 - φ / Real.pi) = φ + (-Real.pi)
          field_simp [Real.pi_ne_zero]; ring
        have hraw_eq : rawPath t₂ = -sphere2StereoEmb q₀ z := by
          dsimp only [rawPath]
          rw [hrel, Circle.exp_add, circle_exp_neg_pi, mul_neg_one, hφ_pos, mul_neg,
            heLift1_anti, hw_eq]
        exact Set.disjoint_left.mp hH_disj hzI
          (hH_neg ▸ ⟨rawPath t₂, hs_Hpos t₂ ht₂, by rw [hraw_eq, neg_neg]⟩)
    · have hdiv_pos : 0 < φ / Real.pi := div_pos hφ_mem.1 Real.pi_pos
      have hdiv_lt : φ / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hφ_mem.2
      let t₁ : I := ⟨1 - φ / Real.pi, by linarith, by linarith⟩
      have ht₁ : t₁ ∈ Set.Ioo (0 : I) 1 :=
        ⟨by change (0 : ℝ) < 1 - φ / Real.pi; linarith,
         by change 1 - φ / Real.pi < 1; linarith⟩
      rcases hs with rfl | rfl
      · exfalso
        let t₂ : I := ⟨φ / Real.pi, hdiv_pos.le, hdiv_lt.le⟩
        have ht₂ : t₂ ∈ Set.Ioo (0 : I) 1 := ⟨hdiv_pos, hdiv_lt⟩
        have hraw_eq : rawPath t₂ = -sphere2StereoEmb q₀ z := by
          dsimp only [rawPath]
          change (eLift1 (v₁ * Circle.exp (1 * Real.pi * (φ / Real.pi)))).val =
              -sphere2StereoEmb q₀ z
          rw [one_mul, mul_div_cancel₀ _ Real.pi_ne_zero, hφ_neg, mul_neg, heLift1_anti, hw_eq]
        exact Set.disjoint_left.mp hH_disj hzI
          (hH_neg ▸ ⟨rawPath t₂, hs_Hpos t₂ ht₂, by rw [hraw_eq, neg_neg]⟩)
      · refine ⟨t₁, ht₁, injective_sphere2StereoEmb q₀ ?_⟩
        rw [hγ_emb]; dsimp only [rawPath]
        have hrel : -1 * Real.pi * (t₁ : ℝ) = φ + (-Real.pi) := by
          change -1 * Real.pi * (1 - φ / Real.pi) = φ + (-Real.pi)
          field_simp [Real.pi_ne_zero]; ring
        rw [hrel, Circle.exp_add, circle_exp_neg_pi, mul_neg_one, hφ_neg, neg_neg, hw_eq]
  exact ⟨γ, hγ_inj, hγ_int, hγ_char⟩

private lemma exists_antipodalCrosscut_realProjectiveSpace_at
    {𝒜 : Set (Set (TauCeti.RealProjectiveSpace 2))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜)
    (L₀ : Set (TauCeti.RealProjectiveSpace 2)) (hL₀ : L₀ ∈ 𝒜) :
    ∃ (C : AntipodalCrosscut (𝒜.ncard - 1))
      (eL : Fin ((𝒜.ncard - 1) + 1) ≃ ↥𝒜) (eV : C.VertexIndex ≃ ↥(vertices 𝒜))
      (Φ : ℂ → TauCeti.RealProjectiveSpace 2),
      eL (Fin.last (𝒜.ncard - 1)) = ⟨L₀, hL₀⟩ ∧
      (∀ (v : C.VertexIndex) (a : Fin ((𝒜.ncard - 1) + 1)), C.MemVertex v a ↔
          (eV v).val ∈ (eL a).val) ∧
      Continuous Φ ∧ IsOpenMap Φ ∧
      (∀ z : Circle, Φ (C.param z : ℂ) ∈ L₀) ∧
      (∀ p ∈ L₀, ∃ z : Circle, Φ (C.param z : ℂ) = p) ∧
      (∀ z₁ z₂ : Circle, Φ (C.param z₁ : ℂ) = Φ (C.param z₂ : ℂ) ↔ z₁ = z₂ ∨ z₁ = -z₂) ∧
      Set.BijOn Φ (TauCeti.jordanInside C.curve) L₀ᶜ ∧
      (∀ (i : Fin (𝒜.ncard - 1)) (z : ℂ),
        z ∈ C.arc i '' Set.Ioo (0 : I) 1 ↔
          z ∈ TauCeti.jordanInside C.curve ∧ Φ z ∈ (eL i.castSucc).val) ∧
      (∀ z : C.affineVertices, (eV (.inl z)).val = Φ z.val) ∧
      (∀ θ : ↥(Set.range C.angle), (eV (.inr θ)).val = Φ (C.param (Circle.exp θ.val) : ℂ)) := by
  classical
  have hline : IsLineArrangement 𝒜 :=
    isLineArrangement_iff.mpr fun _ h₁ _ h₂ hne ↦ harr.existsUnique_inter h₁ h₂ hne
  have hcard3 : 3 ≤ 𝒜.ncard := three_le_ncard_of_not_isPencil hline hcard hnp
  let n : ℕ := 𝒜.ncard - 1
  have hn2 : 2 ≤ n := by omega
  have hrest_fin : (𝒜 \ {L₀}).Finite := hfin.sdiff
  have _ : Finite ↥(𝒜 \ {L₀}) := hrest_fin.to_subtype
  have hrest_card : Nat.card ↥(𝒜 \ {L₀}) = n := by
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hL₀]
  let eRest : Fin n ≃ ↥(𝒜 \ {L₀}) := (Finite.equivFinOfCardEq hrest_card).symm
  let L : Fin n → Set (TauCeti.RealProjectiveSpace 2) := fun i ↦ (eRest i).val
  have hL_mem : ∀ i, L i ∈ 𝒜 := fun i ↦ (eRest i).property.1
  have hL_ne : ∀ i, L i ≠ L₀ := fun i ↦ (eRest i).property.2
  have hL_inj : Function.Injective L := fun i j h ↦ eRest.injective (Subtype.ext h)
  have hL₀_pseudo : TopologicalSpace.IsPseudoline L₀ := harr.isPseudoline hL₀
  obtain ⟨eLift0, heLift0_anti⟩ :=
    exists_antipodal_homeomorph_circle_preimage_of_isPseudoline hL₀_pseudo
  obtain ⟨Hpos, Hneg, hHpos_open, hHneg_open, hHpos_conn, hHneg_conn,
    hH_disj, hH_neg, hH_union⟩ := exists_antipodal_hemispheres_of_isPseudoline hL₀_pseudo
  obtain ⟨q₀, hq₀_Hneg⟩ := hHneg_conn.nonempty
  have hq₀_notL₀ : q₀ ∉ rp2Mk ⁻¹' L₀ := by
    have hmem : q₀ ∈ (rp2Mk ⁻¹' L₀)ᶜ := hH_union ▸ Or.inr hq₀_Hneg
    exact hmem
  have hp_ex : ∀ i : Fin n, ∃! p : TauCeti.RealProjectiveSpace 2, p ∈ L i ∧ p ∈ L₀ :=
    fun i ↦ harr.existsUnique_inter (hL_mem i) hL₀ (hL_ne i)
  let p : Fin n → TauCeti.RealProjectiveSpace 2 := fun i ↦ (hp_ex i).choose
  have hp_mem_L : ∀ i, p i ∈ L i := fun i ↦ (hp_ex i).choose_spec.1.1
  have hp_mem_L₀ : ∀ i, p i ∈ L₀ := fun i ↦ (hp_ex i).choose_spec.1.2
  have hp_uniq : ∀ (i : Fin n) {x : TauCeti.RealProjectiveSpace 2},
      x ∈ L i → x ∈ L₀ → x = p i := fun i {x} hx₁ hx₂ ↦ (hp_ex i).choose_spec.2 x ⟨hx₁, hx₂⟩
  -- Pick a rotation `w₀ : Circle` avoiding all lifted intersection points with `L₀`.
  let bad : Set Circle := ⋃ i : Fin n, {z : Circle | rp2Mk (eLift0 z).val = p i}
  have hbad_fin : bad.Finite := by
    refine Set.finite_iUnion fun i ↦ ?_
    obtain ⟨x_i, hx_i⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 (p i)
    have hx_i_L₀ : x_i ∈ rp2Mk ⁻¹' L₀ := by
      change TauCeti.RealProjectiveSpace.mk 2 x_i ∈ L₀; rw [hx_i]; exact hp_mem_L₀ i
    have hnx_i_L₀ : -x_i ∈ rp2Mk ⁻¹' L₀ := by
      change TauCeti.RealProjectiveSpace.mk 2 (-x_i) ∈ L₀
      rw [TauCeti.RealProjectiveSpace.mk_neg]; exact hx_i_L₀
    refine ((Set.finite_singleton (eLift0.symm ⟨-x_i, hnx_i_L₀⟩)).insert
      (eLift0.symm ⟨x_i, hx_i_L₀⟩)).subset fun z hz ↦ ?_
    rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 2 _ _).mp (hz.trans hx_i.symm) with h1 | h2
    · exact Or.inl (eLift0.injective (Subtype.ext (by simpa using h1)))
    · exact Or.inr (eLift0.injective (Subtype.ext (by simpa using h2)))
  have _ : Infinite Circle :=
    Infinite.of_injective (fun k : ℕ ↦ Circle.exp (1 / ((k : ℝ) + 1))) fun k₁ k₂ h ↦ by
      have hk : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ∈ Set.Icc 0 Real.pi := fun k ↦
        ⟨by positivity, le_trans (div_le_one_of_le₀ (by linarith) (by positivity))
          (by linarith [Real.two_le_pi])⟩
      have heq := (Circle.exp_injOn_Icc (a := 0) (b := Real.pi) (by linarith [Real.pi_pos]))
        (hk k₁) (hk k₂) h
      have h1 : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := by simpa using congrArg Inv.inv heq
      exact @Nat.cast_injective ℝ _ _ _ _ (by linarith)
  obtain ⟨w₀, hw₀_not_bad⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have hw₀_not : ∀ i : Fin n, rp2Mk (eLift0 w₀).val ≠ p i :=
    fun i hi ↦ hw₀_not_bad.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hneg_w₀_not : ∀ i : Fin n, rp2Mk (eLift0 (-w₀)).val ≠ p i := fun i hi ↦ by
    rw [heLift0_anti w₀] at hi
    change TauCeti.RealProjectiveSpace.mk 2 (-(eLift0 w₀).val) = p i at hi
    rw [TauCeti.RealProjectiveSpace.mk_neg] at hi
    exact hw₀_not i hi
  -- Define `curve` and `param`.
  let curve : Set ℂ := sphere2StereoEmb q₀ ⁻¹' (rp2Mk ⁻¹' L₀)
  have hjordanInside_eq : TauCeti.jordanInside curve = sphere2StereoEmb q₀ ⁻¹' Hpos :=
    jordanInside_sphere2StereoEmb_eq_hemisphere hL₀_pseudo hHpos_open hHneg_open hHpos_conn
      hHneg_conn hH_disj hH_union hq₀_Hneg
  have hparam_range : ∀ z : Circle, (eLift0 (w₀ * z)).val ≠ q₀ :=
    fun z h ↦ hq₀_notL₀ (h ▸ (eLift0 (w₀ * z)).property)
  let paramFun : Circle → ↥curve := fun z ↦
    ⟨sphere2StereoHomeomorph q₀ ⟨(eLift0 (w₀ * z)).val, hparam_range z⟩, by
      change sphere2StereoEmb q₀ _ ∈ rp2Mk ⁻¹' L₀
      rw [sphere2StereoEmb_sphere2StereoHomeomorph]; exact (eLift0 _).property⟩
  have hparam_cont : Continuous paramFun :=
    ((sphere2StereoHomeomorph q₀).continuous.comp <|
      (continuous_subtypeVal.comp <| eLift0.continuous.comp
        (continuous_const.mul continuous_id)).subtype_mk _).subtype_mk _
  have hparam_bij : Function.Bijective paramFun :=
    ⟨fun z₁ z₂ h ↦ mul_left_cancel <| eLift0.injective <| Subtype.ext <|
        congrArg (fun x : ({q₀}ᶜ : Set Sphere2) ↦ x.val)
          ((sphere2StereoHomeomorph q₀).injective (congrArg Subtype.val h)),
     fun ⟨w, hw⟩ ↦ ⟨w₀⁻¹ * eLift0.symm ⟨sphere2StereoEmb q₀ w, hw⟩, Subtype.ext <| by
        change sphere2StereoHomeomorph q₀
          ⟨(eLift0 (w₀ * (w₀⁻¹ * eLift0.symm ⟨sphere2StereoEmb q₀ w, hw⟩))).val, _⟩ = w
        simp [mul_inv_cancel_left]⟩⟩
  let param : Circle ≃ₜ ↥curve :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective paramFun hparam_bij) hparam_cont
  have hparam_emb : ∀ z : Circle, sphere2StereoEmb q₀ (param z : ℂ) = (eLift0 (w₀ * z)).val :=
    fun z ↦ sphere2StereoEmb_sphere2StereoHomeomorph q₀ ⟨(eLift0 (w₀ * z)).val, hparam_range z⟩
  -- Extract unique angles `angle i ∈ (0, π)`.
  have hθ_ex : ∀ i : Fin n, ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      rp2Mk (eLift0 (w₀ * Circle.exp θ)).val = p i := by
    intro i
    obtain ⟨x_i, hx_i⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 (p i)
    let z_i : Circle :=
      w₀⁻¹ * eLift0.symm ⟨x_i, by
        change TauCeti.RealProjectiveSpace.mk 2 x_i ∈ L₀; rw [hx_i]; exact hp_mem_L₀ i⟩
    have hz_i_mk : rp2Mk (eLift0 (w₀ * z_i)).val = p i := by simp [z_i, mul_inv_cancel_left, hx_i]
    have hz_ne1 : z_i ≠ 1 := fun h1 ↦ hw₀_not i (by simpa [h1] using hz_i_mk)
    have hz_nen1 : z_i ≠ -1 := fun hn1 ↦ hneg_w₀_not i (by simpa [hn1] using hz_i_mk)
    obtain ⟨θ, hθ_mem, hθ_eq | hθ_neg⟩ := exists_angle_mem_Ioo_of_ne_one_neg_one hz_ne1 hz_nen1
    · exact ⟨θ, hθ_mem, by rw [hθ_eq, hz_i_mk]⟩
    · refine ⟨θ, hθ_mem, ?_⟩
      rw [hθ_neg, mul_neg, heLift0_anti]
      change TauCeti.RealProjectiveSpace.mk 2 (-(eLift0 (w₀ * z_i)).val) = p i
      rw [TauCeti.RealProjectiveSpace.mk_neg]
      exact hz_i_mk
  let angle : Fin n → ℝ := fun i ↦ (hθ_ex i).choose
  have hangle_mem : ∀ i, angle i ∈ Set.Ioo (0 : ℝ) Real.pi := fun i ↦ (hθ_ex i).choose_spec.1
  have hangle_mk : ∀ i, rp2Mk (eLift0 (w₀ * Circle.exp (angle i))).val = p i :=
    fun i ↦ (hθ_ex i).choose_spec.2
  have hmk_angle_inj : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Set.Ioo 0 Real.pi → θ₂ ∈ Set.Ioo 0 Real.pi →
      rp2Mk (eLift0 (w₀ * Circle.exp θ₁)).val = rp2Mk (eLift0 (w₀ * Circle.exp θ₂)).val →
          θ₁ = θ₂ := by
    intro θ₁ θ₂ h₁ h₂ hmk
    rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 2 _ _).mp hmk with heq | hneg
    · exact (circle_exp_eq_or_neg_eq_iff_of_mem_Ioo h₁ h₂).mp
        (Or.inl (mul_left_cancel (eLift0.injective (Subtype.ext heq))))
    · rw [← heLift0_anti, ← mul_neg] at hneg
      exact (circle_exp_eq_or_neg_eq_iff_of_mem_Ioo h₁ h₂).mp
        (Or.inr (mul_left_cancel (eLift0.injective (Subtype.ext hneg))))
  have hangle_eq_iff : ∀ {i j : Fin n}, angle i = angle j ↔ p i = p j := fun {i j} ↦
    ⟨fun h ↦ by rw [← hangle_mk i, ← hangle_mk j, h],
     fun hpij ↦ hmk_angle_inj (hangle_mem i) (hangle_mem j) (by rw [hangle_mk i, hangle_mk j,
       hpij])⟩
  -- Build each crosscut `arc i` via `exists_crosscut_of_pseudoline`.
  have harc_ex : ∀ i : Fin n,
      ∃ (γ : Path ((param (Circle.exp (angle i)) : ℂ))
                  ((param (-Circle.exp (angle i)) : ℂ))),
        Function.Injective γ ∧
        (∀ t : I, t ∈ Set.Ioo (0 : I) 1 → γ t ∈ TauCeti.jordanInside curve) ∧
        (∀ z : ℂ, z ∈ γ '' Set.Ioo (0 : I) 1 ↔
          z ∈ TauCeti.jordanInside curve ∧ rp2Mk (sphere2StereoEmb q₀ z) ∈ L i) := fun i ↦
    exists_crosscut_of_pseudoline (harr.isPseudoline (hL_mem i)) (hp_mem_L i) (fun _ ↦ hp_uniq i)
      hHpos_open hHneg_open hH_disj hH_neg hH_union hq₀_Hneg hjordanInside_eq param eLift0
      heLift0_anti w₀ hparam_emb (hangle_mk i)
  let arc : (i : Fin n) → Path ((param (Circle.exp (angle i)) : ℂ))
                               ((param (-Circle.exp (angle i)) : ℂ)) :=
    fun i ↦ (harc_ex i).choose
  have harc_char : ∀ i z, z ∈ arc i '' Set.Ioo (0 : I) 1 ↔
      z ∈ TauCeti.jordanInside curve ∧ rp2Mk (sphere2StereoEmb q₀ z) ∈ L i :=
    fun i ↦ (harc_ex i).choose_spec.2.2
  -- Bijection `rp2Mk ∘ sphere2StereoEmb q₀` from `jordanInside curve` onto `L₀ᶜ`.
  have hbij_in :
      Set.BijOn (fun z ↦ rp2Mk (sphere2StereoEmb q₀ z)) (TauCeti.jordanInside curve) L₀ᶜ := by
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hmk ↦ ?_, fun q hq ↦ ?_⟩
    · have hz' : sphere2StereoEmb q₀ z ∈ Hpos := by rw [hjordanInside_eq] at hz; exact hz
      have hmem : sphere2StereoEmb q₀ z ∈ (TauCeti.RealProjectiveSpace.mk 2 ⁻¹' L₀)ᶜ :=
        hH_union ▸ Or.inl hz'
      exact hmem
    · rw [hjordanInside_eq, Set.mem_preimage] at hz₁ hz₂
      rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 2 _ _).mp hmk with heq | hneg
      · exact injective_sphere2StereoEmb q₀ heq
      · exact False.elim (Set.disjoint_left.mp hH_disj hz₁
          (hH_neg ▸ ⟨sphere2StereoEmb q₀ z₂, hz₂, hneg.symm⟩))
    · obtain ⟨x, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 q
      rcases (hH_union ▸ hq : x ∈ Hpos ∪ Hneg) with hx_pos | hx_neg
      · have hx_ne : x ∈ ({q₀}ᶜ : Set Sphere2) :=
          fun h ↦ Set.disjoint_left.mp hH_disj hx_pos (Set.mem_singleton_iff.mp h ▸ hq₀_Hneg)
        refine ⟨sphere2StereoHomeomorph q₀ ⟨x, hx_ne⟩, ?_, ?_⟩
        · rw [hjordanInside_eq, Set.mem_preimage, sphere2StereoEmb_sphere2StereoHomeomorph]
          exact hx_pos
        · dsimp only
          change TauCeti.RealProjectiveSpace.mk 2
            (sphere2StereoEmb q₀ (sphere2StereoHomeomorph q₀ ⟨x, hx_ne⟩)) = _
          rw [sphere2StereoEmb_sphere2StereoHomeomorph]
      · obtain ⟨y, hy_pos, rfl⟩ := hH_neg ▸ hx_neg
        have hy_ne : y ∈ ({q₀}ᶜ : Set Sphere2) :=
          fun h ↦ Set.disjoint_left.mp hH_disj hy_pos (Set.mem_singleton_iff.mp h ▸ hq₀_Hneg)
        refine ⟨sphere2StereoHomeomorph q₀ ⟨y, hy_ne⟩, ?_, ?_⟩
        · rw [hjordanInside_eq, Set.mem_preimage, sphere2StereoEmb_sphere2StereoHomeomorph]
          exact hy_pos
        · dsimp only
          change TauCeti.RealProjectiveSpace.mk 2
            (sphere2StereoEmb q₀ (sphere2StereoHomeomorph q₀ ⟨y, hy_ne⟩)) = _
          rw [sphere2StereoEmb_sphere2StereoHomeomorph, TauCeti.RealProjectiveSpace.mk_neg]
  let C : AntipodalCrosscut n :=
    { two_le := hn2
      curve := curve
      param := param
      angle := angle
      angle_mem := hangle_mem
      arc := arc
      arc_injective := fun i ↦ (harc_ex i).choose_spec.1
      arc_interior := fun i ↦ (harc_ex i).choose_spec.2.1
      disjoint_of_angle_eq := fun {i j} hij hang ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ by
        obtain ⟨hzI, hzLi⟩ := (harc_char i z).mp hzi
        obtain ⟨_, hzLj⟩ := (harc_char j z).mp hzj
        obtain ⟨_, -, huniq⟩ := harr.existsUnique_inter (hL_mem i) (hL_mem j) (hL_inj.ne hij)
        have heq_p : rp2Mk (sphere2StereoEmb q₀ z) = p i :=
          (huniq _ ⟨hzLi, hzLj⟩).trans
            (huniq (p i) ⟨hp_mem_L i, hangle_eq_iff.mp hang ▸ hp_mem_L j⟩).symm
        exact hbij_in.mapsTo hzI (heq_p ▸ hp_mem_L₀ i)
      existsUnique_of_angle_ne := fun {i j} hang ↦ by
        have hij : i ≠ j := fun h ↦ hang (congrArg angle h)
        have hpij : p i ≠ p j := fun h ↦ hang (hangle_eq_iff.mpr h)
        obtain ⟨q, ⟨hqLi, hqLj⟩, hquniq⟩ :=
          harr.existsUnique_inter (hL_mem i) (hL_mem j) (hL_inj.ne hij)
        have hq_notL₀ : q ∈ L₀ᶜ := fun hqL₀ ↦
          hpij ((hp_uniq i hqLi hqL₀).symm.trans (hp_uniq j hqLj hqL₀))
        obtain ⟨z₀, hz₀I, hz₀_mk⟩ := hbij_in.surjOn hq_notL₀
        dsimp only at hz₀_mk
        refine ⟨z₀, ⟨(harc_char i z₀).mpr ⟨hz₀I, hz₀_mk.symm ▸ hqLi⟩,
          (harc_char j z₀).mpr ⟨hz₀I, hz₀_mk.symm ▸ hqLj⟩⟩, fun z ⟨hzi, hzj⟩ ↦ ?_⟩
        obtain ⟨hzI, hzLi⟩ := (harc_char i z).mp hzi
        obtain ⟨_, hzLj⟩ := (harc_char j z).mp hzj
        exact hbij_in.injOn hzI hz₀I ((hquniq _ ⟨hzLi, hzLj⟩).trans hz₀_mk.symm)
      exists_angle_ne := by
        by_contra hall
        push Not at hall
        let i0 : Fin n := ⟨0, by omega⟩
        refine hnp (isPencil_iff.mpr ⟨p i0, fun M hM ↦ ?_⟩)
        by_cases hM₀ : M = L₀
        · exact hM₀ ▸ hp_mem_L₀ i0
        · let j : Fin n := eRest.symm ⟨M, hM, hM₀⟩
          have hLj : L j = M := congrArg Subtype.val (eRest.apply_symm_apply ⟨M, hM, hM₀⟩)
          exact hLj ▸ hangle_eq_iff.mp (hall i0 j) ▸ hp_mem_L j }
  -- Build `eL : Fin (n + 1) ≃ ↥𝒜` and `eV : C.VertexIndex ≃ ↥(vertices 𝒜)`.
  let eLFun : Fin (n + 1) → ↥𝒜 := Fin.lastCases ⟨L₀, hL₀⟩ (fun i ↦ ⟨L i, hL_mem i⟩)
  let eL : Fin (n + 1) ≃ ↥𝒜 := Equiv.ofBijective eLFun
    ⟨fun a b ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
        intro hab
      · rfl
      · exfalso
        simp only [eLFun, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at hab
        exact hL_ne j hab.symm
      · exfalso
        simp only [eLFun, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at hab
        exact hL_ne i hab
      · simp only [eLFun, Fin.lastCases_castSucc, Subtype.mk.injEq] at hab
        exact congrArg Fin.castSucc (hL_inj hab),
     fun ⟨M, hM⟩ ↦ if hM₀ : M = L₀ then ⟨Fin.last n, Subtype.ext (by simp [eLFun, hM₀])⟩
      else ⟨(eRest.symm ⟨M, hM, hM₀⟩).castSucc, Subtype.ext <| by
        simp only [eLFun, Fin.lastCases_castSucc]
        exact congrArg Subtype.val (eRest.apply_symm_apply ⟨M, hM, hM₀⟩)⟩⟩
  let eVFun : C.VertexIndex → ↥(vertices 𝒜) := fun v ↦
    match v with
    | .inl z =>
        ⟨rp2Mk (sphere2StereoEmb q₀ z.val), by
          obtain ⟨i, j, hij, hzi, hzj⟩ := z.property
          exact mem_vertices_iff.mpr ⟨L i, hL_mem i, L j, hL_mem j, hL_inj.ne hij,
            ((harc_char i z.val).mp hzi).2, ((harc_char j z.val).mp hzj).2⟩⟩
    | .inr θ =>
        ⟨rp2Mk (eLift0 (w₀ * Circle.exp θ.val)).val, by
          obtain ⟨i, hi⟩ := θ.property
          exact mem_vertices_iff.mpr ⟨L i, hL_mem i, L₀, hL₀, hL_ne i,
            by rw [← hi, hangle_mk i]; exact hp_mem_L i, (eLift0 _).property⟩⟩
  let eV : C.VertexIndex ≃ ↥(vertices 𝒜) := Equiv.ofBijective eVFun
    ⟨fun v₁ v₂ h ↦ by
      cases v₁ with
      | inl z₁ => cases v₂ with
        | inl z₂ =>
          exact congrArg Sum.inl <| Subtype.ext <| hbij_in.injOn
            (C.affineVertices_subset_jordanInside z₁.property)
                (C.affineVertices_subset_jordanInside z₂.property)
            (congrArg Subtype.val h)
        | inr θ₂ =>
          have hval : rp2Mk (sphere2StereoEmb q₀ z₁.val) =
              rp2Mk (eLift0 (w₀ * Circle.exp θ₂.val)).val := congrArg Subtype.val h
          exact False.elim (hbij_in.mapsTo (C.affineVertices_subset_jordanInside z₁.property)
            (hval.symm ▸ (eLift0 _).property))
      | inr θ₁ => cases v₂ with
        | inl z₂ =>
          have hval : rp2Mk (eLift0 (w₀ * Circle.exp θ₁.val)).val =
              rp2Mk (sphere2StereoEmb q₀ z₂.val) := congrArg Subtype.val h
          exact False.elim (hbij_in.mapsTo (C.affineVertices_subset_jordanInside z₂.property)
            (hval ▸ (eLift0 _).property))
        | inr θ₂ =>
          obtain ⟨i₁, hi₁⟩ := θ₁.property; obtain ⟨i₂, hi₂⟩ := θ₂.property
          exact congrArg Sum.inr <| Subtype.ext <|
            hmk_angle_inj (hi₁ ▸ hangle_mem i₁) (hi₂ ▸ hangle_mem i₂) (congrArg Subtype.val h),
     fun ⟨q, hq⟩ ↦ by
      obtain ⟨M₁, hM₁, M₂, hM₂, hMne, hqM₁, hqM₂⟩ := mem_vertices_iff.mp hq
      by_cases hqL₀ : q ∈ L₀
      · have hother : ∃ M ∈ 𝒜, M ≠ L₀ ∧ q ∈ M :=
          if h1 : M₁ = L₀ then ⟨M₂, hM₂, fun h2 ↦ hMne (h1.trans h2.symm), hqM₂⟩
          else ⟨M₁, hM₁, h1, hqM₁⟩
        obtain ⟨M, hM, hML₀, hqM⟩ := hother
        let i : Fin n := eRest.symm ⟨M, hM, hML₀⟩
        have hLi : L i = M := congrArg Subtype.val (eRest.apply_symm_apply ⟨M, hM, hML₀⟩)
        refine ⟨.inr ⟨angle i, ⟨i, rfl⟩⟩, Subtype.ext ?_⟩
        change rp2Mk (eLift0 (w₀ * Circle.exp (angle i))).val = q
        rw [hangle_mk i, hp_uniq i (hLi ▸ hqM) hqL₀]
      · have hM₁_ne : M₁ ≠ L₀ := fun h ↦ hqL₀ (h ▸ hqM₁)
        have hM₂_ne : M₂ ≠ L₀ := fun h ↦ hqL₀ (h ▸ hqM₂)
        let i₁ : Fin n := eRest.symm ⟨M₁, hM₁, hM₁_ne⟩
        let i₂ : Fin n := eRest.symm ⟨M₂, hM₂, hM₂_ne⟩
        have hLi₁ : L i₁ = M₁ := congrArg Subtype.val (eRest.apply_symm_apply ⟨M₁, hM₁, hM₁_ne⟩)
        have hLi₂ : L i₂ = M₂ := congrArg Subtype.val (eRest.apply_symm_apply ⟨M₂, hM₂, hM₂_ne⟩)
        have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hMne (by rw [← hLi₁, ← hLi₂, h])
        obtain ⟨z, hzI, hz_mk⟩ := hbij_in.surjOn hqL₀
        dsimp only at hz_mk
        exact ⟨.inl ⟨z, ⟨i₁, i₂, hi₁₂, (harc_char i₁ z).mpr ⟨hzI, hz_mk.symm ▸ hLi₁.symm ▸ hqM₁⟩,
          (harc_char i₂ z).mpr ⟨hzI, hz_mk.symm ▸ hLi₂.symm ▸ hqM₂⟩⟩⟩, Subtype.ext hz_mk⟩⟩
  have heL : ∀ x, eL x = eLFun x := fun _ ↦ rfl
  have heV : ∀ x, eV x = eVFun x := fun _ ↦ rfl
  let Φ : ℂ → TauCeti.RealProjectiveSpace 2 := fun z ↦ rp2Mk (sphere2StereoEmb q₀ z)
  have hcont_Φ : Continuous Φ :=
    (TauCeti.RealProjectiveSpace.continuous_mk 2).comp (continuous_sphere2StereoEmb q₀)
  have hisOpen_rp2Mk : IsOpenMap rp2Mk := fun U hU ↦ by
    rw [← (TauCeti.RealProjectiveSpace.isQuotientMap_mk 2).isOpen_preimage]
    have hpre : rp2Mk ⁻¹' (rp2Mk '' U) = U ∪ (Neg.neg ⁻¹' U) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_union,
        TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
      refine ⟨fun ⟨y, hyU, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hxy with rfl | h
        · exact Or.inl hyU
        · exact Or.inr (h ▸ hyU)
      · rcases h with hx | hx
        · exact ⟨x, hx, Or.inl rfl⟩
        · exact ⟨-x, hx, Or.inr rfl⟩
    rw [hpre]
    exact hU.union (hU.preimage continuous_neg)
  have hisOpen_Φ : IsOpenMap Φ := hisOpen_rp2Mk.comp (isOpenMap_sphere2StereoEmb q₀)
  refine ⟨C, eL, eV, Φ, ?_, fun v a ↦ ?_, hcont_Φ, hisOpen_Φ, ?_, ?_, ?_, hbij_in, ?_,
    fun _ ↦ rfl, fun θ ↦ ?_⟩
  · change eL (Fin.last n) = ⟨L₀, hL₀⟩
    rw [heL]; simp [eLFun]
  · cases v with
    | inl z =>
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · change C.MemVertex (.inl z) (Fin.last n) ↔ (eV (.inl z)).val ∈ (eL (Fin.last n)).val
        rw [heL, heV]
        simp only [AntipodalCrosscut.not_memVertex_inl_last, false_iff,
          eLFun, eVFun, Fin.lastCases_last]
        exact hbij_in.mapsTo (C.affineVertices_subset_jordanInside z.property)
      · rw [AntipodalCrosscut.memVertex_inl_castSucc, heL, heV]
        simp only [eLFun, eVFun, Fin.lastCases_castSucc]
        change z.val ∈ arc i '' Set.Ioo (0 : I) 1 ↔ rp2Mk (sphere2StereoEmb q₀ z.val) ∈ L i
        rw [harc_char i z.val]; exact and_iff_right
            (C.affineVertices_subset_jordanInside z.property)
    | inr θ =>
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · change C.MemVertex (.inr θ) (Fin.last n) ↔ (eV (.inr θ)).val ∈ (eL (Fin.last n)).val
        rw [heL, heV]
        simp only [AntipodalCrosscut.memVertex_inr_last, true_iff,
          eLFun, eVFun, Fin.lastCases_last]
        exact (eLift0 _).property
      · rw [AntipodalCrosscut.memVertex_inr_castSucc, heL, heV]
        simp only [eLFun, eVFun, Fin.lastCases_castSucc]
        change angle i = θ.val ↔ rp2Mk (eLift0 (w₀ * Circle.exp θ.val)).val ∈ L i
        obtain ⟨j, hj⟩ := θ.property
        exact ⟨fun h ↦ by rw [← h, hangle_mk i]; exact hp_mem_L i, fun hmem ↦
          (hmk_angle_inj (hj ▸ hangle_mem j) (hangle_mem i)
            ((hp_uniq i hmem (eLift0 _).property).trans (hangle_mk i).symm)).symm⟩
  · intro z
    change rp2Mk (sphere2StereoEmb q₀ (param z : ℂ)) ∈ L₀
    rw [hparam_emb z]; exact (eLift0 _).property
  · intro q hq
    obtain ⟨x, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 q
    refine ⟨w₀⁻¹ * eLift0.symm ⟨x, hq⟩, ?_⟩
    change rp2Mk (sphere2StereoEmb q₀ (param (w₀⁻¹ * eLift0.symm ⟨x, hq⟩) : ℂ)) = rp2Mk x
    rw [hparam_emb, mul_inv_cancel_left]; simp
  · intro z₁ z₂
    change rp2Mk (sphere2StereoEmb q₀ (param z₁ : ℂ)) =
        rp2Mk (sphere2StereoEmb q₀ (param z₂ : ℂ)) ↔ z₁ = z₂ ∨ z₁ = -z₂
    rw [hparam_emb z₁, hparam_emb z₂, TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
    constructor
    · rintro (heq | hneg)
      · exact Or.inl (mul_left_cancel (eLift0.injective (Subtype.ext heq)))
      · rw [← heLift0_anti, ← mul_neg] at hneg
        exact Or.inr (mul_left_cancel (eLift0.injective (Subtype.ext hneg)))
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · rw [mul_neg, heLift0_anti]; exact Or.inr rfl
  · intro i z
    rw [heL]; simp only [eLFun, Fin.lastCases_castSucc]
    exact harc_char i z
  · change rp2Mk (eLift0 (w₀ * Circle.exp θ.val)).val =
      rp2Mk (sphere2StereoEmb q₀ (param (Circle.exp θ.val) : ℂ))
    rw [hparam_emb]

/-- A topological realization of an `AntipodalCrosscut n` inside
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with a distinguished line at infinity `L₀ ∈ 𝒜`. The
continuous open map `Φ : ℂ → ℙ ℝ (Fin 3 → ℝ)` restricts to a homeomorphism from
`TauCeti.jordanInside C.curve` onto `L₀ᶜ` and maps `C.curve` onto `L₀` as the 2-to-1 antipodal
quotient. -/
structure AntipodalCrosscutRealization
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (L₀ : Set (ℙ ℝ (Fin 3 → ℝ)))
    (hL₀ : L₀ ∈ 𝒜) (n : ℕ) where
  /-- The underlying planar antipodal crosscut diagram on `n` affine lines. -/
  C : AntipodalCrosscut n
  /-- Bijection from `Fin (n + 1)` to `𝒜` placing `L₀` at `Fin.last n`. -/
  eL : Fin (n + 1) ≃ ↥𝒜
  /-- The distinguished line at infinity is `eL (Fin.last n)`. -/
  eL_last : eL (Fin.last n) = ⟨L₀, hL₀⟩
  /-- Bijection from crosscut vertices to arrangement vertices. -/
  eV : C.VertexIndex ≃ ↥(vertices 𝒜)
  /-- Incidence preservation between `C` and `𝒜`. -/
  hinc : ∀ (v : C.VertexIndex) (a : Fin (n + 1)), C.MemVertex v a ↔ (eV v).val ∈ (eL a).val
  /-- Continuous open stereographic-quotient map `ℂ → ℙ ℝ (Fin 3 → ℝ)`. -/
  Φ : ℂ → ℙ ℝ (Fin 3 → ℝ)
  /-- Continuity of `Φ`. -/
  continuous_Φ : Continuous Φ
  /-- `Φ` is an open map on `ℂ`. -/
  isOpenMap_Φ : IsOpenMap Φ
  /-- `Φ` maps `C.curve` into `L₀`. -/
  Φ_param_mem : ∀ z : Circle, Φ (C.param z : ℂ) ∈ L₀
  /-- `Φ ∘ C.param` maps `Circle` surjectively onto `L₀`. -/
  Φ_param_surj : ∀ p ∈ L₀, ∃ z : Circle, Φ (C.param z : ℂ) = p
  /-- Antipodal identification on `Circle`: `Φ (C.param z₁) = Φ (C.param z₂) ↔ z₁ = ±z₂`. -/
  Φ_param_eq_iff : ∀ z₁ z₂ : Circle,
    Φ (C.param z₁ : ℂ) = Φ (C.param z₂ : ℂ) ↔ z₁ = z₂ ∨ z₁ = -z₂
  /-- `Φ` restricts to a bijection from `TauCeti.jordanInside C.curve` onto `L₀ᶜ`. -/
  Φ_bij_inside : Set.BijOn Φ (TauCeti.jordanInside C.curve) L₀ᶜ
  /-- Interior of `C.arc i` matches the `Φ`-preimage of `(eL i.castSucc).1` inside
  `TauCeti.jordanInside C.curve`. -/
  Φ_arc_char : ∀ (i : Fin n) (z : ℂ),
    z ∈ C.arc i '' Set.Ioo (0 : I) 1 ↔
      z ∈ TauCeti.jordanInside C.curve ∧ Φ z ∈ (eL i.castSucc).val
  /-- Affine vertices map via `Φ`. -/
  Φ_eV_inl : ∀ z : C.affineVertices, (eV (.inl z)).val = Φ z.val
  /-- Boundary vertices map via `Φ ∘ C.param ∘ Circle.exp`. -/
  Φ_eV_inr : ∀ θ : ↥(Set.range C.angle), (eV (.inr θ)).val = Φ (C.param (Circle.exp θ.val) : ℂ)

/-- **Parameterized stereographic crosscut realization**: For any finite non-pencil topological
line arrangement $\mathcal{A}$ in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with
$|\mathcal{A}| \ge 2$ and any chosen line at infinity $L_0 \in \mathcal{A}$, there exists an
`AntipodalCrosscutRealization L₀ hL₀ (𝒜.ncard - 1)`. -/
theorem exists_antipodalCrosscutRealization_at
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜)
    (L₀ : Set (ℙ ℝ (Fin 3 → ℝ))) (hL₀ : L₀ ∈ 𝒜) :
    Nonempty (AntipodalCrosscutRealization L₀ hL₀ (𝒜.ncard - 1)) := by
  let hRP : ℙ ℝ (Fin 3 → ℝ) ≃ₜ TauCeti.RealProjectiveSpace 2 :=
    (TauCeti.RealProjectiveSpace.homeomorphProjectivization 2).symm
  let 𝒜' : Set (Set (TauCeti.RealProjectiveSpace 2)) := (Set.image hRP) '' 𝒜
  have hncard' : 𝒜'.ncard = 𝒜.ncard :=
    Set.ncard_image_of_injective 𝒜 hRP.injective.image_injective
  have hcard' : 2 ≤ 𝒜'.ncard := hncard' ▸ hcard
  have hnp' : ¬ IsPencil 𝒜' := fun hp ↦ by
    obtain ⟨q, hq⟩ := isPencil_iff.mp hp
    refine hnp (isPencil_iff.mpr ⟨hRP.symm q, fun L hL ↦ ?_⟩)
    obtain ⟨x, hx, hxq⟩ := hq (hRP '' L) ⟨L, hL, rfl⟩
    exact (by rw [← hxq, hRP.symm_apply_apply] : hRP.symm q = x) ▸ hx
  have hL₀' : hRP '' L₀ ∈ 𝒜' := ⟨L₀, hL₀, rfl⟩
  obtain ⟨C', eL', eV', Φ', heL'_last, hinc', hcont', hisOpen', hpmem', hpsurj', hpeq',
    hbij', harc', hinl', hinr'⟩ :=
    exists_antipodalCrosscut_realProjectiveSpace_at (hfin.image _)
      (hRP.isTopologicalLineArrangement_image harr) hcard' hnp' (hRP '' L₀) hL₀'
  have himg_cancel : ∀ L : Set (ℙ ℝ (Fin 3 → ℝ)), hRP.symm '' (hRP '' L) = L := fun L ↦ by
    ext x
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ by simpa [← hyx] using hy,
      fun hx ↦ ⟨hRP x, ⟨x, hx, rfl⟩, hRP.symm_apply_apply x⟩⟩
  let eqL : ↥𝒜' ≃ ↥𝒜 := Equiv.ofBijective
    (fun M ↦ ⟨hRP.symm '' M.val, by obtain ⟨L, hL, hLM⟩ := M.property; rwa [← hLM, himg_cancel L]⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hRP.symm.injective.image_injective (congrArg Subtype.val h)),
     fun ⟨L, hL⟩ ↦ ⟨⟨hRP '' L, ⟨L, hL, rfl⟩⟩, Subtype.ext (himg_cancel L)⟩⟩
  let eqV : ↥(vertices 𝒜') ≃ ↥(vertices 𝒜) := Equiv.ofBijective
    (fun p ↦ ⟨hRP.symm p.val, by
      obtain ⟨_, ⟨L₁, hL₁, rfl⟩, _, ⟨L₂, hL₂, rfl⟩, hne, ⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩ :=
        mem_vertices_iff.mp p.property
      exact mem_vertices_iff.mpr ⟨L₁, hL₁, L₂, hL₂, fun h ↦ hne (by rw [h]),
        by simpa [← h1] using hx₁, by simpa [← h2] using hx₂⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hRP.symm.injective (congrArg Subtype.val h)),
     fun ⟨p, hp⟩ ↦ by
       obtain ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩ := mem_vertices_iff.mp hp
       exact ⟨⟨hRP p, mem_vertices_iff.mpr ⟨hRP '' L₁, ⟨L₁, hL₁, rfl⟩, hRP '' L₂, ⟨L₂, hL₂, rfl⟩,
         hRP.injective.image_injective.ne hne, ⟨p, hp₁, rfl⟩, ⟨p, hp₂, rfl⟩⟩⟩,
         Subtype.ext (hRP.symm_apply_apply p)⟩⟩
  have hcast : 𝒜'.ncard - 1 = 𝒜.ncard - 1 := congrArg (· - 1) hncard'
  let Φ : ℂ → ℙ ℝ (Fin 3 → ℝ) := fun z ↦ hRP.symm (Φ' z)
  have hR' : AntipodalCrosscutRealization L₀ hL₀ (𝒜'.ncard - 1) :=
    { C := C'
      eL := eL'.trans eqL
      eL_last := by
        change eqL (eL' (Fin.last (𝒜'.ncard - 1))) = ⟨L₀, hL₀⟩
        rw [heL'_last]
        exact Subtype.ext (himg_cancel L₀)
      eV := eV'.trans eqV
      hinc := fun v a ↦ by
        rw [hinc' v a]
        exact hRP.symm.injective.mem_set_image.symm
      Φ := Φ
      continuous_Φ := hRP.symm.continuous.comp hcont'
      isOpenMap_Φ := hRP.symm.isOpenMap.comp hisOpen'
      Φ_param_mem := fun z ↦ by
        obtain ⟨y, hy, hyEq⟩ := hpmem' z
        simpa [Φ, ← hyEq] using hy
      Φ_param_surj := fun p hp ↦ by
        obtain ⟨z, hz⟩ := hpsurj' (hRP p) ⟨p, hp, rfl⟩
        exact ⟨z, by simp [Φ, hz]⟩
      Φ_param_eq_iff := fun z₁ z₂ ↦ by
        simp only [Φ, EmbeddingLike.apply_eq_iff_eq]
        exact hpeq' z₁ z₂
      Φ_bij_inside := by
        refine ⟨fun z hz hmem ↦ hbij'.mapsTo hz ⟨_, hmem, hRP.apply_symm_apply _⟩,
          fun z₁ hz₁ z₂ hz₂ heq ↦ hbij'.injOn hz₁ hz₂ (hRP.symm.injective heq),
          fun q hq ↦ ?_⟩
        have hq' : hRP q ∈ (hRP '' L₀)ᶜ := fun ⟨x, hx, hxq⟩ ↦ hq (hRP.injective hxq ▸ hx)
        obtain ⟨z, hzI, hzEq⟩ := hbij'.surjOn hq'
        exact ⟨z, hzI, by simp [Φ, hzEq]⟩
      Φ_arc_char := fun i z ↦ by
        rw [harc' i z]
        exact and_congr_right fun _ ↦ hRP.symm.injective.mem_set_image.symm
      Φ_eV_inl := fun z ↦ by
        simp only [Equiv.trans_apply, Φ]
        exact congrArg hRP.symm (hinl' z)
      Φ_eV_inr := fun θ ↦ by
        simp only [Equiv.trans_apply, Φ]
        exact congrArg hRP.symm (hinr' θ) }
  exact ⟨hcast ▸ hR'⟩

/-- **Stereographic crosscut reduction of topological line arrangements**: Every finite non-pencil
topological line arrangement $\mathcal{A}$ in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with
$|\mathcal{A}| \ge 2$ is incidence-isomorphic to an `AntipodalCrosscut n` with
$n + 1 = |\mathcal{A}|$. -/
theorem exists_antipodalCrosscut_of_isTopologicalLineArrangement
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    ∃ (n : ℕ) (C : AntipodalCrosscut n)
      (eL : Fin (n + 1) ≃ ↥𝒜) (eV : C.VertexIndex ≃ ↥(vertices 𝒜)),
      ∀ (v : C.VertexIndex) (a : Fin (n + 1)), C.MemVertex v a ↔ (eV v).val ∈ (eL a).val := by
  obtain ⟨L₀, hL₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : 𝒜.ncard ≠ 0)
  obtain ⟨R⟩ := exists_antipodalCrosscutRealization_at hfin harr hcard hnp L₀ hL₀
  exact ⟨𝒜.ncard - 1, R.C, R.eL, R.eV, R.hinc⟩

private theorem exists_antipodalCrosscut_coordinateTriangleArrangement :
    ∃ (n : ℕ) (C : AntipodalCrosscut n)
      (eL : Fin (n + 1) ≃ ↥coordinateTriangleArrangement)
      (eV : C.VertexIndex ≃ ↥(vertices coordinateTriangleArrangement)),
      ∀ (v : C.VertexIndex) (a : Fin (n + 1)), C.MemVertex v a ↔ (eV v).val ∈ (eL a).val :=
  exists_antipodalCrosscut_of_isTopologicalLineArrangement
    finite_coordinateTriangleArrangement
    isTopologicalLineArrangement_coordinateTriangleArrangement
    (by rw [ncard_coordinateTriangleArrangement]; decide)
    not_isPencil_coordinateTriangleArrangement

end StereographicReduction

end PaperLib.LineArrangement
