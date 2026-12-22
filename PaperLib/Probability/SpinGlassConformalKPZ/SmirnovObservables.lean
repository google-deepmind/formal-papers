module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovColorSwitch

/-!
# Smirnov's Three Observables, Discrete Contour Integrals, and Uniform One-Arm Bounds

This module builds the discrete analytic engine from Smirnov's color-switching identity
`critProb_sepEvent_sdiff_eq_rot`:
1. The three cyclic separation probabilities `smirnovHA`, `smirnovHB`, `smirnovHC`, their edge
   midpoints `smirnovHAEdge`, `smirnovHBEdge`, `smirnovHCEdge`, and the discrete holomorphic
   combinations `smirnovGEdge` (`H_A + H_B + H_C`) and `smirnovFEdge`
   (`H_A + ω H_B + ω² H_C`) with exact vertex vanishing `smirnovGEdge_vertex_sum_zero` and
   `smirnovFEdge_vertex_sum_zero`.
2. The four-vertex rectangular tile `tileV a b` and the exact telescoping discrete Green/Morera
   identity `rectTile_contour_sum_eq_zero` on rectangular tile blocks.
3. Uniform polynomial one-arm estimates for edge-midpoint error (`smirnovHAEdge_sub_le`),
   equicontinuity (`abs_smirnovHA_sub_le`), side vanishing (`smirnovHA_le_of_walk_to_arcA`), and
   corner convergence to `1` (`one_sub_smirnovHA_le_of_walk_to_cornerC`).
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Complex Finset MeasureTheory Metric Set Topology

private lemma sqrt3_pos_so : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq_so : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-! ### Section 1: Cyclic Three-Arc Observables and Vertex Vanishing -/

section ObservablesAndVertexSum

/-- First cyclic shift of `(e₀, k₁, k₂)`: `(arcB, arcC, arcA)`. -/
def rot1Edge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ : ℕ) : HexDirEdge :=
  (bdryNext D)^[k₁] e₀

/-- Second cyclic shift of `(e₀, k₁, k₂)`: `(arcC, arcA, arcB)`. -/
def rot2Edge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₂ : ℕ) : HexDirEdge :=
  (bdryNext D)^[k₂] e₀

@[simp] theorem rot1_orbitLen {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (k₁ : ℕ) :
    bdryOrbitLen D (rot1Edge D e₀ k₁) = bdryOrbitLen D e₀ :=
  bdryOrbitLen_shift he₀ k₁

@[simp] theorem rot2_orbitLen {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (k₂ : ℕ) :
    bdryOrbitLen D (rot2Edge D e₀ k₂) = bdryOrbitLen D e₀ :=
  bdryOrbitLen_shift he₀ k₂

theorem rot1_rot1_params {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    (bdryNext D)^[k₂ - k₁] (rot1Edge D e₀ k₁) = rot2Edge D e₀ k₂ ∧
    bdryOrbitLen D e₀ - k₁ - (k₂ - k₁) = bdryOrbitLen D e₀ - k₂ ∧
    bdryOrbitLen D (rot1Edge D e₀ k₁) - (k₂ - k₁) = bdryOrbitLen D e₀ - k₂ + k₁ := by
  have h12 := hc.k1_lt_k2
  have h2N := hc.k2_lt_N
  have hN := rot1_orbitLen he₀ k₁
  refine ⟨?_, by omega, by rw [hN]; omega⟩
  unfold rot1Edge rot2Edge
  rw [← Function.iterate_add_apply, show k₂ - k₁ + k₁ = k₂ by omega]

theorem rot1_corners {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    IsThreeArcCorners D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) :=
  hc.rot he₀

theorem rot2_corners {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    IsThreeArcCorners D (rot2Edge D e₀ k₂) (bdryOrbitLen D e₀ - k₂)
      (bdryOrbitLen D e₀ - k₂ + k₁) := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  have hc2 := (rot1_corners he₀ hc).rot he₁
  obtain ⟨hE, hA, hB⟩ := rot1_rot1_params he₀ hc
  rwa [hE, hA, hB] at hc2

theorem bdryArc_rot1_A {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    bdryArc D (rot1Edge D e₀ k₁) 0 (k₂ - k₁) = bdryArc D e₀ k₁ k₂ :=
  bdryArc_rot_A he₀ hc

theorem bdryArc_rot1_B {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    bdryArc D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) =
      bdryArc D e₀ k₂ (bdryOrbitLen D e₀) :=
  bdryArc_rot_B he₀ hc

theorem bdryArc_rot1_C {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    bdryArc D (rot1Edge D e₀ k₁) (bdryOrbitLen D e₀ - k₁) (bdryOrbitLen D (rot1Edge D e₀ k₁)) =
      bdryArc D e₀ 0 k₁ :=
  bdryArc_rot_C he₀ hc

theorem rot2_rot1_params {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    (bdryNext D)^[bdryOrbitLen D e₀ - k₂] (rot2Edge D e₀ k₂) = e₀ ∧
    (bdryOrbitLen D e₀ - k₂ + k₁) - (bdryOrbitLen D e₀ - k₂) = k₁ ∧
    bdryOrbitLen D (rot2Edge D e₀ k₂) - (bdryOrbitLen D e₀ - k₂) = k₂ := by
  have h2N := hc.k2_lt_N
  have hN := rot2_orbitLen he₀ k₂
  refine ⟨?_, by omega, by rw [hN]; omega⟩
  unfold rot2Edge
  rw [← Function.iterate_add_apply, show bdryOrbitLen D e₀ - k₂ + k₂ = bdryOrbitLen D e₀ by omega]
  exact (bdryOrbitLen_spec he₀).2.1

/-- Smirnov separation observable `H_A(z) = P(E_A(z))`. -/
def smirnovHA (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) : ℝ :=
  critProb (sepEvent D e₀ k₁ k₂ z)

/-- Smirnov separation observable `H_B(z) = P(E_B(z))` (one cyclic shift). -/
def smirnovHB (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) : ℝ :=
  critProb (sepEvent D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z)

/-- Smirnov separation observable `H_C(z) = P(E_C(z))` (two cyclic shifts). -/
def smirnovHC (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) : ℝ :=
  critProb (sepEvent D (rot2Edge D e₀ k₂) (bdryOrbitLen D e₀ - k₂)
    (bdryOrbitLen D e₀ - k₂ + k₁) z)

/-- Symmetric edge-midpoint observable `H̃_A(z, w) = P(E_A(z) ∪ E_A(w))`. -/
def smirnovHAEdge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ)
    (z w : HexVertex) : ℝ :=
  critProb (sepEvent D e₀ k₁ k₂ z ∪ sepEvent D e₀ k₁ k₂ w)

/-- Symmetric edge-midpoint observable `H̃_B(z, w) = P(E_B(z) ∪ E_B(w))`. -/
def smirnovHBEdge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ)
    (z w : HexVertex) : ℝ :=
  critProb (sepEvent D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z ∪
    sepEvent D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) w)

/-- Symmetric edge-midpoint observable `H̃_C(z, w) = P(E_C(z) ∪ E_C(w))`. -/
def smirnovHCEdge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ)
    (z w : HexVertex) : ℝ :=
  critProb (sepEvent D (rot2Edge D e₀ k₂) (bdryOrbitLen D e₀ - k₂)
      (bdryOrbitLen D e₀ - k₂ + k₁) z ∪
    sepEvent D (rot2Edge D e₀ k₂) (bdryOrbitLen D e₀ - k₂)
      (bdryOrbitLen D e₀ - k₂ + k₁) w)

theorem smirnovHC_eq_smirnovHB_rot1 {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) (z : HexVertex) :
    smirnovHC D e₀ k₁ k₂ z =
      smirnovHB D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z := by
  obtain ⟨hE, hA, hB⟩ := rot1_rot1_params he₀ hc
  unfold smirnovHC smirnovHB
  dsimp only [rot1Edge]
  have hE' : (bdryNext D)^[k₂ - k₁] ((bdryNext D)^[k₁] e₀) = rot2Edge D e₀ k₂ := hE
  have hB' : bdryOrbitLen D ((bdryNext D)^[k₁] e₀) - (k₂ - k₁) = bdryOrbitLen D e₀ - k₂ + k₁ := hB
  rw [hE', hA, hB']

theorem smirnovHCEdge_eq_smirnovHBEdge_rot1 {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂)
    (z w : HexVertex) :
    smirnovHCEdge D e₀ k₁ k₂ z w =
      smirnovHBEdge D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z w := by
  obtain ⟨hE, hA, hB⟩ := rot1_rot1_params he₀ hc
  unfold smirnovHCEdge smirnovHBEdge
  dsimp only [rot1Edge]
  have hE' : (bdryNext D)^[k₂ - k₁] ((bdryNext D)^[k₁] e₀) = rot2Edge D e₀ k₂ := hE
  have hB' : bdryOrbitLen D ((bdryNext D)^[k₁] e₀) - (k₂ - k₁) = bdryOrbitLen D e₀ - k₂ + k₁ := hB
  rw [hE', hA, hB']

/-- Smirnov sum observable `G(z) = H_A(z) + H_B(z) + H_C(z)` (real-valued in `ℂ`). -/
def smirnovG (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) : ℂ :=
  (smirnovHA D e₀ k₁ k₂ z : ℂ) + (smirnovHB D e₀ k₁ k₂ z : ℂ) + (smirnovHC D e₀ k₁ k₂ z : ℂ)

/-- Smirnov holomorphic observable `F(z) = H_A(z) + ω H_B(z) + ω² H_C(z)`. -/
def smirnovF (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) : ℂ :=
  (smirnovHA D e₀ k₁ k₂ z : ℂ) + smirnovOmega * (smirnovHB D e₀ k₁ k₂ z : ℂ) +
    smirnovOmega ^ 2 * (smirnovHC D e₀ k₁ k₂ z : ℂ)

/-- Symmetric edge-midpoint version of `smirnovG`. -/
def smirnovGEdge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z w : HexVertex) : ℂ :=
  (smirnovHAEdge D e₀ k₁ k₂ z w : ℂ) + (smirnovHBEdge D e₀ k₁ k₂ z w : ℂ) +
    (smirnovHCEdge D e₀ k₁ k₂ z w : ℂ)

/-- Symmetric edge-midpoint version of `smirnovF`. -/
def smirnovFEdge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z w : HexVertex) : ℂ :=
  (smirnovHAEdge D e₀ k₁ k₂ z w : ℂ) + smirnovOmega * (smirnovHBEdge D e₀ k₁ k₂ z w : ℂ) +
    smirnovOmega ^ 2 * (smirnovHCEdge D e₀ k₁ k₂ z w : ℂ)

theorem smirnovHA_nonneg (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) :
    0 ≤ smirnovHA D e₀ k₁ k₂ z := critProb_nonneg _

theorem smirnovHA_le_one (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) :
    smirnovHA D e₀ k₁ k₂ z ≤ 1 := critProb_le_one _

theorem smirnovHB_nonneg (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) :
    0 ≤ smirnovHB D e₀ k₁ k₂ z := critProb_nonneg _

theorem smirnovHB_le_one (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) :
    smirnovHB D e₀ k₁ k₂ z ≤ 1 := critProb_le_one _

theorem smirnovHC_nonneg (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) :
    0 ≤ smirnovHC D e₀ k₁ k₂ z := critProb_nonneg _

theorem smirnovHC_le_one (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) :
    smirnovHC D e₀ k₁ k₂ z ≤ 1 := critProb_le_one _

theorem smirnovGEdge_symm (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ)
    (z w : HexVertex) :
    smirnovGEdge D e₀ k₁ k₂ z w = smirnovGEdge D e₀ k₁ k₂ w z := by
  simp only [smirnovGEdge, smirnovHAEdge, smirnovHBEdge, smirnovHCEdge, Set.union_comm]

theorem smirnovFEdge_symm (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ)
    (z w : HexVertex) :
    smirnovFEdge D e₀ k₁ k₂ z w = smirnovFEdge D e₀ k₁ k₂ w z := by
  simp only [smirnovFEdge, smirnovHAEdge, smirnovHBEdge, smirnovHCEdge, Set.union_comm]

private lemma critProb_union_sub_left {E F : Set ((ℤ × ℤ) → Bool)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    critProb (E ∪ F) - critProb E = critProb (F \ E) := by
  have hunion : E ∪ F = E ∪ (F \ E) := Set.union_sdiff_self.symm
  have hdisj : Disjoint E (F \ E) := disjoint_sdiff_self_right
  have hadd : critProb (E ∪ (F \ E)) = critProb E + critProb (F \ E) :=
    measureReal_union hdisj (hF.diff hE)
  rw [hunion, hadd]; ring

theorem smirnovHAEdge_sub_eq_sdiff (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ)
    (z w : HexVertex) :
    smirnovHAEdge D e₀ k₁ k₂ z w - smirnovHA D e₀ k₁ k₂ z =
      critProb (sepEvent D e₀ k₁ k₂ w \ sepEvent D e₀ k₁ k₂ z) :=
  critProb_union_sub_left
    (measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D e₀ k₁ k₂ z))
    (measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D e₀ k₁ k₂ w))

theorem smirnovHBEdge_sub_eq_sdiff (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ)
    (z w : HexVertex) :
    smirnovHBEdge D e₀ k₁ k₂ z w - smirnovHB D e₀ k₁ k₂ z =
      critProb (sepEvent D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) w \
        sepEvent D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z) :=
  critProb_union_sub_left
    (measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D _ _ _ z))
    (measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D _ _ _ w))

theorem smirnovHCEdge_sub_eq_sdiff (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ)
    (z w : HexVertex) :
    smirnovHCEdge D e₀ k₁ k₂ z w - smirnovHC D e₀ k₁ k₂ z =
      critProb (sepEvent D (rot2Edge D e₀ k₂) (bdryOrbitLen D e₀ - k₂)
          (bdryOrbitLen D e₀ - k₂ + k₁) w \
        sepEvent D (rot2Edge D e₀ k₂) (bdryOrbitLen D e₀ - k₂)
          (bdryOrbitLen D e₀ - k₂ + k₁) z) :=
  critProb_union_sub_left
    (measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D _ _ _ z))
    (measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D _ _ _ w))

private lemma smirnov_linear_vertex_sum_zero {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z)
    {cA cB cC : ℂ} (hcoeff : cA + cB * smirnovOmega + cC * smirnovOmega ^ 2 = 0) :
    ∑ j : Fin 3,
      (cA * (smirnovHAEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) +
       cB * (smirnovHBEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) +
       cC * (smirnovHCEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ)) *
        (hexEmbed (hexNeighbor z j) - hexEmbed z) = 0 := by
  let v : Fin 3 → ℂ := fun j ↦ hexEmbed (hexNeighbor z j) - hexEmbed z
  let pA : Fin 3 → ℝ := fun j ↦
    critProb (sepEvent D e₀ k₁ k₂ (hexNeighbor z j) \ sepEvent D e₀ k₁ k₂ z)
  let pB : Fin 3 → ℝ := fun j ↦
    critProb (sepEvent D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) (hexNeighbor z j) \
      sepEvent D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z)
  let pC : Fin 3 → ℝ := fun j ↦
    critProb (sepEvent D (rot2Edge D e₀ k₂) (bdryOrbitLen D e₀ - k₂)
        (bdryOrbitLen D e₀ - k₂ + k₁) (hexNeighbor z j) \
      sepEvent D (rot2Edge D e₀ k₂) (bdryOrbitLen D e₀ - k₂)
        (bdryOrbitLen D e₀ - k₂ + k₁) z)
  have hAB : ∀ j : Fin 3, pB (j + 1) = pA j := fun j ↦
    (critProb_sepEvent_sdiff_eq_rot hD he₀ hc hz j).symm
  have hBC : ∀ j : Fin 3, pC (j + 1) = pB j := by
    intro j
    have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
    have hrot := critProb_sepEvent_sdiff_eq_rot hD he₁ (rot1_corners he₀ hc) hz j
    obtain ⟨hE, hA, hB⟩ := rot1_rot1_params he₀ hc
    dsimp only [pB, pC]
    rw [hrot, hE, hA, hB]
  have hsplit : ∀ j : Fin 3,
      (cA * (smirnovHAEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) +
       cB * (smirnovHBEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) +
       cC * (smirnovHCEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ)) * v j =
      (cA * (pA j : ℂ) + cB * (pB j : ℂ) + cC * (pC j : ℂ)) * v j +
      (cA * (smirnovHA D e₀ k₁ k₂ z : ℂ) + cB * (smirnovHB D e₀ k₁ k₂ z : ℂ) +
       cC * (smirnovHC D e₀ k₁ k₂ z : ℂ)) * v j := by
    intro j
    have hA' : (smirnovHAEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) =
        (pA j : ℂ) + (smirnovHA D e₀ k₁ k₂ z : ℂ) := by
      have := smirnovHAEdge_sub_eq_sdiff D e₀ k₁ k₂ z (hexNeighbor z j)
      exact_mod_cast (show smirnovHAEdge D e₀ k₁ k₂ z (hexNeighbor z j) =
        pA j + smirnovHA D e₀ k₁ k₂ z by linarith)
    have hB' : (smirnovHBEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) =
        (pB j : ℂ) + (smirnovHB D e₀ k₁ k₂ z : ℂ) := by
      have := smirnovHBEdge_sub_eq_sdiff D e₀ k₁ k₂ z (hexNeighbor z j)
      exact_mod_cast (show smirnovHBEdge D e₀ k₁ k₂ z (hexNeighbor z j) =
        pB j + smirnovHB D e₀ k₁ k₂ z by linarith)
    have hC' : (smirnovHCEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) =
        (pC j : ℂ) + (smirnovHC D e₀ k₁ k₂ z : ℂ) := by
      have := smirnovHCEdge_sub_eq_sdiff D e₀ k₁ k₂ z (hexNeighbor z j)
      exact_mod_cast (show smirnovHCEdge D e₀ k₁ k₂ z (hexNeighbor z j) =
        pC j + smirnovHC D e₀ k₁ k₂ z by linarith)
    rw [hA', hB', hC']; ring
  have hsum_eq : ∑ j : Fin 3,
      (cA * (smirnovHAEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) +
       cB * (smirnovHBEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ) +
       cC * (smirnovHCEdge D e₀ k₁ k₂ z (hexNeighbor z j) : ℂ)) * v j =
      ∑ j : Fin 3, ((cA * (pA j : ℂ) + cB * (pB j : ℂ) + cC * (pC j : ℂ)) * v j +
        (cA * (smirnovHA D e₀ k₁ k₂ z : ℂ) + cB * (smirnovHB D e₀ k₁ k₂ z : ℂ) +
         cC * (smirnovHC D e₀ k₁ k₂ z : ℂ)) * v j) :=
    Finset.sum_congr rfl fun j _ ↦ hsplit j
  change ∑ j : Fin 3, _ * v j = 0
  rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hconst : ∑ j : Fin 3, v j = 0 := sum_hexEmbed_neighbor_sub z
  rw [hconst, mul_zero, add_zero]
  have hsumB : ∑ j : Fin 3, (pB j : ℂ) * v j =
      smirnovOmega * ∑ j : Fin 3, (pA j : ℂ) * v j := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun j : Fin 3 ↦ (pB j : ℂ) * v j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (pB (j + 1) : ℂ) * v (j + 1) = smirnovOmega * ((pA j : ℂ) * v j)
    rw [hAB j, show v (j + 1) = smirnovOmega * v j from hexEmbed_neighbor_rotate z j]
    ring
  have hsumC : ∑ j : Fin 3, (pC j : ℂ) * v j =
      smirnovOmega ^ 2 * ∑ j : Fin 3, (pA j : ℂ) * v j := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun j : Fin 3 ↦ (pC j : ℂ) * v j)]
    have hstep : ∑ j : Fin 3, (pC (j + 1) : ℂ) * v (j + 1) =
        smirnovOmega * ∑ j : Fin 3, (pB j : ℂ) * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hBC j, show v (j + 1) = smirnovOmega * v j from hexEmbed_neighbor_rotate z j]
      ring
    change ∑ j : Fin 3, (pC (j + 1) : ℂ) * v (j + 1) = _
    rw [hstep, hsumB, sq, mul_assoc]
  have hexpand : ∑ j : Fin 3, (cA * (pA j : ℂ) + cB * (pB j : ℂ) + cC * (pC j : ℂ)) * v j =
      cA * (∑ j : Fin 3, (pA j : ℂ) * v j) + cB * (∑ j : Fin 3, (pB j : ℂ) * v j) +
      cC * (∑ j : Fin 3, (pC j : ℂ) * v j) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand, hsumB, hsumC]
  linear_combination (∑ j : Fin 3, (pA j : ℂ) * v j) * hcoeff

/-- **Discrete Cauchy-Riemann equation for `G = H_A + H_B + H_C`** at every interior vertex. -/
theorem smirnovGEdge_vertex_sum_zero {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z) :
    ∑ j : Fin 3, smirnovGEdge D e₀ k₁ k₂ z (hexNeighbor z j) *
      (hexEmbed (hexNeighbor z j) - hexEmbed z) = 0 := by
  have h := smirnov_linear_vertex_sum_zero hD he₀ hc hz (cA := 1) (cB := 1) (cC := 1)
    (by simp [one_add_smirnovOmega_add_sq])
  simpa [smirnovGEdge] using h

/-- **Discrete Cauchy-Riemann equation for `F = H_A + ω H_B + ω² H_C`** at every interior vertex. -/
theorem smirnovFEdge_vertex_sum_zero {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z) :
    ∑ j : Fin 3, smirnovFEdge D e₀ k₁ k₂ z (hexNeighbor z j) *
      (hexEmbed (hexNeighbor z j) - hexEmbed z) = 0 := by
  have hcoeff :
      (1 : ℂ) + smirnovOmega * smirnovOmega + smirnovOmega ^ 2 * smirnovOmega ^ 2 = 0 := by
    have h3 : smirnovOmega ^ 3 = 1 := smirnovOmega_cube
    have hsum : 1 + smirnovOmega + smirnovOmega ^ 2 = 0 := one_add_smirnovOmega_add_sq
    linear_combination hsum + smirnovOmega * h3
  have h := smirnov_linear_vertex_sum_zero hD he₀ hc hz
    (cA := 1) (cB := smirnovOmega) (cC := smirnovOmega ^ 2) hcoeff
  simpa [smirnovFEdge] using h

/-- Exact crossing-event evaluation of `smirnovHB` along `arcC`. -/
theorem smirnovHB_on_arcC_eq_walkEvent {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {k : ℕ} (hk2 : k₂ ≤ k) (hkN : k ≤ bdryOrbitLen D e₀) :
    smirnovHB D e₀ k₁ k₂ ((bdryNext D)^[k] e₀).1 =
      critProb (walkEvent D (edgeFaces (bdryArc D e₀ k₂ k))
        (edgeFaces (bdryArc D e₀ 0 k₁)) true) := by
  unfold smirnovHB rot1Edge
  rw [sepEvent_rot_on_arcC_eq_walkEvent hD he₀ hc hk2 hkN]

end ObservablesAndVertexSum

/-! ### Section 2: Four-Vertex Rectangular Tile and Discrete Contour Integration -/

section RectangularTiles

/-- The 4 dual hexagonal vertices forming the `(a, b)` rectangular fundamental tile, with periods
`+1` in `a` and `+i √3` in `b`. -/
def tileV (a b : ℤ) : Fin 4 → HexVertex
  | ⟨0, _⟩ => ((a + b, 2 * b), false)
  | ⟨1, _⟩ => ((a + b, 2 * b), true)
  | ⟨2, _⟩ => ((a + b + 1, 2 * b + 1), false)
  | ⟨3, _⟩ => ((a + b, 2 * b + 1), true)

@[simp] theorem hexEmbed_tileV_zero (a b : ℤ) :
    hexEmbed (tileV a b 0) = ⟨(a : ℝ), (b : ℝ) * Real.sqrt 3 + 1 / Real.sqrt 3⟩ := by
  apply Complex.ext
  · simp [tileV]
  · simp [tileV]; ring

@[simp] theorem hexEmbed_tileV_one (a b : ℤ) :
    hexEmbed (tileV a b 1) =
      ⟨(a : ℝ) + 1 / 2, (b : ℝ) * Real.sqrt 3 + 1 / (2 * Real.sqrt 3)⟩ := by
  apply Complex.ext
  · simp [tileV]
  · simp [tileV]; ring

@[simp] theorem hexEmbed_tileV_two (a b : ℤ) :
    hexEmbed (tileV a b 2) =
      ⟨(a : ℝ) + 1 / 2, (b : ℝ) * Real.sqrt 3 + Real.sqrt 3 / 2 + 1 / Real.sqrt 3⟩ := by
  apply Complex.ext
  · simp [tileV]; ring
  · simp [tileV]; ring

@[simp] theorem hexEmbed_tileV_three (a b : ℤ) :
    hexEmbed (tileV a b 3) =
      ⟨(a : ℝ), (b : ℝ) * Real.sqrt 3 + Real.sqrt 3 / 2 + 1 / (2 * Real.sqrt 3)⟩ := by
  apply Complex.ext
  · simp [tileV]; ring
  · simp [tileV]; ring

/-- Right-edge discrete flux of a symmetric edge function `g` leaving tile `(a, b)`. -/
def tileRightFlux (g : HexVertex → HexVertex → ℂ) (a b : ℤ) : ℂ :=
  g (tileV a b 1) (tileV (a + 1) b 0) * (⟨(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩ : ℂ) +
  g (tileV a b 2) (tileV (a + 1) b 3) * (⟨(1 : ℝ) / 2, -(1 / (2 * Real.sqrt 3))⟩ : ℂ)

/-- Top-edge discrete flux of a symmetric edge function `g` leaving tile `(a, b)`. -/
def tileTopFlux (g : HexVertex → HexVertex → ℂ) (a b : ℤ) : ℂ :=
  g (tileV a b 2) (tileV a (b + 1) 1) * (⟨0, 1 / Real.sqrt 3⟩ : ℂ)

private lemma tileV_neighbors (a b : ℤ) :
    hexNeighbor (tileV a b 0) 0 = tileV a b 1 ∧
    hexNeighbor (tileV a b 0) 1 = tileV a b 3 ∧
    hexNeighbor (tileV a b 0) 2 = tileV (a - 1) b 1 ∧
    hexNeighbor (tileV a b 1) 0 = tileV (a + 1) b 0 ∧
    hexNeighbor (tileV a b 1) 1 = tileV a b 0 ∧
    hexNeighbor (tileV a b 1) 2 = tileV a (b - 1) 2 ∧
    hexNeighbor (tileV a b 2) 0 = tileV (a + 1) b 3 ∧
    hexNeighbor (tileV a b 2) 1 = tileV a (b + 1) 1 ∧
    hexNeighbor (tileV a b 2) 2 = tileV a b 3 ∧
    hexNeighbor (tileV a b 3) 0 = tileV a b 2 ∧
    hexNeighbor (tileV a b 3) 1 = tileV (a - 1) b 2 ∧
    hexNeighbor (tileV a b 3) 2 = tileV a b 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tileV, Prod.ext_iff] <;> omega

/-- Exact single-tile telescoping identity for any symmetric edge function `g` satisfying the
local discrete Cauchy-Riemann equation at all 4 vertices of `tileV a b`. -/
theorem tile_telescoping {g : HexVertex → HexVertex → ℂ}
    (hsymm : ∀ u v, g u v = g v u) (a b : ℤ)
    (hzero : ∀ k : Fin 4, ∑ j : Fin 3, g (tileV a b k) (hexNeighbor (tileV a b k) j) *
      (hexEmbed (hexNeighbor (tileV a b k) j) - hexEmbed (tileV a b k)) = 0) :
    (tileRightFlux g a b - tileRightFlux g (a - 1) b) +
      (tileTopFlux g a b - tileTopFlux g a (b - 1)) = 0 := by
  obtain ⟨hn00, hn01, hn02, hn10, hn11, hn12, hn20, hn21, hn22, hn30, hn31, hn32⟩ :=
    tileV_neighbors a b
  have hv0 := hzero 0
  have hv1 := hzero 1
  have hv2 := hzero 2
  have hv3 := hzero 3
  rw [Fin.sum_univ_three] at hv0 hv1 hv2 hv3
  obtain ⟨hf0, hf1, hf2⟩ := hexEmbed_neighbor_sub_false (a + b, 2 * b)
  obtain ⟨ht0, ht1, ht2⟩ := hexEmbed_neighbor_sub_true (a + b, 2 * b)
  obtain ⟨hf20, hf21, hf22⟩ := hexEmbed_neighbor_sub_false (a + b + 1, 2 * b + 1)
  obtain ⟨ht30, ht31, ht32⟩ := hexEmbed_neighbor_sub_true (a + b, 2 * b + 1)
  change g (tileV a b 0) (hexNeighbor (tileV a b 0) 0) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b), false) 0) - hexEmbed ((a + b, 2 * b), false)) +
    g (tileV a b 0) (hexNeighbor (tileV a b 0) 1) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b), false) 1) - hexEmbed ((a + b, 2 * b), false)) +
    g (tileV a b 0) (hexNeighbor (tileV a b 0) 2) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b), false) 2) -
        hexEmbed ((a + b, 2 * b), false)) = 0 at hv0
  change g (tileV a b 1) (hexNeighbor (tileV a b 1) 0) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b), true) 0) - hexEmbed ((a + b, 2 * b), true)) +
    g (tileV a b 1) (hexNeighbor (tileV a b 1) 1) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b), true) 1) - hexEmbed ((a + b, 2 * b), true)) +
    g (tileV a b 1) (hexNeighbor (tileV a b 1) 2) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b), true) 2) - hexEmbed ((a + b, 2 * b), true)) = 0 at hv1
  change g (tileV a b 2) (hexNeighbor (tileV a b 2) 0) *
      (hexEmbed (hexNeighbor ((a + b + 1, 2 * b + 1), false) 0) -
        hexEmbed ((a + b + 1, 2 * b + 1), false)) +
    g (tileV a b 2) (hexNeighbor (tileV a b 2) 1) *
      (hexEmbed (hexNeighbor ((a + b + 1, 2 * b + 1), false) 1) -
        hexEmbed ((a + b + 1, 2 * b + 1), false)) +
    g (tileV a b 2) (hexNeighbor (tileV a b 2) 2) *
      (hexEmbed (hexNeighbor ((a + b + 1, 2 * b + 1), false) 2) -
        hexEmbed ((a + b + 1, 2 * b + 1), false)) = 0 at hv2
  change g (tileV a b 3) (hexNeighbor (tileV a b 3) 0) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b + 1), true) 0) -
        hexEmbed ((a + b, 2 * b + 1), true)) +
    g (tileV a b 3) (hexNeighbor (tileV a b 3) 1) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b + 1), true) 1) -
        hexEmbed ((a + b, 2 * b + 1), true)) +
    g (tileV a b 3) (hexNeighbor (tileV a b 3) 2) *
      (hexEmbed (hexNeighbor ((a + b, 2 * b + 1), true) 2) -
        hexEmbed ((a + b, 2 * b + 1), true)) = 0 at hv3
  rw [hn00, hn01, hn02, hf0, hf1, hf2] at hv0
  rw [hn10, hn11, hn12, ht0, ht1, ht2] at hv1
  rw [hn20, hn21, hn22, hf20, hf21, hf22] at hv2
  rw [hn30, hn31, hn32, ht30, ht31, ht32] at hv3
  have hs01 := hsymm (tileV a b 1) (tileV a b 0)
  have hs03 := hsymm (tileV a b 3) (tileV a b 0)
  have hs23 := hsymm (tileV a b 3) (tileV a b 2)
  have hsL1 := hsymm (tileV a b 0) (tileV (a - 1) b 1)
  have hsL2 := hsymm (tileV a b 3) (tileV (a - 1) b 2)
  have hsB := hsymm (tileV a b 1) (tileV a (b - 1) 2)
  have hneg1 : (⟨-(1 : ℝ) / 2, -(1 / (2 * Real.sqrt 3))⟩ : ℂ) =
      -(⟨(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩ : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hneg2 : (⟨-(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩ : ℂ) =
      -(⟨(1 : ℝ) / 2, -(1 / (2 * Real.sqrt 3))⟩ : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hneg3 : (⟨(0 : ℝ), -(1 / Real.sqrt 3)⟩ : ℂ) = -(⟨(0 : ℝ), 1 / Real.sqrt 3⟩ : ℂ) := by
    apply Complex.ext <;> simp
  have ha1 : a - 1 + 1 = a := by ring
  have hb1 : b - 1 + 1 = b := by ring
  unfold tileRightFlux tileTopFlux
  rw [ha1, hb1]
  rw [hs01, hsB, hneg2, hneg3] at hv1
  rw [hs03, hs23, hsL2, hneg2, hneg3] at hv3
  rw [hsL1, hneg1] at hv0
  rw [hneg1] at hv2
  linear_combination hv0 + hv1 + hv2 + hv3

private lemma sum_Ico_int_sub_pred {f : ℤ → ℂ} {m n : ℤ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f k - f (k - 1)) = f (n - 1) - f (m - 1) := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ico m (m + ↑(d + 1)) = insert (m + ↑d) (Finset.Ico m (m + ↑d)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnot : m + (d : ℤ) ∉ Finset.Ico m (m + ↑d) := by simp
    rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
    have h1 : m + ↑(d + 1) - 1 = m + (d : ℤ) := by push_cast; ring
    rw [h1]; ring

/-- **Discrete Rectangular Contour Identity**: summing `tile_telescoping` over a rectangular block
`[a₀, a₁) × [b₀, b₁)` collapses identically to the 4 boundary sums. -/
theorem rectTile_contour_sum_eq_zero {g : HexVertex → HexVertex → ℂ}
    (hsymm : ∀ u v, g u v = g v u) {a₀ a₁ b₀ b₁ : ℤ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hzero : ∀ a ∈ Finset.Ico a₀ a₁, ∀ b ∈ Finset.Ico b₀ b₁, ∀ k : Fin 4,
      ∑ j : Fin 3, g (tileV a b k) (hexNeighbor (tileV a b k) j) *
        (hexEmbed (hexNeighbor (tileV a b k) j) - hexEmbed (tileV a b k)) = 0) :
    (∑ b ∈ Finset.Ico b₀ b₁, (tileRightFlux g (a₁ - 1) b - tileRightFlux g (a₀ - 1) b)) +
    (∑ a ∈ Finset.Ico a₀ a₁, (tileTopFlux g a (b₁ - 1) - tileTopFlux g a (b₀ - 1))) = 0 := by
  have hsum0 : ∑ a ∈ Finset.Ico a₀ a₁, ∑ b ∈ Finset.Ico b₀ b₁,
      ((tileRightFlux g a b - tileRightFlux g (a - 1) b) +
       (tileTopFlux g a b - tileTopFlux g a (b - 1))) = 0 := by
    refine Finset.sum_eq_zero fun a ha_m ↦ Finset.sum_eq_zero fun b hb_m ↦ ?_
    exact tile_telescoping hsymm a b (hzero a ha_m b hb_m)
  have hsplit : ∑ a ∈ Finset.Ico a₀ a₁, ∑ b ∈ Finset.Ico b₀ b₁,
      ((tileRightFlux g a b - tileRightFlux g (a - 1) b) +
       (tileTopFlux g a b - tileTopFlux g a (b - 1))) =
      (∑ b ∈ Finset.Ico b₀ b₁, ∑ a ∈ Finset.Ico a₀ a₁,
        (tileRightFlux g a b - tileRightFlux g (a - 1) b)) +
      (∑ a ∈ Finset.Ico a₀ a₁, ∑ b ∈ Finset.Ico b₀ b₁,
        (tileTopFlux g a b - tileTopFlux g a (b - 1))) := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  rw [hsplit] at hsum0
  have hR : ∀ b, ∑ a ∈ Finset.Ico a₀ a₁, (tileRightFlux g a b - tileRightFlux g (a - 1) b) =
      tileRightFlux g (a₁ - 1) b - tileRightFlux g (a₀ - 1) b := fun b ↦
    sum_Ico_int_sub_pred (f := fun a ↦ tileRightFlux g a b) ha
  have hT : ∀ a, ∑ b ∈ Finset.Ico b₀ b₁, (tileTopFlux g a b - tileTopFlux g a (b - 1)) =
      tileTopFlux g a (b₁ - 1) - tileTopFlux g a (b₀ - 1) := fun a ↦
    sum_Ico_int_sub_pred (f := fun b ↦ tileTopFlux g a b) hb
  simp_rw [hR, hT] at hsum0
  exact hsum0

end RectangularTiles

/-! ### Section 3: Uniform One-Arm Estimates for Equicontinuity and Boundary Values -/

section OneArmEstimates

/-- If a primal walk `γ` in `D` connects a face of `z₁` to a face of `z₂` and `z₁, z₂` lie on
opposite sides of a dual-cut `(w, ea, eb)`, then `γ` must intersect `w`. -/
theorem exists_mem_support_of_dualSep_ne {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ ea eb : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    (hea : ea ∈ bdryEdges D) (heb : eb ∈ bdryEdges D) (hne : ea ≠ eb)
    {w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb)}
    (hw : w.IsPath) (hwD : ∀ f ∈ w.support, f ∈ D)
    {z₁ z₂ : HexVertex} {j₁ j₂ : Fin 3}
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z₁ j₁) (hexFace z₂ j₂))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    (hdiff : ¬ (DualSep D e₀ w ea eb z₁ ↔ DualSep D e₀ w ea eb z₂)) :
    ∃ f ∈ γ.support, f ∈ w.support := by
  by_contra hdisj
  push Not at hdisj
  obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea heb hne hw hwD
  have hz₁ : z₁ ∈ domVerts D := mem_domVerts_iff.mpr ⟨j₁, hγD _ γ.start_mem_support⟩
  have hz₂ : z₂ ∈ domVerts D := mem_domVerts_iff.mpr ⟨j₂, hγD _ γ.end_mem_support⟩
  obtain ⟨i₁, hi₁⟩ := exists_faceEdge_of_hexLeft (e := (z₁, j₁)) (by rw [hexLeft_def])
  obtain ⟨i₂, hi₂⟩ := exists_faceEdge_of_hexLeft (e := (z₂, j₂)) (by rw [hexLeft_def])
  have hconst := dualCutPotential_const_on_disjoint_walk hea heb hψ γ hγD hdisj i₁ i₂
  have h1 : (faceEdge (hexFace z₁ j₁) i₁).1 = z₁ := by rw [hi₁]
  have h2 : (faceEdge (hexFace z₂ j₂) i₂).1 = z₂ := by rw [hi₂]
  rw [h1, h2] at hconst
  apply hdiff
  rw [dualSep_iff_potential_eq_one hD he₀ hea heb hne hw hwD hψ0 hψ hz₁,
    dualSep_iff_potential_eq_one hD he₀ hea heb hne hw hwD hψ0 hψ hz₂, hconst]

/-- **Difference-event inclusion in Euclidean one-arm event**: if `z₁, z₂` are linked by a primal
walk `γ` in `D` inside `closedBall c r` and either `arcB` or `arcC` lies outside `ball c R`, then
`E_A(z₁) \ E_A(z₂) ⊆ euclideanArmEvent δ c r R true`. -/
theorem sepEvent_sdiff_subset_euclideanArmEvent {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    {z₁ z₂ : HexVertex} {j₁ j₂ : Fin 3}
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z₁ j₁) (hexFace z₂ j₂))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} {c : ℂ} {r R : ℝ}
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfar : (∀ e ∈ bdryArc D e₀ k₁ k₂, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
      (∀ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖)) :
    sepEvent D e₀ k₁ k₂ z₁ \ sepEvent D e₀ k₁ k₂ z₂ ⊆ euclideanArmEvent δ c r R true := by
  rintro σ ⟨⟨ea, hea, eb, heb, w, hw, hwσ, hsep₁⟩, hnot₂⟩
  have hsep₂ : ¬ DualSep D e₀ w ea eb z₂ := fun hs₂ ↦
    hnot₂ ⟨ea, hea, eb, heb, w, hw, hwσ, hs₂⟩
  have hdiff : ¬ (DualSep D e₀ w ea eb z₁ ↔ DualSep D e₀ w ea eb z₂) :=
    fun hiff ↦ hsep₂ (hiff.mp hsep₁)
  have hea' := hea; have heb' := heb
  rw [mem_bdryArc_iff] at hea' heb'
  obtain ⟨p, hp1, hp2, rfl⟩ := hea'
  obtain ⟨q, hq1, hq2, rfl⟩ := heb'
  have hpq : p < q := lt_of_lt_of_le hp2 hq1
  have hea_m := bdryNext_iterate_mem he₀ p
  have heb_m := bdryNext_iterate_mem he₀ q
  have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
    have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
  obtain ⟨f, hfγ, hfw⟩ := exists_mem_support_of_dualSep_ne hD he₀ hea_m heb_m hne hw
    (fun x hx ↦ (hwσ x hx).1) γ hγD hdiff
  rcases hfar with hfarB | hfarC
  · refine ⟨f, hexLeft ((bdryNext D)^[p] e₀), hγ_ball f hfγ, hfarB _ hea,
      (w.takeUntil f hfw).reverse, fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact (hwσ x (SimpleGraph.Walk.support_takeUntil_subset_support w hfw hx)).2
  · refine ⟨f, hexLeft ((bdryNext D)^[q] e₀), hγ_ball f hfγ, hfarC _ heb,
      w.dropUntil f hfw, fun x hx ↦ ?_⟩
    exact (hwσ x (SimpleGraph.Walk.support_dropUntil_subset_support w hfw hx)).2

/-- **Uniform equicontinuity estimate for `H_A`**: if `z₁, z₂` are joined by a primal walk `γ` in
`D` inside `closedBall c r` and either `arcB` or `arcC` lies outside `ball c R`, then
`|H_A(z₁) - H_A(z₂)| ≤ armConst * ((r + 4 * δ) / R) ^ armExp`. -/
theorem abs_smirnovHA_sub_le {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    {z₁ z₂ : HexVertex} {j₁ j₂ : Fin 3}
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z₁ j₁) (hexFace z₂ j₂))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfar : (∀ e ∈ bdryArc D e₀ k₁ k₂, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
      (∀ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖)) :
    |smirnovHA D e₀ k₁ k₂ z₁ - smirnovHA D e₀ k₁ k₂ z₂| ≤
      armConst * ((r + 4 * δ) / R) ^ armExp := by
  have h12 : critProb (sepEvent D e₀ k₁ k₂ z₁ \ sepEvent D e₀ k₁ k₂ z₂) ≤
      armConst * ((r + 4 * δ) / R) ^ armExp :=
    (critProb_mono (sepEvent_sdiff_subset_euclideanArmEvent hD he₀ γ hγD hγ_ball hfar)).trans
      (critProb_euclideanArmEvent_le hδ c hr hR true)
  have h21 : critProb (sepEvent D e₀ k₁ k₂ z₂ \ sepEvent D e₀ k₁ k₂ z₁) ≤
      armConst * ((r + 4 * δ) / R) ^ armExp :=
    (critProb_mono (sepEvent_sdiff_subset_euclideanArmEvent hD he₀ γ.reverse
      (fun f hf ↦ hγD f (by simpa [SimpleGraph.Walk.support_reverse] using hf))
      (fun f hf ↦ hγ_ball f (by simpa [SimpleGraph.Walk.support_reverse] using hf)) hfar)).trans
      (critProb_euclideanArmEvent_le hδ c hr hR true)
  have hdiff_eq : smirnovHA D e₀ k₁ k₂ z₁ - smirnovHA D e₀ k₁ k₂ z₂ =
      critProb (sepEvent D e₀ k₁ k₂ z₁ \ sepEvent D e₀ k₁ k₂ z₂) -
      critProb (sepEvent D e₀ k₁ k₂ z₂ \ sepEvent D e₀ k₁ k₂ z₁) := by
    have hA := smirnovHAEdge_sub_eq_sdiff D e₀ k₁ k₂ z₂ z₁
    have hB := smirnovHAEdge_sub_eq_sdiff D e₀ k₁ k₂ z₁ z₂
    have hsym : smirnovHAEdge D e₀ k₁ k₂ z₂ z₁ = smirnovHAEdge D e₀ k₁ k₂ z₁ z₂ := by
      simp only [smirnovHAEdge, Set.union_comm]
    linarith
  rw [hdiff_eq, abs_le]
  constructor <;> linarith [critProb_nonneg (sepEvent D e₀ k₁ k₂ z₁ \ sepEvent D e₀ k₁ k₂ z₂),
    critProb_nonneg (sepEvent D e₀ k₁ k₂ z₂ \ sepEvent D e₀ k₁ k₂ z₁)]

/-- **Edge-midpoint approximation bound for `H_A`**: at an interior vertex `z` whose incident faces
all lie at distance at least `R` from `arcB` or `arcC`, `0 ≤ H̃_A(z, w) - H_A(z) ≤ O((δ / R)^η)`. -/
theorem smirnovHAEdge_sub_le {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    {z : HexVertex} (hz : IsInteriorHexVertex D z) (j : Fin 3)
    {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : 0 < R)
    (hfar : (∀ e ∈ bdryArc D e₀ k₁ k₂,
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖) ∨
      (∀ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖)) :
    0 ≤ smirnovHAEdge D e₀ k₁ k₂ z (hexNeighbor z j) - smirnovHA D e₀ k₁ k₂ z ∧
    smirnovHAEdge D e₀ k₁ k₂ z (hexNeighbor z j) - smirnovHA D e₀ k₁ k₂ z ≤
      armConst * ((5 * δ) / R) ^ armExp := by
  rw [smirnovHAEdge_sub_eq_sdiff]
  refine ⟨critProb_nonneg _, ?_⟩
  have hface_eq : hexFace (hexNeighbor z j) (hexRevIdx z j + 2) = hexFace z j :=
    (hexFace_rev_left_right z j).2
  have hdist : ‖(δ : ℂ) * triangularEmbed (hexFace z j) - (δ : ℂ) * hexEmbed z‖ ≤ δ := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have hm : hexEmbed z ∈ triangularVoronoiCell 1 (hexFace z j) :=
      hexEmbed_mem_voronoi_hexFace z j
    have hd := dist_le_div_sqrt_three_of_mem_triangularVoronoiCell one_pos hm
    rw [Complex.dist_eq, Complex.ofReal_one, one_mul, norm_sub_rev] at hd
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hle1 : 1 / Real.sqrt 3 ≤ 1 := by rw [div_le_one sqrt3_pos_so]; exact hsqrt
    nlinarith
  let γ : SimpleGraph.triangularLatticeGraph.Walk
      (hexFace (hexNeighbor z j) (hexRevIdx z j + 2)) (hexFace z j) :=
    SimpleGraph.Walk.nil.copy hface_eq.symm rfl
  have hγD : ∀ f ∈ γ.support, f ∈ D := fun f hf ↦ by
    have : f = hexFace z j := by simpa [γ] using hf
    rw [this]; exact hz j
  have hγ_ball : ∀ f ∈ γ.support,
      ‖(δ : ℂ) * triangularEmbed f - (δ : ℂ) * hexEmbed z‖ ≤ δ := fun f hf ↦ by
    have : f = hexFace z j := by simpa [γ] using hf
    rw [this]; exact hdist
  have hsub := sepEvent_sdiff_subset_euclideanArmEvent hD he₀ γ hγD hγ_ball hfar
  have hbound := (critProb_mono hsub).trans (critProb_euclideanArmEvent_le hδ
    ((δ : ℂ) * hexEmbed z) hδ.le hR true)
  simpa only [show δ + 4 * δ = 5 * δ by ring] using hbound

/-- **Boundary vanishing of `H_A` near `arcA`**: if `z` is joined by a primal walk `γ` in `D`
inside `closedBall c r` to a boundary face of `arcA`, and either `arcB` or `arcC` lies outside
`ball c R`, then `H_A(z) ≤ armConst * ((r + 4 * δ) / R) ^ armExp`. -/
theorem smirnovHA_le_of_walk_to_arcA {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} {j : Fin 3}
    {k : ℕ} (hk : k < k₁)
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z j)
      (hexLeft ((bdryNext D)^[k] e₀)))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfar : (∀ e ∈ bdryArc D e₀ k₁ k₂, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
      (∀ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖)) :
    smirnovHA D e₀ k₁ k₂ z ≤ armConst * ((r + 4 * δ) / R) ^ armExp := by
  let ek := (bdryNext D)^[k] e₀
  have hzero : smirnovHA D e₀ k₁ k₂ ek.1 = 0 := by
    unfold smirnovHA
    rw [sepEvent_arcA_empty hD he₀ hc (le_of_lt hk)]
    exact measureReal_empty
  have habs := abs_smirnovHA_sub_le hD he₀ (z₁ := z) (z₂ := ek.1) (j₁ := j) (j₂ := ek.2)
    (γ.copy rfl (hexLeft_def ek))
    (fun f hf ↦ hγD f (by simpa [SimpleGraph.Walk.support_copy] using hf))
    hδ hr hR
    (fun f hf ↦ hγ_ball f (by simpa [SimpleGraph.Walk.support_copy] using hf)) hfar
  rw [hzero, sub_zero, abs_of_nonneg (smirnovHA_nonneg D e₀ k₁ k₂ z)] at habs
  exact habs

private lemma bdryNext_eq_of_subset_and_mem {K D : Finset (ℤ × ℤ)} (hKD : K ⊆ D)
    {e : HexDirEdge} (hnext : bdryNext K e ∈ bdryEdges D) :
    bdryNext K e = bdryNext D e := by
  rw [bdryNext_def, bdryNext_def]
  by_cases hK : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∈ K
  · simp only [hK, hKD hK, ↓reduceIte]
  · by_cases hmemD : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∈ D
    · exfalso
      rw [bdryNext_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hK), mem_bdryEdges_iff] at hnext
      have hR : hexRight (hexTarget e, hexRevIdx e.1 e.2 + 2) =
          hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) := by
        rw [hexRight_def]
        congr 1
        have hfin : ∀ r : Fin 3, (r + 2) + 2 = r + 1 := by decide
        exact hfin _
      rw [hR] at hnext
      exact hnext.2 hmemD
    · simp only [hK, hmemD, ↓reduceIte]

private lemma bdryNext_eq_of_subset_convex {K D : Finset (ℤ × ℤ)} (hKD : K ⊆ D)
    {e : HexDirEdge} (hconv : hexLeft (bdryNext D e) = hexLeft e) :
    bdryNext K e = bdryNext D e := by
  have hnotD : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∉ D := by
    intro hmemD
    rw [bdryNext_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmemD h), hexLeft_def] at hconv
    have hL : hexLeft e = hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 2) := by
      rw [hexLeft_def, hexTarget_def, (hexFace_rev_left_right e.1 e.2).2]
    rw [hL] at hconv
    have hne : (hexRevIdx e.1 e.2 + 1 : Fin 3) ≠ hexRevIdx e.1 e.2 + 2 := by
      have hfin : ∀ r : Fin 3, r + 1 ≠ r + 2 := by decide
      exact hfin _
    exact (hexFace_adj_hexFace (hexTarget e) hne).ne hconv
  have hnotK : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∉ K := fun hK ↦ hnotD (hKD hK)
  rw [bdryNext_def, bdryNext_def]
  simp only [hnotK, hnotD, ↓reduceIte]

private lemma hexLeft_bdryNext_eq_or_adj (K : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    hexLeft (bdryNext K e) = hexLeft e ∨
    SimpleGraph.triangularLatticeGraph.Adj (hexLeft e) (hexLeft (bdryNext K e)) := by
  have hL : hexLeft e = hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 2) := by
    rw [hexLeft_def, hexTarget_def, (hexFace_rev_left_right e.1 e.2).2]
  rw [bdryNext_def]
  split_ifs
  · right
    rw [hL, hexLeft_def]
    have hne : (hexRevIdx e.1 e.2 + 2 : Fin 3) ≠ hexRevIdx e.1 e.2 + 1 := by
      have hfin : ∀ r : Fin 3, r + 2 ≠ r + 1 := by decide
      exact hfin _
    exact hexFace_adj_hexFace (hexTarget e) hne
  · left
    rw [hexLeft_def, hL]

private lemma exists_walk_along_bdryOrbit (K : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    ∀ {a b : ℕ}, a ≤ b →
      ∃ w : SimpleGraph.triangularLatticeGraph.Walk
        (hexLeft ((bdryNext K)^[a] e)) (hexLeft ((bdryNext K)^[b] e)),
        ∀ f ∈ w.support, ∃ m, a ≤ m ∧ m ≤ b ∧ f = hexLeft ((bdryNext K)^[m] e) := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil, fun f hf ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hf
    exact ⟨a, le_rfl, le_rfl, hf⟩
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih (Nat.le_add_right a d)
    have hstep := hexLeft_bdryNext_eq_or_adj K ((bdryNext K)^[a + d] e)
    rw [← Function.iterate_succ_apply' (bdryNext K) (a + d) e] at hstep
    rcases hstep with heq | hadj
    · refine ⟨w.copy rfl heq.symm, fun f hf ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hf
      obtain ⟨m, hm1, hm2, rfl⟩ := hw f hf
      exact ⟨m, hm1, by omega, rfl⟩
    · refine ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), fun f hf ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hf
      rcases hf with hf1 | rfl
      · obtain ⟨m, hm1, hm2, rfl⟩ := hw f hf1
        exact ⟨m, hm1, by omega, rfl⟩
      · exact ⟨a + (d + 1), by omega, le_rfl, rfl⟩

/-- **Corner convergence bound `1 - H_A(z) ≤ O(((r + 5 δ)/(R - δ))^η)`**: if `z` is joined by a
primal walk `γ` in `D` inside `closedBall c r` to the corner face `hexLeft ((bdryNext D)^[k₂] e₀)`
between `arcB` and `arcC`, and `arcA` lies outside `ball c R` (`δ < R`), then `1 - H_A(z)` is
bounded by the one-arm decay. -/
theorem one_sub_smirnovHA_le_of_walk_to_cornerC {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} {j : Fin 3}
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z j)
      (hexLeft ((bdryNext D)^[k₂] e₀)))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : r + 2 * δ < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfarA : ∀ e ∈ bdryArc D e₀ 0 k₁, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) :
    1 - smirnovHA D e₀ k₁ k₂ z ≤ armConst * ((r + 5 * δ) / (R - δ)) ^ armExp := by
  classical
  have hR' : 0 < R - δ := by linarith
  have htriv : r + δ < R - δ := by linarith
  have hmeas : MeasurableSet (sepEvent D e₀ k₁ k₂ z) :=
    measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D e₀ k₁ k₂ z)
  have hcompl : 1 - smirnovHA D e₀ k₁ k₂ z = critProb (sepEvent D e₀ k₁ k₂ z)ᶜ := by
    unfold smirnovHA; exact (critProb_compl hmeas).symm
  rw [hcompl]
  have hsub : (sepEvent D e₀ k₁ k₂ z)ᶜ ⊆ euclideanArmEvent δ c (r + δ) (R - δ) false := by
    intro σ hnot_sep
    by_contra hno_arm
    let A := edgeFaces (bdryArc D e₀ 0 k₁)
    let P : Finset (ℤ × ℤ) := A ∪ D.filter fun u ↦
      ∃ a ∈ A, ∃ v, SimpleGraph.triangularLatticeGraph.Adj v a ∧
        ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v, ∀ q ∈ w.support, q ∈ D ∧ σ q = false
    have hA_sub_D : A ⊆ D := fun u hu ↦ by
      obtain ⟨e, he, rfl⟩ := mem_edgeFaces.mp hu
      rw [mem_bdryArc_iff] at he
      obtain ⟨s, _, _, rfl⟩ := he
      exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ s)).1
    have hP_sub_D : P ⊆ D := Finset.union_subset hA_sub_D (Finset.filter_subset _ _)
    have hP_reach : ∀ u ∈ P, ∃ v ∉ D, ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
        ∀ x ∈ w.support, x ∈ P ∨ x ∉ D := by
      intro u hu
      have hA_out : ∀ a ∈ A, ∃ v ∉ D, SimpleGraph.triangularLatticeGraph.Adj a v := fun a ha ↦ by
        obtain ⟨e, he, rfl⟩ := mem_edgeFaces.mp ha
        rw [mem_bdryArc_iff] at he
        obtain ⟨s, _, _, rfl⟩ := he
        exact ⟨hexRight ((bdryNext D)^[s] e₀),
          (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ s)).2, hexLeft_adj_hexRight _⟩
      rcases Finset.mem_union.mp hu with huA | huF
      · obtain ⟨v, hv, hadj⟩ := hA_out u huA
        refine ⟨v, hv, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun x hx ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr hv
      · obtain ⟨_, a, haA, v, hva, w, hw⟩ := Finset.mem_filter.mp huF
        obtain ⟨v_out, hv_out, ha_out⟩ := hA_out a haA
        refine ⟨v_out, hv_out,
          w.append (SimpleGraph.Walk.cons hva (SimpleGraph.Walk.cons ha_out SimpleGraph.Walk.nil)),
          fun x hx ↦ ?_⟩
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_append, List.mem_cons, List.mem_singleton] at hx
        rcases hx with hxw | rfl | rfl
        · left; exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨(hw x hxw).1, a, haA, v, hva, w.dropUntil x hxw, fun q hq ↦
              hw q (SimpleGraph.Walk.support_dropUntil_subset_support w hxw hq)⟩)
        · left; exact Finset.mem_union_left _ haA
        · exact Or.inr hv_out
    have hP_far : ∀ u ∈ P, r + δ < ‖(δ : ℂ) * triangularEmbed u - c‖ := by
      intro u hu
      by_contra hle
      push Not at hle
      rcases Finset.mem_union.mp hu with huA | huF
      · obtain ⟨e, he, rfl⟩ := mem_edgeFaces.mp huA
        have := hfarA e he
        linarith
      · obtain ⟨_, a, haA, v, hva, w, hw⟩ := Finset.mem_filter.mp huF
        obtain ⟨ea, hea, rfl⟩ := mem_edgeFaces.mp haA
        have hRa := hfarA ea hea
        have hstep :
            ‖(δ : ℂ) * triangularEmbed (hexLeft ea) - (δ : ℂ) * triangularEmbed v‖ = δ := by
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
          have hd :=
            (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one v (hexLeft ea)).mp hva
          rw [Complex.dist_eq, norm_sub_rev] at hd
          rw [hd, mul_one]
        have hRv : R - δ ≤ ‖(δ : ℂ) * triangularEmbed v - c‖ := by
          have htri := norm_add_le
            ((δ : ℂ) * triangularEmbed (hexLeft ea) - (δ : ℂ) * triangularEmbed v)
            ((δ : ℂ) * triangularEmbed v - c)
          rw [show ((δ : ℂ) * triangularEmbed (hexLeft ea) - (δ : ℂ) * triangularEmbed v) +
            ((δ : ℂ) * triangularEmbed v - c) = (δ : ℂ) * triangularEmbed (hexLeft ea) - c by ring]
            at htri
          linarith
        exact hno_arm ⟨u, v, hle, hRv, w, fun q hq ↦ (hw q hq).2⟩
    have hγ_no_P : ∀ f ∈ γ.support, f ∉ P := fun f hf hfP ↦ by
      have := hP_far f hfP; have := hγ_ball f hf; linarith
    have hγ_no_adj_P :
        ∀ f ∈ γ.support, ∀ u, SimpleGraph.triangularLatticeGraph.Adj f u → u ∉ P := by
      intro f hf u hadj huP
      have hfu : ‖(δ : ℂ) * triangularEmbed u - (δ : ℂ) * triangularEmbed f‖ = δ := by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        have hd := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one f u).mp hadj
        rw [Complex.dist_eq, norm_sub_rev] at hd
        rw [hd, mul_one]
      have htri := norm_add_le ((δ : ℂ) * triangularEmbed u - (δ : ℂ) * triangularEmbed f)
        ((δ : ℂ) * triangularEmbed f - c)
      rw [show ((δ : ℂ) * triangularEmbed u - (δ : ℂ) * triangularEmbed f) +
        ((δ : ℂ) * triangularEmbed f - c) = (δ : ℂ) * triangularEmbed u - c by ring] at htri
      have := hP_far u huP; have := hγ_ball f hf; linarith
    let e_C := (bdryNext D)^[k₂] e₀
    let e_prev := (bdryNext D)^[k₂ - 1] e₀
    let f_C := hexLeft e_C
    have hfC_DP : f_C ∈ D \ P :=
      Finset.mem_sdiff.mpr ⟨hγD f_C γ.end_mem_support, hγ_no_P f_C γ.end_mem_support⟩
    let K := primalComp (D \ P) f_C
    have hK : IsHexJordanDomain K := isHexJordanDomain_primalComp hD hP_sub_D hP_reach hfC_DP
    have hK_sub_DP : K ⊆ D \ P := fun x hx ↦ (mem_primalComp_iff.mp hx).1
    have hK_sub_D : K ⊆ D := fun x hx ↦ (Finset.mem_sdiff.mp (hK_sub_DP hx)).1
    have hfC_K : f_C ∈ K := mem_primalComp_iff.mpr ⟨hfC_DP, .nil, fun q hq ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq; rwa [hq]⟩
    have heC_D : e_C ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₂
    have heprev_D : e_prev ∈ bdryEdges D := bdryNext_iterate_mem he₀ (k₂ - 1)
    have heC_K : e_C ∈ bdryEdges K := mem_bdryEdges_iff.mpr
      ⟨hfC_K, fun h ↦ (mem_bdryEdges_iff.mp heC_D).2 (hK_sub_D h)⟩
    have heprev_K : e_prev ∈ bdryEdges K := mem_bdryEdges_iff.mpr
      ⟨by rw [hc.corner2]; exact hfC_K, fun h ↦ (mem_bdryEdges_iff.mp heprev_D).2 (hK_sub_D h)⟩
    have hnext_prev : bdryNext K e_prev = e_C := by
      have hD_step : bdryNext D e_prev = e_C := by
        dsimp only [e_prev, e_C]
        rw [← Function.iterate_succ_apply' (bdryNext D) (k₂ - 1) e₀,
          show (k₂ - 1).succ = k₂ by have := hc.k1_pos; have := hc.k1_lt_k2; omega]
      rw [bdryNext_eq_of_subset_convex hK_sub_D (by rw [hD_step]; exact hc.corner2.symm), hD_step]
    have hK_not_D_true :
        ∀ e ∈ bdryEdges K, e ∉ bdryEdges D → hexRight e ∈ P ∧ σ (hexLeft e) = true := by
      intro e heK henotD
      have hLK : hexLeft e ∈ K := (mem_bdryEdges_iff.mp heK).1
      have hRK : hexRight e ∉ K := (mem_bdryEdges_iff.mp heK).2
      have hLD : hexLeft e ∈ D := hK_sub_D hLK
      have hLP : hexLeft e ∉ P := (Finset.mem_sdiff.mp (hK_sub_DP hLK)).2
      have hRD : hexRight e ∈ D := by
        by_contra hnotD
        exact henotD (mem_bdryEdges_iff.mpr ⟨hLD, hnotD⟩)
      have hRP : hexRight e ∈ P := by
        by_contra hnotP
        apply hRK
        obtain ⟨_, w0, hw0⟩ := mem_primalComp_iff.mp hLK
        refine mem_primalComp_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hRD, hnotP⟩,
          w0.append (SimpleGraph.Walk.cons (hexLeft_adj_hexRight e) SimpleGraph.Walk.nil),
          fun q hq ↦ ?_⟩
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hq
        rcases hq with h1 | rfl
        · exact hw0 q h1
        · exact Finset.mem_sdiff.mpr ⟨hRD, hnotP⟩
      refine ⟨hRP, ?_⟩
      by_contra hne_true
      have hfalse : σ (hexLeft e) = false := Bool.eq_false_iff.mpr hne_true
      apply hLP
      rcases Finset.mem_union.mp hRP with hRA | hRF
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLD, hexRight e, hRA, hexLeft e,
          hexLeft_adj_hexRight e, .nil, fun q hq ↦ by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
            exact hq ▸ ⟨hLD, hfalse⟩⟩)
      · obtain ⟨_, a, haA, v, hva, w, hw⟩ := Finset.mem_filter.mp hRF
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLD, a, haA, v, hva,
          SimpleGraph.Walk.cons (hexLeft_adj_hexRight e) w, fun q hq ↦ by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
            rcases hq with rfl | hq'
            · exact ⟨hLD, hfalse⟩
            · exact hw q hq'⟩)
    let NK := bdryOrbitLen K e_C
    have hNK_pos : 0 < NK := (bdryOrbitLen_spec heC_K).1
    have hNK_last : (bdryNext K)^[NK - 1] e_C = e_prev := by
      have h1 : bdryNext K ((bdryNext K)^[NK - 1] e_C) = e_C := by
        rw [← Function.iterate_succ_apply' (bdryNext K) (NK - 1) e_C,
          show (NK - 1).succ = NK by omega]
        exact (bdryOrbitLen_spec heC_K).2.1
      have h2 := congrArg (bdryPrev K) (h1.trans hnext_prev.symm)
      rwa [bdryPrev_bdryNext (bdryNext_iterate_mem heC_K (NK - 1)),
        bdryPrev_bdryNext heprev_K] at h2
    let N := bdryOrbitLen D e₀
    have hK_no_A : ∀ m, (bdryNext K)^[m] e_C ∉ bdryArc D e₀ 0 k₁ := fun m hm ↦ by
      have hLK := (mem_bdryEdges_iff.mp (bdryNext_iterate_mem heC_K m)).1
      have hLP := (Finset.mem_sdiff.mp (hK_sub_DP hLK)).2
      exact hLP (Finset.mem_union_left _ (mem_edgeFaces.mpr ⟨_, hm, rfl⟩))
    have h0_C : (bdryNext K)^[0] e_C ∈ bdryArc D e₀ k₂ N :=
      mem_bdryArc_iff.mpr ⟨k₂, le_rfl, hc.k2_lt_N, rfl⟩
    have hlast_B : (bdryNext K)^[NK - 1] e_C ∈ bdryArc D e₀ k₁ k₂ := by
      rw [hNK_last]
      exact mem_bdryArc_iff.mpr ⟨k₂ - 1, by have := hc.k1_lt_k2; omega,
        by have := hc.k1_lt_k2; omega, rfl⟩
    let SC : Finset ℕ := (Finset.range NK).filter fun m ↦ (bdryNext K)^[m] e_C ∈ bdryArc D e₀ k₂ N
    have hSC_ne : SC.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hNK_pos, h0_C⟩⟩
    let s := SC.max' hSC_ne
    have hs_mem := Finset.mem_filter.mp (Finset.max'_mem SC hSC_ne)
    have hs_lt : s < NK := Finset.mem_range.mp hs_mem.1
    have hs_C : (bdryNext K)^[s] e_C ∈ bdryArc D e₀ k₂ N := hs_mem.2
    have hs_max : ∀ m < NK, (bdryNext K)^[m] e_C ∈ bdryArc D e₀ k₂ N → m ≤ s := fun m hm hC ↦
      Finset.le_max' SC m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hC⟩)
    have hnot_BC : ∀ e ∈ bdryArc D e₀ k₁ k₂, e ∉ bdryArc D e₀ k₂ N := fun e hB hC ↦ by
      rw [mem_bdryArc_iff] at hB hC
      obtain ⟨p, _, hp2, rfl⟩ := hB
      obtain ⟨q, hq1, hq2, hEq⟩ := hC
      have := bdryOrbit_injOn he₀ (Set.mem_Iio.mpr hq2)
        (Set.mem_Iio.mpr (lt_trans hp2 hc.k2_lt_N)) hEq
      omega
    have hs_lt_last : s < NK - 1 := by
      by_contra hge
      have hseq : s = NK - 1 := by omega
      rw [hseq] at hs_C
      exact hnot_BC _ hlast_B hs_C
    let SB : Finset ℕ := (Finset.Ioo s NK).filter fun m ↦
      (bdryNext K)^[m] e_C ∈ bdryArc D e₀ k₁ k₂
    have hSB_ne : SB.Nonempty :=
      ⟨NK - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hs_lt_last, by omega⟩, hlast_B⟩⟩
    let t := SB.min' hSB_ne
    have ht_mem := Finset.mem_filter.mp (Finset.min'_mem SB hSB_ne)
    have ht_gt : s < t := (Finset.mem_Ioo.mp ht_mem.1).1
    have ht_lt : t < NK := (Finset.mem_Ioo.mp ht_mem.1).2
    have ht_B : (bdryNext K)^[t] e_C ∈ bdryArc D e₀ k₁ k₂ := ht_mem.2
    have ht_min : ∀ m, s < m → m < NK → (bdryNext K)^[m] e_C ∈ bdryArc D e₀ k₁ k₂ → t ≤ m :=
      fun m h1 h2 hB ↦ Finset.min'_le SB m (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, h2⟩, hB⟩)
    -- `s + 1 < t`: `bdryNext K` cannot jump directly from `arcC` to `arcB`.
    have hs1_lt_t : s + 1 < t := by
      by_contra hle
      have ht_eq : t = s + 1 := by omega
      have hs_in_C := hs_C
      rw [mem_bdryArc_iff] at hs_in_C
      obtain ⟨q, hq1, hq2, hq_eq⟩ := hs_in_C
      have ht_in_B := ht_B
      rw [mem_bdryArc_iff] at ht_in_B
      obtain ⟨p, hp1, hp2, hp_eq⟩ := ht_in_B
      have hnext_in_D : bdryNext K ((bdryNext K)^[s] e_C) ∈ bdryEdges D := by
        rw [← Function.iterate_succ_apply' (bdryNext K) s e_C, show s.succ = t by omega, ← hp_eq]
        exact bdryNext_iterate_mem he₀ p
      have hstep_eq := bdryNext_eq_of_subset_and_mem hK_sub_D hnext_in_D
      rw [← Function.iterate_succ_apply' (bdryNext K) s e_C, show s.succ = t by omega,
        ← hp_eq, ← hq_eq, ← Function.iterate_succ_apply' (bdryNext D) q e₀] at hstep_eq
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hq2) with hq1_lt | hq1_eq
      · have := bdryOrbit_injOn he₀ (Set.mem_Iio.mpr (lt_trans hp2 hc.k2_lt_N))
          (Set.mem_Iio.mpr hq1_lt) hstep_eq
        omega
      · rw [hq1_eq, (bdryOrbitLen_spec he₀).2.1] at hstep_eq
        have := bdryOrbit_injOn he₀ (Set.mem_Iio.mpr (lt_trans hp2 hc.k2_lt_N))
          (Set.mem_Iio.mpr (lt_trans hc.k1_pos (lt_trans hc.k1_lt_k2 hc.k2_lt_N))) hstep_eq
        have := hc.k1_pos; omega
    -- Every `s < m < t` lies in `bdryEdges K \ bdryEdges D`.
    have hmid_not_D : ∀ m, s < m → m < t → (bdryNext K)^[m] e_C ∉ bdryEdges D := by
      intro m hms hmt hmD
      obtain ⟨r₀, hr₀N, hr₀eq⟩ := (bdryEdges_single_cycle hD he₀).1 _ hmD
      rcases lt_or_ge r₀ k₁ with hA | hge1
      · exact hK_no_A m (mem_bdryArc_iff.mpr ⟨r₀, Nat.zero_le _, hA, hr₀eq⟩)
      · rcases lt_or_ge r₀ k₂ with hB | hC
        · have := ht_min m hms (lt_trans hmt ht_lt) (mem_bdryArc_iff.mpr ⟨r₀, hge1, hB, hr₀eq⟩)
          omega
        · have := hs_max m (lt_trans hmt ht_lt) (mem_bdryArc_iff.mpr ⟨r₀, hC, hr₀N, hr₀eq⟩)
          omega
    have hmid_props : ∀ m, s < m → m < t →
        hexRight ((bdryNext K)^[m] e_C) ∈ P ∧ σ (hexLeft ((bdryNext K)^[m] e_C)) = true :=
      fun m h1 h2 ↦ hK_not_D_true _ (bdryNext_iterate_mem heC_K m) (hmid_not_D m h1 h2)
    -- Endpoints at `s` and `t` coincide in `hexLeft` with `s + 1` and `t - 1` (convex turns).
    have hL_s : hexLeft ((bdryNext K)^[s] e_C) = hexLeft ((bdryNext K)^[s + 1] e_C) := by
      have hstep := bdryNext_left_or_right_eq K ((bdryNext K)^[s] e_C)
      rw [← Function.iterate_succ_apply' (bdryNext K) s e_C] at hstep
      rcases hstep with hL | hR
      · exact hL.symm
      · exfalso
        have hsD : (bdryNext K)^[s] e_C ∈ bdryEdges D := by
          rw [mem_bdryArc_iff] at hs_C; obtain ⟨q, _, _, hq⟩ := hs_C
          rw [← hq]; exact bdryNext_iterate_mem he₀ q
        have hRP := (hmid_props (s + 1) (by omega) hs1_lt_t).1
        rw [← Nat.succ_eq_add_one, hR] at hRP
        exact (mem_bdryEdges_iff.mp hsD).2 (hP_sub_D hRP)
    have hL_t : hexLeft ((bdryNext K)^[t] e_C) = hexLeft ((bdryNext K)^[t - 1] e_C) := by
      have hstep := bdryNext_left_or_right_eq K ((bdryNext K)^[t - 1] e_C)
      rw [← Function.iterate_succ_apply' (bdryNext K) (t - 1) e_C,
        show (t - 1).succ = t by omega] at hstep
      rcases hstep with hL | hR
      · exact hL
      · exfalso
        have htD : (bdryNext K)^[t] e_C ∈ bdryEdges D := by
          rw [mem_bdryArc_iff] at ht_B; obtain ⟨p, _, _, hp⟩ := ht_B
          rw [← hp]; exact bdryNext_iterate_mem he₀ p
        have hRP := (hmid_props (t - 1) (by omega) (by omega)).1
        rw [← hR] at hRP
        exact (mem_bdryEdges_iff.mp htD).2 (hP_sub_D hRP)
    -- Build the `true` primal walk from `e_t ∈ arcB` to `e_s ∈ arcC` along `s + 1 .. t - 1`.
    obtain ⟨w_mid, hw_mid⟩ := exists_walk_along_bdryOrbit K e_C (a := s + 1) (b := t - 1) (by omega)
    let w_raw : SimpleGraph.triangularLatticeGraph.Walk
        (hexLeft ((bdryNext K)^[t] e_C)) (hexLeft ((bdryNext K)^[s] e_C)) :=
      (w_mid.copy hL_s.symm hL_t.symm).reverse
    let wp := w_raw.toPath.val
    have hwp : wp.IsPath := w_raw.toPath.property
    have hwp_mid : ∀ f ∈ wp.support, ∃ m, s < m ∧ m < t ∧ f = hexLeft ((bdryNext K)^[m] e_C) := by
      intro f hf
      have h1 := SimpleGraph.Walk.support_toPath_subset_support w_raw hf
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h1
      obtain ⟨m, hm1, hm2, rfl⟩ := hw_mid f h1
      exact ⟨m, by omega, by omega, rfl⟩
    have hwpσ : ∀ f ∈ wp.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
      obtain ⟨m, hm1, hm2, rfl⟩ := hwp_mid f hf
      exact ⟨hK_sub_D (mem_bdryEdges_iff.mp (bdryNext_iterate_mem heC_K m)).1,
        (hmid_props m hm1 hm2).2⟩
    have hwp_disj_γ : ∀ f ∈ γ.support, f ∉ wp.support := fun f hfγ hfwp ↦ by
      obtain ⟨m, hm1, hm2, rfl⟩ := hwp_mid f hfwp
      exact hγ_no_adj_P _ hfγ (hexRight ((bdryNext K)^[m] e_C)) (hexLeft_adj_hexRight _)
        (hmid_props m hm1 hm2).1
    -- Verify `DualSep` at `z` via `dualCutPotential_bdry` at `k₂` + constancy along `γ`.
    have hB_idx := ht_B; have hC_idx := hs_C
    rw [mem_bdryArc_iff] at hB_idx hC_idx
    obtain ⟨p, hp1, hp2, hp_eq⟩ := hB_idx
    obtain ⟨q, hq1, hq2, hq_eq⟩ := hC_idx
    have hpq : p < q := lt_of_lt_of_le hp2 hq1
    have hea_m := bdryNext_iterate_mem he₀ p
    have heb_m := bdryNext_iterate_mem he₀ q
    have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
      have := bdryOrbit_injOn he₀ (Set.mem_Iio.mpr (lt_trans hpq hq2))
        (Set.mem_Iio.mpr hq2) h
      omega
    let wp' : SimpleGraph.triangularLatticeGraph.Walk
        (hexLeft ((bdryNext D)^[p] e₀)) (hexLeft ((bdryNext D)^[q] e₀)) :=
      wp.copy (by rw [hp_eq]) (by rw [hq_eq])
    have hwp'_path : wp'.IsPath := by simpa [wp', SimpleGraph.Walk.isPath_def] using hwp
    have hwp'σ : ∀ f ∈ wp'.support, f ∈ D ∧ σ f = true := fun f hf ↦
      hwpσ f (by simpa [wp', SimpleGraph.Walk.support_copy] using hf)
    have hwp'D : ∀ f ∈ wp'.support, f ∈ D := fun f hf ↦ (hwp'σ f hf).1
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hwp'_path hwp'D
    have hψ_eC : ψ e_C.1 = 1 := by
      have hb := dualCutPotential_bdry he₀ hpq hq2 hwp'D hψ0 hψ k₂ (le_of_lt hc.k2_lt_N)
      have hcond : p < k₂ ∧ k₂ ≤ q := ⟨hp2, hq1⟩
      simpa [e_C, hcond] using hb
    obtain ⟨iz, hiz⟩ := exists_faceEdge_of_hexLeft (e := (z, j)) (by rw [hexLeft_def])
    obtain ⟨iC, hiC⟩ := exists_faceEdge_of_hexLeft (e := e_C) rfl
    have hconst := dualCutPotential_const_on_disjoint_walk hea_m heb_m hψ γ hγD
      (fun f hfγ hfwp' ↦ hwp_disj_γ f hfγ
        (by simpa [wp', SimpleGraph.Walk.support_copy] using hfwp'))
      iz iC
    have h1 : (faceEdge (hexFace z j) iz).1 = z := by rw [hiz]
    have h2 : (faceEdge (hexLeft e_C) iC).1 = e_C.1 := by rw [hiC]
    rw [h1, h2, hψ_eC] at hconst
    have hz_dom : z ∈ domVerts D := mem_domVerts_iff.mpr ⟨j, hγD _ γ.start_mem_support⟩
    have hsep_z : DualSep D e₀ wp' ((bdryNext D)^[p] e₀) ((bdryNext D)^[q] e₀) z :=
      (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hwp'_path hwp'D hψ0 hψ hz_dom).mpr hconst
    exact hnot_sep ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩,
      _, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, wp', hwp'_path, hwp'σ, hsep_z⟩
  have hbound := (critProb_mono hsub).trans
    (critProb_euclideanArmEvent_le hδ c (by linarith) hR' false)
  simpa only [show r + δ + 4 * δ = r + 5 * δ by ring] using hbound

/-- Rotated equicontinuity bound for `smirnovHB`. -/
theorem abs_smirnovHB_sub_le {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂)
    {z₁ z₂ : HexVertex} {j₁ j₂ : Fin 3}
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z₁ j₁) (hexFace z₂ j₂))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfar : (∀ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
      (∀ e ∈ bdryArc D e₀ 0 k₁, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖)) :
    |smirnovHB D e₀ k₁ k₂ z₁ - smirnovHB D e₀ k₁ k₂ z₂| ≤
      armConst * ((r + 4 * δ) / R) ^ armExp := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  have hfar' : (∀ e ∈ bdryArc D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
    (∀ e ∈ bdryArc D (rot1Edge D e₀ k₁) (bdryOrbitLen D e₀ - k₁)
        (bdryOrbitLen D (rot1Edge D e₀ k₁)),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) := by
    rw [bdryArc_rot1_B he₀ hc, bdryArc_rot1_C he₀ hc]
    exact hfar
  exact abs_smirnovHA_sub_le hD he₁ γ hγD hδ hr hR hγ_ball hfar'

/-- Rotated equicontinuity bound for `smirnovHC`. -/
theorem abs_smirnovHC_sub_le {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂)
    {z₁ z₂ : HexVertex} {j₁ j₂ : Fin 3}
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z₁ j₁) (hexFace z₂ j₂))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfar : (∀ e ∈ bdryArc D e₀ 0 k₁, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
      (∀ e ∈ bdryArc D e₀ k₁ k₂, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖)) :
    |smirnovHC D e₀ k₁ k₂ z₁ - smirnovHC D e₀ k₁ k₂ z₂| ≤
      armConst * ((r + 4 * δ) / R) ^ armExp := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  rw [smirnovHC_eq_smirnovHB_rot1 he₀ hc z₁, smirnovHC_eq_smirnovHB_rot1 he₀ hc z₂]
  exact abs_smirnovHB_sub_le hD he₁ (rot1_corners he₀ hc) γ hγD hδ hr hR hγ_ball
    (by rw [bdryArc_rot1_C he₀ hc, bdryArc_rot1_A he₀ hc]; exact hfar)

/-- Rotated edge-midpoint error bound for `smirnovHB`. -/
theorem smirnovHBEdge_sub_le {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂)
    {z : HexVertex} (hz : IsInteriorHexVertex D z) (j : Fin 3)
    {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : 0 < R)
    (hfar : (∀ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖) ∨
      (∀ e ∈ bdryArc D e₀ 0 k₁,
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖)) :
    0 ≤ smirnovHBEdge D e₀ k₁ k₂ z (hexNeighbor z j) - smirnovHB D e₀ k₁ k₂ z ∧
    smirnovHBEdge D e₀ k₁ k₂ z (hexNeighbor z j) - smirnovHB D e₀ k₁ k₂ z ≤
      armConst * ((5 * δ) / R) ^ armExp := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  have hfar' : (∀ e ∈ bdryArc D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖) ∨
    (∀ e ∈ bdryArc D (rot1Edge D e₀ k₁) (bdryOrbitLen D e₀ - k₁)
        (bdryOrbitLen D (rot1Edge D e₀ k₁)),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖) := by
    rw [bdryArc_rot1_B he₀ hc, bdryArc_rot1_C he₀ hc]; exact hfar
  exact smirnovHAEdge_sub_le hD he₁ hz j hδ hR hfar'

/-- Rotated edge-midpoint error bound for `smirnovHC`. -/
theorem smirnovHCEdge_sub_le {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂)
    {z : HexVertex} (hz : IsInteriorHexVertex D z) (j : Fin 3)
    {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : 0 < R)
    (hfar : (∀ e ∈ bdryArc D e₀ 0 k₁,
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖) ∨
      (∀ e ∈ bdryArc D e₀ k₁ k₂,
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖)) :
    0 ≤ smirnovHCEdge D e₀ k₁ k₂ z (hexNeighbor z j) - smirnovHC D e₀ k₁ k₂ z ∧
    smirnovHCEdge D e₀ k₁ k₂ z (hexNeighbor z j) - smirnovHC D e₀ k₁ k₂ z ≤
      armConst * ((5 * δ) / R) ^ armExp := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  rw [smirnovHCEdge_eq_smirnovHBEdge_rot1 he₀ hc, smirnovHC_eq_smirnovHB_rot1 he₀ hc]
  exact smirnovHBEdge_sub_le hD he₁ (rot1_corners he₀ hc) hz j hδ hR
    (by rw [bdryArc_rot1_C he₀ hc, bdryArc_rot1_A he₀ hc]; exact hfar)

/-- Rotated side-vanishing bound for `smirnovHB` near `arcB`. -/
theorem smirnovHB_le_of_walk_to_arcB {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} {j : Fin 3}
    {k : ℕ} (hk1 : k₁ ≤ k) (hk2 : k < k₂)
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z j)
      (hexLeft ((bdryNext D)^[k] e₀)))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfar : (∀ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
        R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
      (∀ e ∈ bdryArc D e₀ 0 k₁, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖)) :
    smirnovHB D e₀ k₁ k₂ z ≤ armConst * ((r + 4 * δ) / R) ^ armExp := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  have hshift : (bdryNext D)^[k - k₁] (rot1Edge D e₀ k₁) = (bdryNext D)^[k] e₀ := by
    unfold rot1Edge
    rw [← Function.iterate_add_apply, show k - k₁ + k₁ = k by omega]
  have hfar' : (∀ e ∈ bdryArc D (rot1Edge D e₀ k₁) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
    (∀ e ∈ bdryArc D (rot1Edge D e₀ k₁) (bdryOrbitLen D e₀ - k₁)
        (bdryOrbitLen D (rot1Edge D e₀ k₁)),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) := by
    rw [bdryArc_rot1_B he₀ hc, bdryArc_rot1_C he₀ hc]; exact hfar
  exact smirnovHA_le_of_walk_to_arcA hD he₁ (rot1_corners he₀ hc) (k := k - k₁) (by omega)
    (γ.copy rfl (by rw [hshift]))
    (fun f hf ↦ hγD f (by simpa [SimpleGraph.Walk.support_copy] using hf))
    hδ hr hR (fun f hf ↦ hγ_ball f (by simpa [SimpleGraph.Walk.support_copy] using hf)) hfar'

/-- Rotated side-vanishing bound for `smirnovHC` near `arcC`. -/
theorem smirnovHC_le_of_walk_to_arcC {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} {j : Fin 3}
    {k : ℕ} (hk2 : k₂ ≤ k) (hkN : k < bdryOrbitLen D e₀)
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z j)
      (hexLeft ((bdryNext D)^[k] e₀)))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfar : (∀ e ∈ bdryArc D e₀ 0 k₁, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) ∨
      (∀ e ∈ bdryArc D e₀ k₁ k₂, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖)) :
    smirnovHC D e₀ k₁ k₂ z ≤ armConst * ((r + 4 * δ) / R) ^ armExp := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  have hshift : (bdryNext D)^[k - k₁] (rot1Edge D e₀ k₁) = (bdryNext D)^[k] e₀ := by
    unfold rot1Edge
    rw [← Function.iterate_add_apply, show k - k₁ + k₁ = k by have := hc.k1_lt_k2; omega]
  rw [smirnovHC_eq_smirnovHB_rot1 he₀ hc]
  exact smirnovHB_le_of_walk_to_arcB hD he₁ (rot1_corners he₀ hc) (k := k - k₁)
    (by have := hc.k1_lt_k2; omega) (by have := hc.k1_lt_k2; omega)
    (γ.copy rfl (by rw [hshift]))
    (fun f hf ↦ hγD f (by simpa [SimpleGraph.Walk.support_copy] using hf))
    hδ hr hR (fun f hf ↦ hγ_ball f (by simpa [SimpleGraph.Walk.support_copy] using hf))
    (by rw [bdryArc_rot1_C he₀ hc, bdryArc_rot1_A he₀ hc]; exact hfar)

end OneArmEstimates

end ProbabilityTheory
