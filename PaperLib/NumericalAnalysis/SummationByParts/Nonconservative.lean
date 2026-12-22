module

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.FluxDifferencing

/-!
# Non-Conservative Flux Differencing, Staggered Telescoping, and SBP Contraction

Reusable mathematical infrastructure for one-dimensional non-conservative flux-differencing
summation-by-parts (FSBP) semi-discretizations combining conservative fluxes and non-conservative
fluctuations: volume and boundary penalty operators, skew-symmetric
and product-form two-point fluctuations, staggered
subcell telescoping across all boundary and interior nodes
, SBP entropy contraction and semi-discrete balance
, and positive and hypothesis-sharpness witnesses on
`gllDiffMatrix 2`.

## Main declarations

- **Operators, product fluxes & staggered telescoping**: `nonconsFluxDiffVolume`,
  `nonconsFluxDiffVolume_apply_coord`, `nonconsFluxDiffVolume_eq_half_fluxDiffVolume`,
  `nonconsBoundaryPenalty`, `nonconsBoundaryPenalty_zero`, `nonconsBoundaryPenalty_last`,
  `nonconsBoundaryPenalty_interior`, `sum_weight_mul_dotProduct_nonconsBoundaryPenalty`,
  `nonconsFluxDiffRHS`, `nonconsFluxDiffRHS_eq`, `nonconsFluxDiffRHS_eq_fluxDiffRHS_add`,
  `IsSkewSymmetricFlux`, `IsSkewSymmetricFlux.self_eq_zero`, `antiSymmProdFlux`,
  `antiSymmProdFlux_self`, `antiSymmProdFlux_skew`, `isSkewSymmetricFlux_antiSymmProdFlux`,
  `nonconsFluxDiffVolume_antiSymmProdFlux_const_gSym`, `symmAvgProdFlux`, `symmAvgProdFlux_self`,
  `isSymmetricFlux_symmAvgProdFlux`, `staggeredRightFlux`, `staggeredLeftFlux`,
  `staggeredRightFlux_last`, `staggeredLeftFlux_zero`, `staggeredRightFlux_const`,
  `staggeredLeftFlux_const`, `staggered_telescoping`.
- **Contraction & witnesses**: `sum_weight_mul_dotProduct_nonconsFluxDiffVolume`,
  `sum_weight_mul_dotProduct_nonconsFluxDiffRHS`,
  `sum_weight_mul_dotProduct_nonconsFluxDiffRHS_of_potential`,
  `hasDerivAt_discreteEntropy_nonconsFluxDiff`, `noncons_staggered_telescoping_gll_two`,
  `noncons_contraction_gll_two`, `not_antiSymmProdFlux_skew_leftState`,
  `not_staggered_telescoping_of_nonsym_gll_two`,
  `not_staggered_telescoping_of_inconsistent_fVol_gll_two`,
  `not_noncons_contraction_of_nonskew_gll_two`.

## References

* Marco Artiano, Oswald Knoth, Peter Spichtinger, Hendrik Ranocha, *Structure-Preserving
  High-Order Methods for the Compressible Euler Equations in Potential Temperature Formulation
  for Atmospheric Flows*, arXiv:2509.10311 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix

/-! ### 1. Non-Conservative Volume Term, Boundary Penalty, and Combined RHS -/

section NonconsDefs

section VolumeTerm

variable {N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
  (gVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ)

/-- Non-conservative flux-differencing volume fluctuation operator
`∑ n, D i n • gVol (u i) (u n)` at node `i`. -/
@[expose]
def nonconsFluxDiffVolume (i : Fin N) : Fin m → ℝ := ∑ n : Fin N, D i n • gVol (u i) (u n)

theorem nonconsFluxDiffVolume_def :
    nonconsFluxDiffVolume D gVol u = fun i ↦ ∑ n : Fin N, D i n • gVol (u i) (u n) := rfl

@[simp, grind =]
theorem nonconsFluxDiffVolume_apply (i : Fin N) :
    nonconsFluxDiffVolume D gVol u i = ∑ n : Fin N, D i n • gVol (u i) (u n) := rfl

/-- Componentwise expansion of `nonconsFluxDiffVolume`. -/
theorem nonconsFluxDiffVolume_apply_coord (i : Fin N) (c : Fin m) :
    nonconsFluxDiffVolume D gVol u i c = ∑ n : Fin N, D i n * gVol (u i) (u n) c := by
  simp [nonconsFluxDiffVolume_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Relation between `nonconsFluxDiffVolume` and `fluxDiffVolume`: omitting the factor `2` yields
`(2⁻¹ : ℝ) • fluxDiffVolume D gVol u i`. -/
theorem nonconsFluxDiffVolume_eq_half_fluxDiffVolume (i : Fin N) :
    nonconsFluxDiffVolume D gVol u i = (2⁻¹ : ℝ) • fluxDiffVolume D gVol u i := by
  ext c; rw [nonconsFluxDiffVolume_apply_coord, Pi.smul_apply, smul_eq_mul,
    fluxDiffVolume_apply_coord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

end VolumeTerm

section BoundaryPenalty

variable {N m : ℕ} (p : Fin N → ℝ) (gSurfL gSurfR : Fin m → ℝ)

/-- Non-conservative SAT boundary fluctuation penalty
`(p i)⁻¹ • ((if i.1 = 0 then (2⁻¹ : ℝ) • gSurfL else 0) -
  (if i.1 = N - 1 then (2⁻¹ : ℝ) • gSurfR else 0))` at node `i`. -/
@[expose]
noncomputable def nonconsBoundaryPenalty (i : Fin N) : Fin m → ℝ :=
  (p i)⁻¹ • ((if i.val = 0 then (2⁻¹ : ℝ) • gSurfL else 0) -
    (if i.val = N - 1 then (2⁻¹ : ℝ) • gSurfR else 0))

theorem nonconsBoundaryPenalty_def :
    nonconsBoundaryPenalty p gSurfL gSurfR = fun i ↦ (p i)⁻¹ • ((if i.val = 0 then (2⁻¹ : ℝ) •
      gSurfL else 0) - (if i.val = N - 1 then (2⁻¹ : ℝ) • gSurfR else 0)) := rfl

@[simp, grind =]
theorem nonconsBoundaryPenalty_apply (i : Fin N) :
    nonconsBoundaryPenalty p gSurfL gSurfR i = (p i)⁻¹ • ((if i.val = 0 then (2⁻¹ : ℝ) •
      gSurfL else 0) - (if i.val = N - 1 then (2⁻¹ : ℝ) • gSurfR else 0)) := rfl

/-- `nonconsBoundaryPenalty` vanishes at every interior node `0 < i < N - 1`. -/
theorem nonconsBoundaryPenalty_interior {i : Fin N} (hi0 : 0 < i.val) (hiN : i.val < N - 1) :
    nonconsBoundaryPenalty p gSurfL gSurfR i = 0 := by
  simp [nonconsBoundaryPenalty_apply, hi0.ne', hiN.ne]

end BoundaryPenalty

/-- Explicit evaluation of `nonconsBoundaryPenalty` at the left boundary node `0` when `2 ≤ N`. -/
theorem nonconsBoundaryPenalty_zero {N m : ℕ} (hN : 2 ≤ N) (p : Fin N → ℝ)
    (gSurfL gSurfR : Fin m → ℝ) :
    nonconsBoundaryPenalty p gSurfL gSurfR ⟨0, by omega⟩ =
      (p ⟨0, by omega⟩)⁻¹ • ((2⁻¹ : ℝ) • gSurfL) := by
  simp [nonconsBoundaryPenalty_apply, show (0 : ℕ) ≠ N - 1 by omega]

/-- Explicit evaluation of `nonconsBoundaryPenalty` at the right boundary node `N - 1` when
`2 ≤ N`. -/
theorem nonconsBoundaryPenalty_last {N m : ℕ} (hN : 2 ≤ N) (p : Fin N → ℝ)
    (gSurfL gSurfR : Fin m → ℝ) :
    nonconsBoundaryPenalty p gSurfL gSurfR ⟨N - 1, by omega⟩ =
      (p ⟨N - 1, by omega⟩)⁻¹ • (-((2⁻¹ : ℝ) • gSurfR)) := by
  simp [nonconsBoundaryPenalty_apply, show N - 1 ≠ 0 by omega]

/-- Weighted bilinear contraction of `nonconsBoundaryPenalty`: for `2 ≤ N` and nonzero weights
`p`, contracting `p i * (w i ⬝ᵥ nonconsBoundaryPenalty p gSurfL gSurfR i)` reduces to
`2⁻¹ * (w 0 ⬝ᵥ gSurfL - w (N - 1) ⬝ᵥ gSurfR)`. -/
theorem sum_weight_mul_dotProduct_nonconsBoundaryPenalty {N m : ℕ} {p : Fin N → ℝ}
    (hN : 2 ≤ N) (hp : ∀ i, p i ≠ 0) (gSurfL gSurfR : Fin m → ℝ) (w : Fin N → Fin m → ℝ) :
    ∑ i : Fin N, p i * (w i ⬝ᵥ nonconsBoundaryPenalty p gSurfL gSurfR i) =
      (2⁻¹ : ℝ) * (w ⟨0, by omega⟩ ⬝ᵥ gSurfL - w ⟨N - 1, by omega⟩ ⬝ᵥ gSurfR) := by
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [Finset.sum_eq_add _ _ hne _ (by simp) (by simp)]
  · rw [nonconsBoundaryPenalty_zero hN, nonconsBoundaryPenalty_last hN]
    simp only [dotProduct_smul, dotProduct_neg, smul_eq_mul]
    linear_combination 2⁻¹ * (w ⟨0, by omega⟩ ⬝ᵥ gSurfL) * mul_inv_cancel₀ (hp ⟨0, by omega⟩) -
      2⁻¹ * (w ⟨N - 1, by omega⟩ ⬝ᵥ gSurfR) * mul_inv_cancel₀ (hp ⟨N - 1, by omega⟩)
  · intro i _ hnot
    have hi0 : 0 < i.val := by have : i.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h); omega
    have hiN : i.val < N - 1 := by have : i.val ≠ N - 1 := fun h ↦ hnot.2 (Fin.ext h); omega
    rw [nonconsBoundaryPenalty_interior p gSurfL gSurfR hi0 hiN, dotProduct_zero, mul_zero]

section CombinedRHS

variable {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
  (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol gVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
  (fSurfL fSurfR gSurfL gSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ)

/-- Combined right-hand side of a 1D flux-differencing semi-discretization with both conservative
and non-conservative volume/boundary terms. -/
@[expose]
noncomputable def nonconsFluxDiffRHS (i : Fin N) : Fin m → ℝ :=
  -fluxDiffVolume D fVol u i - nonconsFluxDiffVolume D gVol u i +
    boundaryPenalty p f fSurfL fSurfR u i + nonconsBoundaryPenalty p gSurfL gSurfR i

theorem nonconsFluxDiffRHS_def : nonconsFluxDiffRHS p D f fVol gVol fSurfL fSurfR gSurfL gSurfR u =
    fun i ↦ -fluxDiffVolume D fVol u i - nonconsFluxDiffVolume D gVol u i +
      boundaryPenalty p f fSurfL fSurfR u i + nonconsBoundaryPenalty p gSurfL gSurfR i := rfl

@[simp, grind =]
theorem nonconsFluxDiffRHS_apply (i : Fin N) :
    nonconsFluxDiffRHS p D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i =
      -fluxDiffVolume D fVol u i - nonconsFluxDiffVolume D gVol u i +
        boundaryPenalty p f fSurfL fSurfR u i + nonconsBoundaryPenalty p gSurfL gSurfR i := rfl

/-- Explicit expanded form of `nonconsFluxDiffRHS` matching the standard 1D DGSEM non-conservative
fluctuation semi-discretization. -/
theorem nonconsFluxDiffRHS_eq (i : Fin N) :
    nonconsFluxDiffRHS p D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i =
      -fluxDiffVolume D fVol u i - nonconsFluxDiffVolume D gVol u i +
        boundaryPenalty p f fSurfL fSurfR u i + (p i)⁻¹ • ((if i.val = 0 then (2⁻¹ : ℝ) • gSurfL
          else 0) - (if i.val = N - 1 then (2⁻¹ : ℝ) • gSurfR else 0)) := rfl

/-- Decomposition of `nonconsFluxDiffRHS` into `fluxDiffRHS` plus the non-conservative volume and
boundary terms. -/
theorem nonconsFluxDiffRHS_eq_fluxDiffRHS_add (i : Fin N) :
    nonconsFluxDiffRHS p D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i =
      fluxDiffRHS p D f fVol fSurfL fSurfR u i - nonconsFluxDiffVolume D gVol u i +
        nonconsBoundaryPenalty p gSurfL gSurfR i := by
  simp only [nonconsFluxDiffRHS_apply, fluxDiffRHS_apply]; abel

end CombinedRHS

end NonconsDefs

/-! ### 2. Skew-Symmetric Two-Point Fluctuations and Product Fluxes -/

section ProductFluxes

section SkewPred

variable {α β : Type*} [Neg β] (Ω : Set α) (gNum : α → α → β)

/-- A two-point fluctuation `gNum` is skew-symmetric on the admissible state set `Ω` if
`gNum u v = -gNum v u` for all `u, v ∈ Ω`. -/
@[expose]
def IsSkewSymmetricFlux : Prop := ∀ u ∈ Ω, ∀ v ∈ Ω, gNum u v = -gNum v u

theorem isSkewSymmetricFlux_def :
    IsSkewSymmetricFlux Ω gNum = ∀ u ∈ Ω, ∀ v ∈ Ω, gNum u v = -gNum v u := rfl

theorem isSkewSymmetricFlux_iff :
    IsSkewSymmetricFlux Ω gNum ↔ ∀ u ∈ Ω, ∀ v ∈ Ω, gNum u v = -gNum v u := Iff.rfl

end SkewPred

theorem IsSkewSymmetricFlux.apply {α β : Type*} [Neg β] {Ω : Set α} {gNum : α → α → β}
    (h : IsSkewSymmetricFlux Ω gNum) {u v : α} (hu : u ∈ Ω) (hv : v ∈ Ω) :
    gNum u v = -gNum v u := h u hu v hv

/-- Skew-symmetry of a two-point fluctuation is preserved under shrinking `Ω`. -/
theorem IsSkewSymmetricFlux.mono {α β : Type*} [Neg β] {Ω Ω' : Set α} {gNum : α → α → β}
    (h : IsSkewSymmetricFlux Ω gNum) (hsub : Ω' ⊆ Ω) : IsSkewSymmetricFlux Ω' gNum :=
  fun u hu v hv ↦ h u (hsub hu) v (hsub hv)

/-- Any skew-symmetric two-point fluctuation on a real vector space vanishes on `u ∈ Ω`. -/
theorem IsSkewSymmetricFlux.self_eq_zero {α β : Type*} [AddCommGroup β] [Module ℝ β]
    {Ω : Set α} {gNum : α → α → β} (h : IsSkewSymmetricFlux Ω gNum)
    {u : α} (hu : u ∈ Ω) : gNum u u = 0 := by
  have h2 : (2 : ℝ) • gNum u u = 0 := by
    rw [two_smul]; nth_rw 1 [h.apply hu hu]; exact neg_add_cancel (gNum u u)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

section ProductPair

variable {m : ℕ} (gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
  (g : (Fin m → ℝ) → (Fin m → ℝ))

/-- Anti-symmetric product fluctuation `(a, b, c) ↦ gSym a b c * (g b c - g a c)` representing a
non-conservative product `gSym(u) ∂_x g(u)`. -/
@[expose]
def antiSymmProdFlux (a b : Fin m → ℝ) : Fin m → ℝ := fun c ↦ gSym a b c * (g b c - g a c)

theorem antiSymmProdFlux_def (a b : Fin m → ℝ) :
    antiSymmProdFlux gSym g a b = fun c ↦ gSym a b c * (g b c - g a c) := rfl

@[simp, grind =]
theorem antiSymmProdFlux_apply (a b : Fin m → ℝ) (c : Fin m) :
    antiSymmProdFlux gSym g a b c = gSym a b c * (g b c - g a c) := rfl

/-- On equal states, `antiSymmProdFlux gSym g a a` vanishes identically. -/
@[simp, grind =]
theorem antiSymmProdFlux_self (a : Fin m → ℝ) : antiSymmProdFlux gSym g a a = 0 := by ext c; simp

/-- Symmetric average product flux `(a, b, c) ↦ gSym a b c * ((g a c + g b c) / 2)` used in the
staggered subcell finite-volume representation of non-conservative product terms. -/
@[expose]
noncomputable def symmAvgProdFlux (a b : Fin m → ℝ) : Fin m → ℝ :=
  fun c ↦ gSym a b c * ((g a c + g b c) / 2)

theorem symmAvgProdFlux_def (a b : Fin m → ℝ) :
    symmAvgProdFlux gSym g a b = fun c ↦ gSym a b c * ((g a c + g b c) / 2) := rfl

@[simp, grind =]
theorem symmAvgProdFlux_apply (a b : Fin m → ℝ) (c : Fin m) :
    symmAvgProdFlux gSym g a b c = gSym a b c * ((g a c + g b c) / 2) := rfl

/-- Diagonal evaluation of `symmAvgProdFlux`. -/
@[grind =]
theorem symmAvgProdFlux_self (a : Fin m → ℝ) (c : Fin m) :
    symmAvgProdFlux gSym g a a c = gSym a a c * g a c := by rw [symmAvgProdFlux_apply]; ring

end ProductPair

/-- When `gSym` is symmetric on `Ω`, `antiSymmProdFlux gSym g` is skew-symmetric on `Ω`. -/
theorem antiSymmProdFlux_skew {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (hsym : IsSymmetricFlux Ω gSym)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) {a b : Fin m → ℝ} (ha : a ∈ Ω) (hb : b ∈ Ω) :
    antiSymmProdFlux gSym g a b = -antiSymmProdFlux gSym g b a := by
  ext c; rw [antiSymmProdFlux_apply, Pi.neg_apply, antiSymmProdFlux_apply, hsym.apply ha hb]; ring

/-- Predicate form of `antiSymmProdFlux_skew`. -/
theorem isSkewSymmetricFlux_antiSymmProdFlux {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (hsym : IsSymmetricFlux Ω gSym)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) : IsSkewSymmetricFlux Ω (antiSymmProdFlux gSym g) :=
  fun _ ha _ hb ↦ antiSymmProdFlux_skew hsym g ha hb

/-- Constant-coefficient consistency of `nonconsFluxDiffVolume` for `antiSymmProdFlux`: when
`1 ∈ F` and `gSym` is spatially constant `cVec`, `nonconsFluxDiffVolume` reduces to
`cVec c * (D *ᵥ (fun j ↦ g (u j) c)) i`. -/
theorem nonconsFluxDiffVolume_antiSymmProdFlux_const_gSym {N m : ℕ}
    {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (cVec : Fin m → ℝ)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ) (i : Fin N) (c : Fin m) :
    nonconsFluxDiffVolume D (antiSymmProdFlux (fun _ _ ↦ cVec) g) u i c =
      cVec c * (D *ᵥ (fun j ↦ g (u j) c)) i := by
  rw [nonconsFluxDiffVolume_apply_coord]
  simp_rw [show ∀ n : Fin N, D i n * antiSymmProdFlux (fun _ _ ↦ cVec) g (u i) (u n) c =
      cVec c * (D i n * g (u n) c) - cVec c * g (u i) c * D i n from fun n ↦ by
    rw [antiSymmProdFlux_apply]; ring, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hFSBP.row_sum_eq_zero h1 i, mul_zero, sub_zero]; rfl

/-- When `gSym` is symmetric on `Ω`, `symmAvgProdFlux gSym g` is also symmetric on `Ω`. -/
theorem isSymmetricFlux_symmAvgProdFlux {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (hsym : IsSymmetricFlux Ω gSym)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) : IsSymmetricFlux Ω (symmAvgProdFlux gSym g) :=
  fun a ha b hb ↦ by
    ext c; rw [symmAvgProdFlux_apply, symmAvgProdFlux_apply, hsym.apply ha hb, add_comm (g a c)]

end ProductFluxes

/-! ### 3. Staggered Subcell Fluxes and Staggered Telescoping Theorem -/

section StaggeredTelescoping

section StaggeredRight

variable {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
  (fVol gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin m → ℝ))
  (fSurfR gSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ)

/-- Right staggered subcell numerical flux associated with node `j : Fin N`: at `j + 1 < N`,
combines `subcellFlux p D fVol u j c` with
`subcellFlux p D (symmAvgProdFlux gSym g) u j c - g (u j) c * subcellFlux p D gSym u j c`;
at `j = N - 1`, returns `fSurfR c + (2⁻¹ : ℝ) * gSurfR c`. -/
@[expose]
noncomputable def staggeredRightFlux (j : Fin N) (c : Fin m) : ℝ :=
  if j.val + 1 < N then subcellFlux p D fVol u j c +
    (subcellFlux p D (symmAvgProdFlux gSym g) u j c - g (u j) c * subcellFlux p D gSym u j c)
  else fSurfR c + (2⁻¹ : ℝ) * gSurfR c

theorem staggeredRightFlux_def (j : Fin N) (c : Fin m) :
    staggeredRightFlux p D fVol gSym g fSurfR gSurfR u j c = if j.val + 1 < N then
      subcellFlux p D fVol u j c + (subcellFlux p D (symmAvgProdFlux gSym g) u j c -
        g (u j) c * subcellFlux p D gSym u j c) else fSurfR c + (2⁻¹ : ℝ) * gSurfR c := rfl

/-- Explicit evaluation of `staggeredRightFlux` when `j.1 + 1 < N`. -/
theorem staggeredRightFlux_of_lt {j : Fin N} (hj : j.val + 1 < N) (c : Fin m) :
    staggeredRightFlux p D fVol gSym g fSurfR gSurfR u j c =
      subcellFlux p D fVol u j c + (subcellFlux p D (symmAvgProdFlux gSym g) u j c -
        g (u j) c * subcellFlux p D gSym u j c) := by simp [staggeredRightFlux_def, hj]

end StaggeredRight

/-- Explicit evaluation of `staggeredRightFlux` at the right boundary node `N - 1` (`0 < N`). -/
theorem staggeredRightFlux_last {N m : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (fVol gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (fSurfR gSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) :
    staggeredRightFlux p D fVol gSym g fSurfR gSurfR u ⟨N - 1, by omega⟩ =
      fSurfR + (2⁻¹ : ℝ) • gSurfR := by
  ext c; simp [staggeredRightFlux_def, show ¬ (N - 1 + 1 < N) by omega]

section StaggeredLeft

variable {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
  (fVol gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin m → ℝ))
  (fSurfL gSurfL : Fin m → ℝ) (u : Fin N → Fin m → ℝ)

/-- Left staggered subcell numerical flux associated with node `j : Fin N`: for `0 < j`, combines
`subcellFlux p D fVol u ⟨j.1 - 1, _⟩ c` with the non-conservative staggered flux evaluated at
`g (u j)`; at `j = 0`, returns `fSurfL c + (2⁻¹ : ℝ) * gSurfL c`. -/
@[expose]
noncomputable def staggeredLeftFlux (j : Fin N) (c : Fin m) : ℝ :=
  if h : 0 < j.val then subcellFlux p D fVol u ⟨j.val - 1, by omega⟩ c +
    (subcellFlux p D (symmAvgProdFlux gSym g) u ⟨j.val - 1, by omega⟩ c -
      g (u j) c * subcellFlux p D gSym u ⟨j.val - 1, by omega⟩ c)
  else fSurfL c + (2⁻¹ : ℝ) * gSurfL c

theorem staggeredLeftFlux_def (j : Fin N) (c : Fin m) :
    staggeredLeftFlux p D fVol gSym g fSurfL gSurfL u j c = if h : 0 < j.val then
      subcellFlux p D fVol u ⟨j.val - 1, by omega⟩ c +
        (subcellFlux p D (symmAvgProdFlux gSym g) u ⟨j.val - 1, by omega⟩ c -
          g (u j) c * subcellFlux p D gSym u ⟨j.val - 1, by omega⟩ c)
    else fSurfL c + (2⁻¹ : ℝ) * gSurfL c := rfl

/-- Explicit evaluation of `staggeredLeftFlux` when `0 < j.1`. -/
theorem staggeredLeftFlux_of_pos {j : Fin N} (hj : 0 < j.val) (c : Fin m) :
    staggeredLeftFlux p D fVol gSym g fSurfL gSurfL u j c =
      subcellFlux p D fVol u ⟨j.val - 1, by omega⟩ c +
        (subcellFlux p D (symmAvgProdFlux gSym g) u ⟨j.val - 1, by omega⟩ c -
          g (u j) c * subcellFlux p D gSym u ⟨j.val - 1, by omega⟩ c) := by
  simp [staggeredLeftFlux_def, hj]

end StaggeredLeft

/-- Explicit evaluation of `staggeredLeftFlux` at the left boundary node `0` (`0 < N`). -/
theorem staggeredLeftFlux_zero {N m : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (fVol gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (fSurfL gSurfL : Fin m → ℝ) (u : Fin N → Fin m → ℝ) :
    staggeredLeftFlux p D fVol gSym g fSurfL gSurfL u ⟨0, hN⟩ =
      fSurfL + (2⁻¹ : ℝ) • gSurfL := by ext c; simp [staggeredLeftFlux_def]

private lemma subcellFlux_nc_const {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : Fin m → ℝ) (i : Fin N) (c : Fin m) :
    subcellFlux p D (symmAvgProdFlux gSym g) (fun _ ↦ u₀) i c =
      g u₀ c * subcellFlux p D gSym (fun _ ↦ u₀) i c := by
  simp only [subcellFlux_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symmAvgProdFlux_self,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section StaggeredConst

variable {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
  {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)}
  {fVol gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (g : (Fin m → ℝ) → (Fin m → ℝ))

/-- Consistency of `staggeredRightFlux` on a uniform state `fun _ ↦ u₀ ∈ Ω` at every interior
subcell interface `j + 1 < N`. -/
theorem staggeredRightFlux_const (fSurfR gSurfR : Fin m → ℝ) (hN : 2 ≤ N)
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hcons : IsConsistentFlux Ω f fVol) {u₀ : Fin m → ℝ} (hu : u₀ ∈ Ω)
    {j : Fin N} (hj : j.val + 1 < N) :
    staggeredRightFlux p D fVol gSym g fSurfR gSurfR (fun _ ↦ u₀) j = f u₀ := by
  ext c; rw [staggeredRightFlux_of_lt _ _ _ _ _ _ _ _ hj,
    subcellFlux_const hN hFSBP h1 hcons hu (by omega), subcellFlux_nc_const, sub_self, add_zero]

/-- Consistency of `staggeredLeftFlux` on a uniform state `fun _ ↦ u₀ ∈ Ω` at every subcell
interface `0 < j`. -/
theorem staggeredLeftFlux_const (fSurfL gSurfL : Fin m → ℝ) (hN : 2 ≤ N)
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hcons : IsConsistentFlux Ω f fVol) {u₀ : Fin m → ℝ} (hu : u₀ ∈ Ω)
    {j : Fin N} (hj : 0 < j.val) :
    staggeredLeftFlux p D fVol gSym g fSurfL gSurfL (fun _ ↦ u₀) j = f u₀ := by
  ext c; have := j.isLt; rw [staggeredLeftFlux_of_pos _ _ _ _ _ _ _ _ hj,
    subcellFlux_const hN hFSBP h1 hcons hu (by dsimp; omega), subcellFlux_nc_const, sub_self,
    add_zero]

end StaggeredConst

private lemma subcellFlux_symmAvg_sub {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (i j : Fin N) (c : Fin m) :
    subcellFlux p D (symmAvgProdFlux gSym g) u i c - g (u j) c * subcellFlux p D gSym u i c =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val),
        ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ i.val < l.val),
          stiffnessMatrix p D k l * gSym (u k) (u l) c *
            (g (u k) c + g (u l) c - 2 * g (u j) c) := by
  simp only [subcellFlux_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [symmAvgProdFlux_apply]; ring

section StaggeredHelpers

variable {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}

private lemma sum_subcell_diff (A : Fin N → Fin N → ℝ) {j : Fin N} (hj0 : 0 < j.val) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ (⟨j.val - 1, by omega⟩ : Fin N).val),
        ∑ l ∈ Finset.univ.filter
          (fun l : Fin N ↦ (⟨j.val - 1, by omega⟩ : Fin N).val < l.val), A k l) -
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val),
        ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ j.val < l.val), A k l) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < j.val), A k j) -
        ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ j.val < l.val), A j l := by
  let sLt := Finset.univ.filter fun k : Fin N ↦ k.val < j.val
  let sGt := Finset.univ.filter fun l : Fin N ↦ j.val < l.val
  have hLe : Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val) = insert j sLt := by
    ext k; simp [sLt, Fin.ext_iff]; omega
  have hLeP : Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val - 1) = sLt := by
    ext k; simp [sLt]; omega
  have hGtP : Finset.univ.filter (fun l : Fin N ↦ j.val - 1 < l.val) = insert j sGt := by
    ext l; simp [sGt, Fin.ext_iff]; omega
  dsimp only; rw [hLeP, hLe, Finset.sum_insert (by simp [sLt] : j ∉ sLt)]
  simp_rw [hGtP, Finset.sum_insert (by simp [sGt] : j ∉ sGt), Finset.sum_add_distrib]; ring

private lemma univ_eq_insert_zero (hN : 2 ≤ N) : (Finset.univ : Finset (Fin N)) =
    insert ⟨0, by omega⟩ (Finset.univ.filter fun l : Fin N ↦ 0 < l.val) := by
  ext l; simp [Fin.ext_iff]; omega

private lemma filter_le_zero (hN : 2 ≤ N) :
    Finset.univ.filter (fun k : Fin N ↦ k.val ≤ 0) = {⟨0, by omega⟩} := by
  ext k; simp [Fin.ext_iff]

private lemma univ_eq_insert_last (hN : 2 ≤ N) : (Finset.univ : Finset (Fin N)) =
    insert ⟨N - 1, by omega⟩ (Finset.univ.filter fun k : Fin N ↦ k.val ≤ N - 1 - 1) := by
  ext k; simp [Fin.ext_iff]; omega

private lemma filter_gt_pred_last (hN : 2 ≤ N) :
    Finset.univ.filter (fun l : Fin N ↦ N - 1 - 1 < l.val) = {⟨N - 1, by omega⟩} := by
  ext l; simp [Fin.ext_iff]; omega

private lemma ne_last_of_mem_le_pred (hN : 2 ≤ N) {k : Fin N}
    (hk : k ∈ Finset.univ.filter fun k : Fin N ↦ k.val ≤ N - 1 - 1) : k ≠ ⟨N - 1, by omega⟩ :=
  fun h ↦ by
    have := (Finset.mem_filter.mp hk).2
    have : k.val = N - 1 := congrArg Fin.val h
    omega

private lemma conservative_rhs_zero (Ω : Set (Fin m → ℝ)) {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (fSurfL fSurfR : Fin m → ℝ)
    {u : Fin N → Fin m → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hcons : IsConsistentFlux Ω f fVol) (hu : ∀ k, u k ∈ Ω) (c : Fin m) :
    p ⟨0, by omega⟩ * (-fluxDiffVolume D fVol u ⟨0, by omega⟩ c +
        boundaryPenalty p f fSurfL fSurfR u ⟨0, by omega⟩ c) =
      fSurfL c - subcellFlux p D fVol u ⟨0, by omega⟩ c := by
  rw [mul_add, boundaryPenalty_zero hN, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (hFSBP.weight_pos ⟨0, by omega⟩).ne', one_mul, mul_neg,
    fluxDiffVolume_apply_coord, Finset.mul_sum]
  conv_lhs => rw [univ_eq_insert_zero hN, Finset.sum_insert (by simp : (⟨0, by omega⟩ : Fin N) ∉ _)]
  rw [subcellFlux_def, Finset.sum_apply, filter_le_zero hN, Finset.sum_singleton, Finset.sum_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul, show ∀ n : Fin N, p ⟨0, by omega⟩ *
      (2 * D ⟨0, by omega⟩ n * fVol (u ⟨0, by omega⟩) (u n) c) =
    2 * stiffnessMatrix p D ⟨0, by omega⟩ n * fVol (u ⟨0, by omega⟩) (u n) c from fun n ↦ by
      rw [stiffnessMatrix_apply]; ring]
  rw [hFSBP.stiffness_diag_zero hN, hcons.apply (hu ⟨0, by omega⟩)]; ring

private lemma conservative_rhs_last (Ω : Set (Fin m → ℝ)) {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (fSurfL fSurfR : Fin m → ℝ)
    {u : Fin N → Fin m → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hcons : IsConsistentFlux Ω f fVol) (hsymF : IsSymmetricFlux Ω fVol)
    (hu : ∀ k, u k ∈ Ω) (c : Fin m) :
    p ⟨N - 1, by omega⟩ * (-fluxDiffVolume D fVol u ⟨N - 1, by omega⟩ c +
        boundaryPenalty p f fSurfL fSurfR u ⟨N - 1, by omega⟩ c) =
      subcellFlux p D fVol u ⟨N - 1 - 1, by omega⟩ c - fSurfR c := by
  rw [mul_add, boundaryPenalty_last hN, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (hFSBP.weight_pos ⟨N - 1, by omega⟩).ne', one_mul, mul_neg,
    fluxDiffVolume_apply_coord, Finset.mul_sum]
  conv_lhs => rw [univ_eq_insert_last hN,
    Finset.sum_insert (by simp; omega : (⟨N - 1, by omega⟩ : Fin N) ∉ _)]
  rw [show p ⟨N - 1, by omega⟩ * (2 * D ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ *
        fVol (u ⟨N - 1, by omega⟩) (u ⟨N - 1, by omega⟩) c) =
      2 * stiffnessMatrix p D ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ *
        fVol (u ⟨N - 1, by omega⟩) (u ⟨N - 1, by omega⟩) c by rw [stiffnessMatrix_apply]; ring,
    hFSBP.stiffness_diag_last hN, hcons.apply (hu ⟨N - 1, by omega⟩), subcellFlux_def,
    Finset.sum_apply, show ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ N - 1 - 1),
      p ⟨N - 1, by omega⟩ * (2 * D ⟨N - 1, by omega⟩ k * fVol (u ⟨N - 1, by omega⟩) (u k) c) =
      -∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ N - 1 - 1),
        (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ N - 1 - 1 < l.val),
          (2 * stiffnessMatrix p D k l) • fVol (u k) (u l)) c from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.sum_apply, filter_gt_pred_last hN, Finset.sum_singleton, Pi.smul_apply,
          smul_eq_mul, show p ⟨N - 1, by omega⟩ * (2 * D ⟨N - 1, by omega⟩ k *
              fVol (u ⟨N - 1, by omega⟩) (u k) c) =
            2 * stiffnessMatrix p D ⟨N - 1, by omega⟩ k * fVol (u ⟨N - 1, by omega⟩) (u k) c by
            rw [stiffnessMatrix_apply]; ring,
          hFSBP.stiffness_skew_of_ne hN (ne_last_of_mem_le_pred hN hk).symm,
          hsymF.apply (hu k) (hu ⟨N - 1, by omega⟩)]; ring]; ring

private lemma noncons_rhs_zero {gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (gSurfL gSurfR : Fin m → ℝ) {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (c : Fin m) :
    p ⟨0, by omega⟩ * (-nonconsFluxDiffVolume D (antiSymmProdFlux gSym g) u ⟨0, by omega⟩ c +
        nonconsBoundaryPenalty p gSurfL gSurfR ⟨0, by omega⟩ c) =
      (2⁻¹ : ℝ) * gSurfL c - (subcellFlux p D (symmAvgProdFlux gSym g) u ⟨0, by omega⟩ c -
        g (u ⟨0, by omega⟩) c * subcellFlux p D gSym u ⟨0, by omega⟩ c) := by
  rw [mul_add, nonconsBoundaryPenalty_zero hN, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hFSBP.weight_pos ⟨0, by omega⟩).ne', one_mul,
    mul_neg, nonconsFluxDiffVolume_apply_coord, Finset.mul_sum, subcellFlux_symmAvg_sub,
    filter_le_zero hN, Finset.sum_singleton]
  conv_lhs => rw [univ_eq_insert_zero hN, Finset.sum_insert (by simp : (⟨0, by omega⟩ : Fin N) ∉ _),
    antiSymmProdFlux_self, Pi.zero_apply, mul_zero, mul_zero, zero_add]
  simp_rw [show ∀ l : Fin N, p ⟨0, by omega⟩ *
      (D ⟨0, by omega⟩ l * antiSymmProdFlux gSym g (u ⟨0, by omega⟩) (u l) c) =
    stiffnessMatrix p D ⟨0, by omega⟩ l * gSym (u ⟨0, by omega⟩) (u l) c *
      (g (u ⟨0, by omega⟩) c + g (u l) c - 2 * g (u ⟨0, by omega⟩) c) from fun l ↦ by
    rw [antiSymmProdFlux_apply, stiffnessMatrix_apply]; ring]; ring

private lemma noncons_rhs_last (Ω : Set (Fin m → ℝ))
    {gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (g : (Fin m → ℝ) → (Fin m → ℝ))
    (gSurfL gSurfR : Fin m → ℝ) {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (hsymG : IsSymmetricFlux Ω gSym)
    (hu : ∀ k, u k ∈ Ω) (c : Fin m) :
    p ⟨N - 1, by omega⟩ * (-nonconsFluxDiffVolume D (antiSymmProdFlux gSym g) u
        ⟨N - 1, by omega⟩ c + nonconsBoundaryPenalty p gSurfL gSurfR ⟨N - 1, by omega⟩ c) =
      (subcellFlux p D (symmAvgProdFlux gSym g) u ⟨N - 1 - 1, by omega⟩ c -
          g (u ⟨N - 1, by omega⟩) c * subcellFlux p D gSym u ⟨N - 1 - 1, by omega⟩ c) -
        (2⁻¹ : ℝ) * gSurfR c := by
  rw [mul_add, nonconsBoundaryPenalty_last hN, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hFSBP.weight_pos ⟨N - 1, by omega⟩).ne',
    one_mul, mul_neg, nonconsFluxDiffVolume_apply_coord, Finset.mul_sum, subcellFlux_symmAvg_sub]
  simp_rw [filter_gt_pred_last hN, Finset.sum_singleton]
  conv_lhs => rw [univ_eq_insert_last hN,
    Finset.sum_insert (by simp; omega : (⟨N - 1, by omega⟩ : Fin N) ∉ _),
    antiSymmProdFlux_self, Pi.zero_apply, mul_zero, mul_zero, zero_add]
  rw [show ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ N - 1 - 1), p ⟨N - 1, by omega⟩ *
        (D ⟨N - 1, by omega⟩ k * antiSymmProdFlux gSym g (u ⟨N - 1, by omega⟩) (u k) c) =
      -∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ N - 1 - 1),
        stiffnessMatrix p D k ⟨N - 1, by omega⟩ * gSym (u k) (u ⟨N - 1, by omega⟩) c *
          (g (u k) c + g (u ⟨N - 1, by omega⟩) c - 2 * g (u ⟨N - 1, by omega⟩) c) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [show p ⟨N - 1, by omega⟩ * (D ⟨N - 1, by omega⟩ k *
            antiSymmProdFlux gSym g (u ⟨N - 1, by omega⟩) (u k) c) =
          stiffnessMatrix p D ⟨N - 1, by omega⟩ k * gSym (u ⟨N - 1, by omega⟩) (u k) c *
            (g (u k) c - g (u ⟨N - 1, by omega⟩) c) by
          rw [antiSymmProdFlux_apply, stiffnessMatrix_apply]; ring,
        hFSBP.stiffness_skew_of_ne hN (ne_last_of_mem_le_pred hN hk).symm,
        hsymG.apply (hu ⟨N - 1, by omega⟩) (hu k)]; ring]; ring

private lemma noncons_rhs_interior (Ω : Set (Fin m → ℝ))
    {gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (g : (Fin m → ℝ) → (Fin m → ℝ))
    (gSurfL gSurfR : Fin m → ℝ) {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (hsymG : IsSymmetricFlux Ω gSym)
    (hu : ∀ k, u k ∈ Ω) {j : Fin N} (hj0 : 0 < j.val) (hjN : j.val < N - 1) (c : Fin m) :
    p j * (-nonconsFluxDiffVolume D (antiSymmProdFlux gSym g) u j c +
        nonconsBoundaryPenalty p gSurfL gSurfR j c) =
      (subcellFlux p D (symmAvgProdFlux gSym g) u ⟨j.val - 1, by omega⟩ c -
          g (u j) c * subcellFlux p D gSym u ⟨j.val - 1, by omega⟩ c) -
        (subcellFlux p D (symmAvgProdFlux gSym g) u j c -
          g (u j) c * subcellFlux p D gSym u j c) := by
  let A : Fin N → Fin N → ℝ := fun k l ↦
    stiffnessMatrix p D k l * gSym (u k) (u l) c * (g (u k) c + g (u l) c - 2 * g (u j) c)
  let sLt := Finset.univ.filter fun k : Fin N ↦ k.val < j.val
  let sGt := Finset.univ.filter fun l : Fin N ↦ j.val < l.val
  have huniv : (Finset.univ : Finset (Fin N)) = insert j (sLt ∪ sGt) := by
    ext n; simp [sLt, sGt, Fin.ext_iff]; omega
  have hdisj : Disjoint sLt sGt := Finset.disjoint_left.mpr fun n h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [nonconsBoundaryPenalty_interior p gSurfL gSurfR hj0 hjN, Pi.zero_apply, add_zero,
    subcellFlux_symmAvg_sub, subcellFlux_symmAvg_sub, sum_subcell_diff A hj0, mul_neg,
    nonconsFluxDiffVolume_apply_coord, Finset.mul_sum, ← Finset.sum_neg_distrib]
  conv_lhs => rw [huniv, Finset.sum_insert (by simp [sLt, sGt] : j ∉ sLt ∪ sGt),
    Finset.sum_union hdisj, antiSymmProdFlux_self, Pi.zero_apply, mul_zero, mul_zero, neg_zero,
    zero_add]
  rw [show ∑ k ∈ sLt, -(p j * (D j k * antiSymmProdFlux gSym g (u j) (u k) c)) =
      ∑ k ∈ sLt, A k j from Finset.sum_congr rfl fun k hk ↦ by
    have hkj : k ≠ j := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hk).2)
    rw [show -(p j * (D j k * antiSymmProdFlux gSym g (u j) (u k) c)) =
        -(stiffnessMatrix p D j k) * gSym (u j) (u k) c * (g (u k) c - g (u j) c) by
      rw [antiSymmProdFlux_apply, stiffnessMatrix_apply]; ring,
      hFSBP.stiffness_skew_of_ne hN hkj, hsymG.apply (hu j) (hu k)]; simp only [A]; ring]
  rw [show ∑ l ∈ sGt, -(p j * (D j l * antiSymmProdFlux gSym g (u j) (u l) c)) =
      -(∑ l ∈ sGt, A j l) from by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [A, stiffnessMatrix_apply, antiSymmProdFlux_apply]; ring]; rw [sub_eq_add_neg]

end StaggeredHelpers

/-- **Staggered telescoping theorem** (Rueda-Ramírez et al. / Artiano–Knoth–Spichtinger–Ranocha):
for every diagonal-norm FSBP operator on `2 ≤ N` nodes, consistent symmetric conservative two-point
flux `fVol`, and symmetric `gSym`, the `p j`-weighted semi-discrete right-hand side
`nonconsFluxDiffRHS` with `antiSymmProdFlux gSym g` telescopes at **every** node `j : Fin N`
(left boundary `j = 0`, interior `0 < j < N - 1`, and right boundary `j = N - 1`) as
`staggeredLeftFlux ... j - staggeredRightFlux ... j`. -/
theorem staggered_telescoping {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (fSurfL fSurfR gSurfL gSurfR : Fin m → ℝ)
    {u : Fin N → Fin m → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hcons : IsConsistentFlux Ω f fVol) (hsymF : IsSymmetricFlux Ω fVol)
    (hsymG : IsSymmetricFlux Ω gSym) (hu : ∀ k, u k ∈ Ω) (j : Fin N) :
    p j • nonconsFluxDiffRHS p D f fVol (antiSymmProdFlux gSym g)
        fSurfL fSurfR gSurfL gSurfR u j =
      staggeredLeftFlux p D fVol gSym g fSurfL gSurfL u j -
        staggeredRightFlux p D fVol gSym g fSurfR gSurfR u j := by
  ext c; rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [show p j * nonconsFluxDiffRHS p D f fVol (antiSymmProdFlux gSym g)
        fSurfL fSurfR gSurfL gSurfR u j c =
      p j * (-fluxDiffVolume D fVol u j c + boundaryPenalty p f fSurfL fSurfR u j c) +
        p j * (-nonconsFluxDiffVolume D (antiSymmProdFlux gSym g) u j c +
          nonconsBoundaryPenalty p gSurfL gSurfR j c) by
    rw [nonconsFluxDiffRHS_apply, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring]
  by_cases hj0 : j.val = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, conservative_rhs_zero Ω fSurfL fSurfR hN hFSBP
        hcons hu c, noncons_rhs_zero g gSurfL gSurfR hN hFSBP c, show staggeredLeftFlux p D fVol
        gSym g fSurfL gSurfL u ⟨0, by omega⟩ c = fSurfL c + (2⁻¹ : ℝ) * gSurfL c by
        simp [staggeredLeftFlux_def], staggeredRightFlux_of_lt _ _ _ _ _ _ _ _ (by dsimp; omega)]
    ring
  · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
    by_cases hjN : j.val = N - 1
    · rw [show j = ⟨N - 1, by omega⟩ from Fin.ext hjN, conservative_rhs_last Ω fSurfL fSurfR hN
          hFSBP hcons hsymF hu c, noncons_rhs_last Ω g gSurfL gSurfR hN hFSBP hsymG hu c,
        staggeredLeftFlux_of_pos _ _ _ _ _ _ _ _ (by dsimp; omega), show staggeredRightFlux p D
          fVol gSym g fSurfR gSurfR u ⟨N - 1, by omega⟩ c = fSurfR c + (2⁻¹ : ℝ) * gSurfR c by
          simp [staggeredRightFlux_def, show ¬ (N - 1 + 1 < N) by omega]]; ring
    · have hj_ltN : j.val < N - 1 := lt_of_le_of_ne (Nat.le_pred_of_lt j.isLt) hjN
      rw [show p j * (-fluxDiffVolume D fVol u j c + boundaryPenalty p f fSurfL fSurfR u j c) =
            subcellFlux p D fVol u ⟨j.val - 1, by omega⟩ c - subcellFlux p D fVol u j c by
          rw [boundaryPenalty_interior p f fSurfL fSurfR u hj_pos hj_ltN, Pi.zero_apply, add_zero,
            mul_neg, ← smul_eq_mul, ← Pi.smul_apply, telescoping_interior hN hFSBP hsymF hu hj_pos
            hj_ltN, Pi.sub_apply]; ring, noncons_rhs_interior Ω g gSurfL gSurfR hN hFSBP hsymG hu
          hj_pos hj_ltN c, staggeredLeftFlux_of_pos _ _ _ _ _ _ _ _ hj_pos,
        staggeredRightFlux_of_lt _ _ _ _ _ _ _ _ (by omega)]; ring

end StaggeredTelescoping

/-! ### 4. Non-Conservative SBP Contraction Identities -/

section NonconsContraction

private lemma sum_stiffness_col_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (j : Fin N) :
    ∑ i : Fin N, stiffnessMatrix p D i j = sbpBoundaryOp N j j := by
  have hsub : ∀ i : Fin N,
      stiffnessMatrix p D i j = sbpBoundaryOp N i j - stiffnessMatrix p D j i := fun i ↦ by
    have hij := congr_fun (congr_fun hFSBP.sbp_eq i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply] at hij; linarith
  simp_rw [hsub, Finset.sum_sub_distrib, hFSBP.stiffness_row_sum_eq_zero h1 j, sub_zero]
  rw [Finset.sum_eq_single j (fun _ _ hij ↦ sbpBoundaryOp_apply_of_ne hN hij)
    (fun h ↦ absurd (Finset.mem_univ j) h)]

/-- **Non-conservative SBP contraction identity**: for any diagonal-norm FSBP operator on `2 ≤ N`
nodes, skew-symmetric fluctuation `gVol` on `Ω`, states `u k ∈ Ω`, and vector field
`w : Fin N → Fin m → ℝ`,
`∑ i, p i * (w i ⬝ᵥ nonconsFluxDiffVolume D gVol u i) =
  (2⁻¹ : ℝ) * ∑ i, ∑ j, stiffnessMatrix p D i j * ((w i + w j) ⬝ᵥ gVol (u i) (u j))`. -/
theorem sum_weight_mul_dotProduct_nonconsFluxDiffVolume {N m : ℕ}
    {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {Ω : Set (Fin m → ℝ)} {gVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : Fin N → Fin m → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hgSkew : IsSkewSymmetricFlux Ω gVol) (hu : ∀ k, u k ∈ Ω) (w : Fin N → Fin m → ℝ) :
    ∑ i : Fin N, p i * (w i ⬝ᵥ nonconsFluxDiffVolume D gVol u i) =
      (2⁻¹ : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        stiffnessMatrix p D i j * ((w i + w j) ⬝ᵥ gVol (u i) (u j)) := by
  let S := ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * (w i ⬝ᵥ gVol (u i) (u j))
  let T := ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * (w j ⬝ᵥ gVol (u i) (u j))
  have hL : ∑ i : Fin N, p i * (w i ⬝ᵥ nonconsFluxDiffVolume D gVol u i) = S :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [nonconsFluxDiffVolume_apply, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [dotProduct_smul, smul_eq_mul, stiffnessMatrix_apply]; ring
  have hswap : T = ∑ i : Fin N, ∑ j : Fin N,
      -(stiffnessMatrix p D j i * (w i ⬝ᵥ gVol (u i) (u j))) := by
    change (∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * (w j ⬝ᵥ gVol (u i) (u j))) = _
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hgSkew.apply (hu j) (hu i), dotProduct_neg]; ring
  have hST : S - T = 0 := by
    rw [show S - T = ∑ i : Fin N, ∑ j : Fin N, sbpBoundaryOp N i j * (w i ⬝ᵥ gVol (u i) (u j)) by
      dsimp only [S]; rw [hswap, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have hij := congr_fun (congr_fun hFSBP.sbp_eq i) j
          simp only [Matrix.add_apply, Matrix.transpose_apply] at hij
          linear_combination (w i ⬝ᵥ gVol (u i) (u j)) * hij]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; rw [hgSkew.self_eq_zero (hu i), dotProduct_zero, mul_zero]
      · rw [sbpBoundaryOp_apply_of_ne hN hij, zero_mul]
  have hRHS : ∑ i : Fin N, ∑ j : Fin N,
      stiffnessMatrix p D i j * ((w i + w j) ⬝ᵥ gVol (u i) (u j)) = S + T := by
    dsimp only [S, T]; simp_rw [add_dotProduct, mul_add, Finset.sum_add_distrib]
  rw [hL, hRHS]; linarith

section EntropyRHS

variable {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
  {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)} {F_ent : (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {fVol gVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
  {fSurfL fSurfR gSurfL gSurfR : Fin m → ℝ}

/-- Single-element SBP entropy contraction of `nonconsFluxDiffRHS` when `fVol` is
entropy-conservative (`IsEntropyConservativeFlux`) and `gVol` is skew-symmetric. -/
theorem sum_weight_mul_dotProduct_nonconsFluxDiffRHS {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hgSkew : IsSkewSymmetricFlux Ω gVol) (hu : ∀ i, u i ∈ Ω) :
    ∑ i : Fin N, p i * (w (u i) ⬝ᵥ
        nonconsFluxDiffRHS p D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i) =
      (fluxPotential f F_ent w (u ⟨N - 1, by omega⟩) -
          w (u ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotential f F_ent w (u ⟨0, by omega⟩) - w (u ⟨0, by omega⟩) ⬝ᵥ fSurfL) -
      (2⁻¹ : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        stiffnessMatrix p D i j * ((w (u i) + w (u j)) ⬝ᵥ gVol (u i) (u j)) +
      (2⁻¹ : ℝ) * (w (u ⟨0, by omega⟩) ⬝ᵥ gSurfL - w (u ⟨N - 1, by omega⟩) ⬝ᵥ gSurfR) := by
  have hsplit : ∑ i : Fin N, p i * (w (u i) ⬝ᵥ
        nonconsFluxDiffRHS p D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i) =
      (∑ i : Fin N, p i * (w (u i) ⬝ᵥ fluxDiffRHS p D f fVol fSurfL fSurfR u i)) -
        (∑ i : Fin N, p i * (w (u i) ⬝ᵥ nonconsFluxDiffVolume D gVol u i)) +
        ∑ i : Fin N, p i * (w (u i) ⬝ᵥ nonconsBoundaryPenalty p gSurfL gSurfR i) := by
    simp_rw [nonconsFluxDiffRHS_eq_fluxDiffRHS_add, dotProduct_add, dotProduct_sub, mul_add,
      mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, sum_weight_mul_dotProduct_fluxDiffRHS hN hFSBP h1 hEC hu,
    sum_weight_mul_dotProduct_nonconsFluxDiffVolume hN hFSBP hgSkew hu (fun i ↦ w (u i)),
    sum_weight_mul_dotProduct_nonconsBoundaryPenalty hN (fun i ↦ (hFSBP.weight_pos i).ne')
      gSurfL gSurfR (fun i ↦ w (u i))]

/-- Potential-form reduction of `sum_weight_mul_dotProduct_nonconsFluxDiffRHS`: when
`(w a + w b) ⬝ᵥ gVol a b = φ b - φ a` on `Ω`, the volume non-conservative contraction collapses
to `(2⁻¹ : ℝ) * (φ (u (N - 1)) - φ (u 0))`. -/
theorem sum_weight_mul_dotProduct_nonconsFluxDiffRHS_of_potential {φ : (Fin m → ℝ) → ℝ}
    {u : Fin N → Fin m → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hgSkew : IsSkewSymmetricFlux Ω gVol)
    (hpot : ∀ a ∈ Ω, ∀ b ∈ Ω, (w a + w b) ⬝ᵥ gVol a b = φ b - φ a) (hu : ∀ i, u i ∈ Ω) :
    ∑ i : Fin N, p i * (w (u i) ⬝ᵥ
        nonconsFluxDiffRHS p D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i) =
      (fluxPotential f F_ent w (u ⟨N - 1, by omega⟩) -
          w (u ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotential f F_ent w (u ⟨0, by omega⟩) - w (u ⟨0, by omega⟩) ⬝ᵥ fSurfL) -
      (2⁻¹ : ℝ) * (φ (u ⟨N - 1, by omega⟩) - φ (u ⟨0, by omega⟩)) +
      (2⁻¹ : ℝ) * (w (u ⟨0, by omega⟩) ⬝ᵥ gSurfL - w (u ⟨N - 1, by omega⟩) ⬝ᵥ gSurfR) := by
  rw [sum_weight_mul_dotProduct_nonconsFluxDiffRHS hN hFSBP h1 hEC hgSkew hu]
  suffices hQ_pot : ∑ i : Fin N, ∑ j : Fin N,
      stiffnessMatrix p D i j * ((w (u i) + w (u j)) ⬝ᵥ gVol (u i) (u j)) =
      φ (u ⟨N - 1, by omega⟩) - φ (u ⟨0, by omega⟩) by rw [hQ_pot]
  simp_rw [show ∀ i j : Fin N, stiffnessMatrix p D i j *
      ((w (u i) + w (u j)) ⬝ᵥ gVol (u i) (u j)) =
      stiffnessMatrix p D i j * φ (u j) - stiffnessMatrix p D i j * φ (u i) from
    fun i j ↦ by rw [hpot (u i) (hu i) (u j) (hu j), mul_sub], Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hFSBP.stiffness_row_sum_eq_zero h1, zero_mul, Finset.sum_const_zero,
    sub_zero, sum_stiffness_col_eq hN hFSBP h1]
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [Finset.sum_eq_add _ _ hne _ (by simp) (by simp)]
  · rw [sbpBoundaryOp_apply_zero_zero hN, sbpBoundaryOp_apply_last_last hN]; ring
  · intro j _ hnot
    have hj0 : 0 < j.val := by have : j.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h); omega
    have hjN : j.val < N - 1 := by have : j.val ≠ N - 1 := fun h ↦ hnot.2 (Fin.ext h); omega
    rw [sbpBoundaryOp_apply_interior hN hj0 hjN, zero_mul]

/-- Single-element semi-discrete entropy balance for `nonconsFluxDiffRHS` along a differentiable
trajectory `u` with entropy `S` and entropy variables `w`. -/
theorem hasDerivAt_discreteEntropy_nonconsFluxDiff {S : (Fin m → ℝ) → ℝ}
    {u : ℝ → Fin N → Fin m → ℝ} {t : ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hgSkew : IsSkewSymmetricFlux Ω gVol) (hu : ∀ i, u t i ∈ Ω)
    (hode : ∀ i, HasDerivAt (fun τ ↦ u τ i)
      (nonconsFluxDiffRHS p D f fVol gVol fSurfL fSurfR gSurfL gSurfR (u t) i) t)
    (hS : ∀ i, DifferentiableAt ℝ S (u t i))
    (hw : ∀ i v, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ discreteEntropy p S (u τ))
      ((fluxPotential f F_ent w (u t ⟨N - 1, by omega⟩) -
          w (u t ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotential f F_ent w (u t ⟨0, by omega⟩) - w (u t ⟨0, by omega⟩) ⬝ᵥ fSurfL) -
      (2⁻¹ : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        stiffnessMatrix p D i j * ((w (u t i) + w (u t j)) ⬝ᵥ gVol (u t i) (u t j)) +
      (2⁻¹ : ℝ) * (w (u t ⟨0, by omega⟩) ⬝ᵥ gSurfL -
        w (u t ⟨N - 1, by omega⟩) ⬝ᵥ gSurfR)) t := by
  rw [← sum_weight_mul_dotProduct_nonconsFluxDiffRHS hN hFSBP h1 hEC hgSkew hu
    (fSurfL := fSurfL) (fSurfR := fSurfR) (gSurfL := gSurfL) (gSurfR := gSurfR)]
  exact hasDerivAt_discreteEntropy hode hS hw

end EntropyRHS

end NonconsContraction

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses on `gllDiffMatrix 2` -/

section Witnesses

section GLLPos

variable (fSurfL fSurfR gSurfL gSurfR : Fin 1 → ℝ)

/-- Non-vacuity witness on `gllDiffMatrix 2` (`P = 2`, 3-node GLL SBP operator): staggered
telescoping holds at every node `j : Fin 3` for Burgers' EC conservative flux paired with a
non-linear symmetric-average coefficient and quadratic `g u _ := (u 0) ^ 2`. -/
theorem noncons_staggered_telescoping_gll_two (j : Fin 3) :
    let gSym : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun a b _ ↦ (a 0 + b 0) / 2
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun a _ ↦ (a 0) ^ 2
    let u : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 2]
    DiscontinuousGalerkin.gllRefWeights 2 j •
        nonconsFluxDiffRHS (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          burgersFlux burgersECFlux (antiSymmProdFlux gSym g) fSurfL fSurfR gSurfL gSurfR u j =
      staggeredLeftFlux (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          burgersECFlux gSym g fSurfL gSurfL u j -
        staggeredRightFlux (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          burgersECFlux gSym g fSurfR gSurfR u j := by
  dsimp only
  have hsymG : IsSymmetricFlux (Set.univ : Set (Fin 1 → ℝ))
      (fun (a b : Fin 1 → ℝ) (_ : Fin 1) ↦ (a 0 + b 0) / 2) := fun _ _ _ _ ↦ by ext _; ring
  exact staggered_telescoping (fun (a : Fin 1 → ℝ) (_ : Fin 1) ↦ (a 0) ^ 2) fSurfL fSurfR gSurfL
    gSurfR (by decide : 2 ≤ 3) isFSBPOperator_gll_two
    isEntropyConservativeFlux_burgersECFlux.isConsistent
    isEntropyConservativeFlux_burgersECFlux.isSymmetric hsymG (fun _ ↦ Set.mem_univ _) j

/-- Non-vacuity witness on `gllDiffMatrix 2` (`P = 2`, 3-node GLL SBP operator): the combined
Burgers EC + non-conservative SBP contraction holds on `Set.univ` with arbitrary surface terms. -/
theorem noncons_contraction_gll_two (u : Fin 3 → Fin 1 → ℝ) :
    let gSym : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun a b _ ↦ (a 0 + b 0) / 2
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun a _ ↦ (a 0) ^ 2
    let gVol := antiSymmProdFlux gSym g
    ∑ i : Fin 3, DiscontinuousGalerkin.gllRefWeights 2 i *
        (u i ⬝ᵥ nonconsFluxDiffRHS (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          burgersFlux burgersECFlux gVol fSurfL fSurfR gSurfL gSurfR u i) =
      (fluxPotential burgersFlux burgersEntropyFlux id (u 2) - u 2 ⬝ᵥ fSurfR) -
        (fluxPotential burgersFlux burgersEntropyFlux id (u 0) - u 0 ⬝ᵥ fSurfL) -
      (2⁻¹ : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2) i j *
          ((u i + u j) ⬝ᵥ gVol (u i) (u j)) +
      (2⁻¹ : ℝ) * (u 0 ⬝ᵥ gSurfL - u 2 ⬝ᵥ gSurfR) := by
  dsimp only
  have hsymG : IsSymmetricFlux (Set.univ : Set (Fin 1 → ℝ))
      (fun (a b : Fin 1 → ℝ) (_ : Fin 1) ↦ (a 0 + b 0) / 2) := fun _ _ _ _ ↦ by ext _; ring
  exact sum_weight_mul_dotProduct_nonconsFluxDiffRHS (by decide : 2 ≤ 3)
    isFSBPOperator_gll_two (const_mem_polySubmodule 2 1) isEntropyConservativeFlux_burgersECFlux
    (isSkewSymmetricFlux_antiSymmProdFlux hsymG (fun (a : Fin 1 → ℝ) (_ : Fin 1) ↦ (a 0) ^ 2))
    (fun _ ↦ Set.mem_univ _)

end GLLPos

/-- Sharpness witness for `IsSymmetricFlux Ω gSym`: when `gSym` is `(a, b) ↦ a`,
`antiSymmProdFlux gSym id` fails skew-symmetry on `Fin 1 → ℝ`. -/
theorem not_antiSymmProdFlux_skew_leftState :
    ¬ IsSkewSymmetricFlux Set.univ (antiSymmProdFlux (fun a (_ : Fin 1 → ℝ) ↦ a) id) := by
  intro hskew
  have h := congr_fun (hskew.apply (u := fun _ ↦ (0 : ℝ)) trivial (v := fun _ ↦ (1 : ℝ)) trivial) 0
  simp [antiSymmProdFlux_apply] at h

/-- Sharpness witness on `gllDiffMatrix 2`: when `gSym` is non-symmetric (`(a, b) ↦ a`), the
staggered telescoping identity fails at the right boundary node `j = 2`. -/
theorem not_staggered_telescoping_of_nonsym_gll_two :
    let gSym : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun a _ ↦ a
    let u : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1]
    DiscontinuousGalerkin.gllRefWeights 2 2 •
        nonconsFluxDiffRHS (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          0 0 (antiSymmProdFlux gSym id) 0 0 0 0 u 2 ≠
      staggeredLeftFlux (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          0 gSym id 0 0 u 2 -
        staggeredRightFlux (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          0 gSym id 0 0 u 2 := by
  dsimp only; intro heq; have hc := congr_fun heq (0 : Fin 1)
  let p : Fin 3 → ℝ := DiscontinuousGalerkin.gllRefWeights 2
  let D : Matrix (Fin 3) (Fin 3) ℝ := gllDiffMatrix 2
  let gSym : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun a _ ↦ a
  let u : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1]
  have hrow := isFSBPOperator_gll_two.stiffness_row_sum_eq_zero (const_mem_polySubmodule 2 1) 2
  have hdiag := isFSBPOperator_gll_two.stiffness_diag_last (by decide : 2 ≤ 3)
  have hw2 : (⟨3 - 1, by decide⟩ : Fin 3) = 2 := rfl
  rw [Fin.sum_univ_three] at hrow; rw [hw2] at hdiag
  have hLHS : (p 2 • nonconsFluxDiffRHS p D 0 0 (antiSymmProdFlux gSym id) 0 0 0 0 u 2) 0 =
      -2⁻¹ := by
    rw [Pi.smul_apply, smul_eq_mul, nonconsFluxDiffRHS_apply, Pi.add_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, ← hw2, boundaryPenalty_last (by decide : 2 ≤ 3),
      nonconsBoundaryPenalty_last (by decide : 2 ≤ 3), hw2, fluxDiffVolume_apply_coord,
      nonconsFluxDiffVolume_apply_coord]
    simp_rw [Fin.sum_univ_three]
    simp only [antiSymmProdFlux_apply, id_eq, Matrix.cons_val, Pi.zero_apply, sub_zero, smul_zero,
      mul_zero, neg_zero, add_zero, gSym, u]
    have h0 := (stiffnessMatrix_apply p D 2 0).symm
    have h1 := (stiffnessMatrix_apply p D 2 1).symm; linarith
  have hRHS : (staggeredLeftFlux p D 0 gSym id 0 0 u 2 -
      staggeredRightFlux p D 0 gSym id 0 0 u 2) 0 = 0 := by
    rw [Pi.sub_apply, staggeredLeftFlux_of_pos _ _ _ _ _ _ _ _ (by decide : 0 < (2 : Fin 3).val),
      show staggeredRightFlux p D 0 gSym id 0 0 u 2 (0 : Fin 1) = 0 by
        simp [staggeredRightFlux_def], sub_zero, subcellFlux_symmAvg_sub]
    have hle : (Finset.univ.filter fun k : Fin 3 ↦ k.val ≤ 1) = {0, 1} := by decide
    have hgt : (Finset.univ.filter fun l : Fin 3 ↦ 1 < l.val) = {2} := by decide
    simp [subcellFlux_def, hle, hgt, gSym, u]
  rw [hLHS, hRHS] at hc; norm_num at hc

/-- Sharpness witness on `gllDiffMatrix 2`: when `fVol` is not consistent with `f` (`f _ _ := 1`,
`fVol := 0`), the staggered telescoping identity fails at the left boundary node `j = 0`. -/
theorem not_staggered_telescoping_of_inconsistent_fVol_gll_two :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 1
    let u : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 0
    DiscontinuousGalerkin.gllRefWeights 2 0 •
        nonconsFluxDiffRHS (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          f 0 0 0 0 0 0 u 0 ≠
      staggeredLeftFlux (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          0 0 id 0 0 u 0 -
        staggeredRightFlux (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
          0 0 id 0 0 u 0 := by
  dsimp only; intro heq; have hc := congr_fun heq (0 : Fin 1)
  let p : Fin 3 → ℝ := DiscontinuousGalerkin.gllRefWeights 2
  let D : Matrix (Fin 3) (Fin 3) ℝ := gllDiffMatrix 2
  have hw0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hLHS : (p 0 • nonconsFluxDiffRHS p D (fun _ _ ↦ 1) 0 0 0 0 0 0 (fun _ _ ↦ 0) 0)
      (0 : Fin 1) = -1 := by
    rw [Pi.smul_apply, smul_eq_mul, nonconsFluxDiffRHS_apply, Pi.add_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, ← hw0, nonconsBoundaryPenalty_zero (by decide : 2 ≤ 3),
      boundaryPenalty_zero (by decide : 2 ≤ 3), hw0]
    simp only [fluxDiffVolume_apply_coord, nonconsFluxDiffVolume_apply_coord, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero, zero_add,
      add_zero, smul_zero, zero_sub, Pi.neg_apply]
    dsimp only [p]; rw [← mul_assoc, mul_inv_cancel₀ (isFSBPOperator_gll_two.weight_pos 0).ne',
      one_mul]
  have hRHS : (staggeredLeftFlux p D 0 0 (id (α := Fin 1 → ℝ)) 0 0 (fun _ _ ↦ 0) 0 -
      staggeredRightFlux p D 0 0 (id (α := Fin 1 → ℝ)) 0 0 (fun _ _ ↦ 0) 0) (0 : Fin 1) = 0 := by
    simp [staggeredLeftFlux_def, staggeredRightFlux_def, subcellFlux_def, symmAvgProdFlux_def]
  rw [hLHS, hRHS] at hc; norm_num at hc

/-- Sharpness witness on `gllDiffMatrix 2`: when `gVol` is not skew-symmetric (`gVol := 1`), the
non-conservative SBP contraction identity fails for `w i _ := gllRefNodes 2 i`. -/
theorem not_noncons_contraction_of_nonskew_gll_two :
    let gVol : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 1
    let w : Fin 3 → Fin 1 → ℝ := fun i _ ↦ gllRefNodes 2 i
    let u : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 0
    ∑ i : Fin 3, DiscontinuousGalerkin.gllRefWeights 2 i *
        (w i ⬝ᵥ nonconsFluxDiffVolume (gllDiffMatrix 2) gVol u i) ≠
      (2⁻¹ : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2) i j *
          ((w i + w j) ⬝ᵥ gVol (u i) (u j)) := by
  dsimp only; intro heq; have h1 := const_mem_polySubmodule 2 1
  let Q := stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
  let g1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let w0 : Fin 3 → Fin 1 → ℝ := fun i _ ↦ gllRefNodes 2 i
  have hLHS : ∑ i : Fin 3, DiscontinuousGalerkin.gllRefWeights 2 i *
      (w0 i ⬝ᵥ nonconsFluxDiffVolume (gllDiffMatrix 2) g1 (fun _ _ ↦ 0) i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [dotProduct, Fintype.sum_unique, Fin.default_eq_zero, nonconsFluxDiffVolume_apply_coord,
        ← Finset.sum_mul, mul_one, isFSBPOperator_gll_two.row_sum_eq_zero h1 i, mul_zero, mul_zero]
  have hRHS : (2⁻¹ : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      Q i j * ((w0 i + w0 j) ⬝ᵥ g1 (fun _ ↦ 0) (fun _ ↦ 0)) = 1 := by
    rw [show ∑ i : Fin 3, ∑ j : Fin 3, Q i j * ((w0 i + w0 j) ⬝ᵥ g1 (fun _ ↦ 0) (fun _ ↦ 0)) =
        ∑ j : Fin 3, (∑ i : Fin 3, Q i j) * gllRefNodes 2 j by
      simp_rw [show ∀ i j : Fin 3, Q i j * ((w0 i + w0 j) ⬝ᵥ g1 (fun _ ↦ 0) (fun _ ↦ 0)) =
          gllRefNodes 2 i * Q i j + Q i j * gllRefNodes 2 j from fun i j ↦ by
        simp [dotProduct, w0, g1]; ring, Finset.sum_add_distrib]
      rw [show ∑ i : Fin 3, ∑ j : Fin 3, gllRefNodes 2 i * Q i j = 0 from
        Finset.sum_eq_zero fun i _ ↦ by
          rw [← Finset.mul_sum]; dsimp only [Q]
          rw [isFSBPOperator_gll_two.stiffness_row_sum_eq_zero h1 i, mul_zero], zero_add,
        Finset.sum_comm]; simp_rw [← Finset.sum_mul]]
    dsimp only [Q]; simp_rw [sum_stiffness_col_eq (by decide : 2 ≤ 3) isFSBPOperator_gll_two h1,
      sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 3)]
    rw [Fin.sum_univ_three, gllRefNodes_zero 2, show (2 : Fin 3) = Fin.last 2 from rfl,
      gllRefNodes_last (P := 2) (by decide : 1 ≤ 2)]; simp; norm_num
  rw [hLHS, hRHS] at heq; norm_num at heq

end Witnesses

end NumericalAnalysis.SummationByParts
