module

public import PaperLib.Analysis.HarmonicAnalysis.DunklCalculus.Basic

/-!
# Dunkl Laplacian, Euler Operator, and Deformed Angular Momentum

Second-order and rotational operator algebra of coordinate-reflection (`ℤ₂ᵈ`) Dunkl calculus in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)`: the Dunkl Laplacian `Δ_μ = ∑ i, D_i²`, Dunkl
Euler operator `E_μ = ∑ i, X_i D_i`, classical Euler operator `E_0 = ∑ i, X_i ∂_i`, weighted
reflection sum `S_μ = ∑ i, μ_i R_i`, deformed angular momentum `J_{ij} = -i (X_i D_j - X_j D_i)`,
and squared angular momentum `J² = (1 / 2) ∑ i, ∑ j, J_{ij}²`, proved under standard Lean axioms.

## Main declarations

- `DunklCalculus.dunklLaplacian`, `DunklCalculus.dunklEuler`, `DunklCalculus.classicalEuler`,
  `DunklCalculus.reflSum`, `DunklCalculus.totalMultiplicity`, `DunklCalculus.dunklAngular`,
  `DunklCalculus.dunklAngularSq`.
- `DunklCalculus.dunklOp_sq_eq`, `DunklCalculus.dunklLaplacian_apply`,
  `DunklCalculus.dunklEuler_eq_classicalEuler_add_sub_reflSum`,
  `DunklCalculus.dunklOp_mul_dunklEuler_add_reflSum`,
  `DunklCalculus.commutatorOp_dunklLaplacian_radialOp`,
  `DunklCalculus.commutatorOp_dunklLaplacian_radialInvOp`,
  `DunklCalculus.commutatorOp_dunklAngular_dunklAngular`, `DunklCalculus.dunklAngularSq_eq`.

## References

* Christiane Quesne, *Dynamical and invariance algebras of the $d$-dimensional Dunkl-Coulomb
  problem*, arXiv:2410.07862 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace DunklCalculus

open QuantumInformation

/-! ### Dunkl Laplacian, Euler Operator, Reflection Sum, and Angular Momentum -/

section Definitions
variable {d : ℕ} (μ : Fin d → ℝ)

/-- The Dunkl Laplacian `Δ_μ = ∑ i, D_i²` in `Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)`. -/
def dunklLaplacian : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ∑ i : Fin d, dunklOp μ i ^ 2

/-- Definitional expansion `Δ_μ = ∑ i, D_i²` of `dunklLaplacian`. -/
theorem dunklLaplacian_def : dunklLaplacian μ = ∑ i : Fin d, dunklOp μ i ^ 2 := by rfl

@[simp] theorem dunklLaplacian_zero_param (d : ℕ) :
    dunklLaplacian (0 : Fin d → ℝ) = ∑ i : Fin d, partialOp d i ^ 2 := by
  simp [dunklLaplacian_def]

/-- The Dunkl Euler operator `E_μ = ∑ i, X_i D_i` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)`. -/
def dunklEuler : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ∑ i : Fin d, coordOp d i * dunklOp μ i

/-- Definitional expansion `E_μ = ∑ i, X_i D_i` of `dunklEuler`. -/
theorem dunklEuler_def : dunklEuler μ = ∑ i : Fin d, coordOp d i * dunklOp μ i := by rfl

/-- The classical Euler operator `E_0 = ∑ i, X_i ∂_i` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)`. -/
def classicalEuler (d : ℕ) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ∑ i, coordOp d i * partialOp d i

/-- Definitional expansion `E_0 = ∑ i, X_i ∂_i` of `classicalEuler`. -/
theorem classicalEuler_def (d : ℕ) :
    classicalEuler d = ∑ i, coordOp d i * partialOp d i := by rfl

@[simp] theorem dunklEuler_zero_param (d : ℕ) :
    dunklEuler (0 : Fin d → ℝ) = classicalEuler d := by
  simp [dunklEuler_def, classicalEuler_def]

/-- The weighted reflection sum `S_μ = ∑ i, μ_i R_i` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)`. -/
def reflSum : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ∑ i : Fin d, (μ i : ℂ) • reflOp d i

/-- Definitional expansion `S_μ = ∑ i, μ_i R_i` of `reflSum`. -/
theorem reflSum_def : reflSum μ = ∑ i : Fin d, (μ i : ℂ) • reflOp d i := by rfl

@[simp] theorem reflSum_zero_param (d : ℕ) : reflSum (0 : Fin d → ℝ) = 0 := by
  simp [reflSum_def]

/-- The total multiplicity weight `γ_μ = ∑ i, μ_i` of `μ : Fin d → ℝ`. -/
def totalMultiplicity : ℝ := ∑ i : Fin d, μ i

/-- Definitional expansion `γ_μ = ∑ i, μ_i` of `totalMultiplicity`. -/
theorem totalMultiplicity_def : totalMultiplicity μ = ∑ i : Fin d, μ i := by rfl

@[simp] theorem totalMultiplicity_zero_param (d : ℕ) : totalMultiplicity (0 : Fin d → ℝ) = 0 := by
  simp [totalMultiplicity_def]

/-- Dunkl angular momentum component `J_{ij} = -i (X_i D_j - X_j D_i)` on
`SmoothMap (regularLocusOpens d) ℂ`. -/
def dunklAngular (i j : Fin d) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  (-Complex.I) • (coordOp d i * dunklOp μ j - coordOp d j * dunklOp μ i)

/-- Definitional expansion `J_{ij} = -i (X_i D_j - X_j D_i)` of `dunklAngular`. -/
theorem dunklAngular_def (i j : Fin d) : dunklAngular μ i j =
    (-Complex.I) • (coordOp d i * dunklOp μ j - coordOp d j * dunklOp μ i) := by rfl

/-- Squared Dunkl angular momentum `J² = (1 / 2) ∑ i, ∑ j, J_{ij}²` on
`SmoothMap (regularLocusOpens d) ℂ`. -/
def dunklAngularSq : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ((2 : ℂ)⁻¹) • ∑ i : Fin d, ∑ j : Fin d, dunklAngular μ i j ^ 2

/-- Definitional expansion `J² = (1 / 2) ∑ i, ∑ j, J_{ij}²` of `dunklAngularSq`. -/
theorem dunklAngularSq_def :
    dunklAngularSq μ = ((2 : ℂ)⁻¹) • ∑ i : Fin d, ∑ j : Fin d, dunklAngular μ i j ^ 2 := by
  rfl

end Definitions

/-! ### Coordinate Expansions and Reflection Invariance -/

section CoordinateExpansions
variable {d : ℕ} (μ : Fin d → ℝ)

private theorem diffTerm_mul_self_eq_zero (i : Fin d) :
    coordInvOp d i * (1 - reflOp d i) * (coordInvOp d i * (1 - reflOp d i)) = 0 := by
  have h1 : (1 - reflOp d i) * coordInvOp d i = coordInvOp d i * (1 + reflOp d i) := by
    rw [sub_mul, one_mul, reflOp_mul_coordInvOp_self, sub_neg_eq_add, mul_add, mul_one]
  have h2 : (1 + reflOp d i) * (1 - reflOp d i) = 0 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, reflOp_mul_self]; abel
  calc coordInvOp d i * (1 - reflOp d i) * (coordInvOp d i * (1 - reflOp d i))
      = coordInvOp d i * ((1 - reflOp d i) * coordInvOp d i) * (1 - reflOp d i) := by
        simp only [mul_assoc]
    _ = coordInvOp d i * coordInvOp d i * ((1 + reflOp d i) * (1 - reflOp d i)) := by
        rw [h1]; simp only [mul_assoc]
    _ = 0 := by rw [h2, mul_zero]

private theorem anticommutatorOp_partialOp_diffTerm (i : Fin d) :
    partialOp d i * (coordInvOp d i * (1 - reflOp d i)) +
      coordInvOp d i * (1 - reflOp d i) * partialOp d i =
      (2 : ℂ) • (coordInvOp d i * partialOp d i) - coordInvOp d i ^ 2 * (1 - reflOp d i) := by
  have hp : partialOp d i * coordInvOp d i = coordInvOp d i * partialOp d i - coordInvOp d i ^ 2 :=
    by
    rw [mul_eq_swap_add_commutatorOp, commutatorOp_partialOp_coordInvOp]
    simp [sub_eq_add_neg]
  have hr : (1 - reflOp d i) * partialOp d i = partialOp d i + partialOp d i * reflOp d i := by
    rw [sub_mul, one_mul, reflOp_mul_partialOp_self, sub_neg_eq_add]
  rw [← mul_assoc (partialOp d i), hp, sub_mul, mul_assoc (coordInvOp d i) (1 - reflOp d i), hr,
    mul_sub (coordInvOp d i * partialOp d i), mul_one, mul_add (coordInvOp d i), two_smul]
  simp only [mul_assoc]; abel

/-- Expansion `D_i² = ∂_i² + 2 μ_i X_i⁻¹ ∂_i - μ_i X_i⁻² (1 - R_i)` on
`SmoothMap (regularLocusOpens d) ℂ`. -/
theorem dunklOp_sq_eq (i : Fin d) : dunklOp μ i ^ 2 =
    partialOp d i ^ 2 + (2 * (μ i : ℂ)) • (coordInvOp d i * partialOp d i) -
      (μ i : ℂ) • (coordInvOp d i ^ 2 * (1 - reflOp d i)) := by
  rw [sq, dunklOp_def, add_mul, mul_add, mul_add, ← sq, mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, mul_smul_comm, smul_smul, diffTerm_mul_self_eq_zero, smul_zero,
    add_zero, add_assoc, ← smul_add, anticommutatorOp_partialOp_diffTerm, smul_sub, smul_smul,
    mul_comm (μ i : ℂ) 2, add_sub_assoc]

/-- Pointwise coordinate expansion of `(Δ_μ f)(x)` on `regularLocusOpens d` in terms of first and
second coordinate Fréchet derivatives and coordinate reflections. -/
theorem dunklLaplacian_apply (f : SmoothMap (regularLocusOpens d) ℂ) (x : regularLocusOpens d) :
    dunklLaplacian μ f x =
      (∑ i : Fin d,
          fderiv ℝ (fderiv ℝ f.extend) x.val (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1)) +
        2 * (∑ i : Fin d,
          (μ i : ℂ) / (x.val i : ℂ) * fderiv ℝ f.extend x.val (EuclideanSpace.single i 1)) -
        ∑ i : Fin d, (μ i : ℂ) / (x.val i : ℂ) ^ 2 *
          (f x - f ⟨coordRefl d i x.val, coordRefl_mem_regularLocusOpens_iff.mpr x.property⟩) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f.extend) x.val :=
    ((f.contDiffAt_extend x.property).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h2 : ∀ i : Fin d, (partialOp d i ^ 2) f x =
      fderiv ℝ (fderiv ℝ f.extend) x.val (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := fun i ↦ by
    rw [sq, mul_apply_eq_comp, partialOp_apply]
    have heq : (partialOp d i f).extend =ᶠ[nhds x.val]
        fun y ↦ fderiv ℝ f.extend y (EuclideanSpace.single i 1) :=
      Filter.eventuallyEq_of_mem ((regularLocusOpens d).isOpen.mem_nhds x.property)
        fun y hy ↦ by rw [SmoothMap.extend_apply_of_mem _ hy, partialOp_apply]
    rw [heq.fderiv_eq, fderiv_clm_apply hf' (differentiableAt_const _)]; simp
  let ev : SmoothMap (regularLocusOpens d) ℂ →+ ℂ :=
    { toFun := fun u ↦ u x
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hsum : (∑ i : Fin d, (dunklOp μ i ^ 2) f) x = ∑ i : Fin d, (dunklOp μ i ^ 2) f x :=
    map_sum ev (fun i ↦ (dunklOp μ i ^ 2) f) Finset.univ
  rw [dunklLaplacian_def, LinearMap.sum_apply, hsum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dunklOp_sq_eq]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self, IsSubApply.sub_apply, IsAddApply.add_apply, IsSMulApply.smul_apply,
    sq (coordInvOp d i), coordInvOp_apply, reflOp_apply, h2 i, partialOp_apply,
    div_eq_mul_inv, sq (x.val i : ℂ), mul_inv]
  ring

/-- Expansion `E_μ = E_0 + γ_μ · 1 - S_μ` in terms of `classicalEuler` and `reflSum`. -/
theorem dunklEuler_eq_classicalEuler_add_sub_reflSum :
    dunklEuler μ = classicalEuler d + (totalMultiplicity μ : ℂ) • 1 - reflSum μ := by
  have hterm : ∀ i : Fin d, coordOp d i * dunklOp μ i =
      coordOp d i * partialOp d i + (μ i : ℂ) • 1 - (μ i : ℂ) • reflOp d i := fun i ↦ by
    rw [dunklOp_def, mul_add, mul_smul_comm, ← mul_assoc, coordOp_mul_coordInvOp, one_mul,
      smul_sub, add_sub_assoc]
  rw [dunklEuler_def, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← classicalEuler_def, ← reflSum_def, ← Finset.sum_smul,
    ← Complex.ofReal_sum, ← totalMultiplicity_def]

/-- Shifted Euler identity `E_μ + S_μ = E_0 + γ_μ · 1`. -/
theorem dunklEuler_add_reflSum_eq :
    dunklEuler μ + reflSum μ = classicalEuler d + (totalMultiplicity μ : ℂ) • 1 := by
  rw [dunklEuler_eq_classicalEuler_add_sub_reflSum, sub_add_cancel]

@[simp] theorem commutatorOp_reflOp_reflSum (k : Fin d) :
    commutatorOp (reflOp d k) (reflSum μ) = 0 := by
  rw [reflSum_def, commutatorOp_sum_right]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [commutatorOp_smul_right, commutatorOp_reflOp_reflOp, smul_zero]

@[simp] theorem commutatorOp_reflOp_dunklLaplacian (k : Fin d) :
    commutatorOp (reflOp d k) (dunklLaplacian μ) = 0 := by
  rw [dunklLaplacian_def, commutatorOp_sum_right]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    exact commutatorOp_sq_of_anticommutatorOp_eq_zero (anticommutatorOp_reflOp_dunklOp μ k)
  · rw [commutatorOp_sq_right, commutatorOp_reflOp_dunklOp_of_ne μ hki, zero_mul, mul_zero,
      add_zero]

@[simp] theorem commutatorOp_reflSum_dunklLaplacian :
    commutatorOp (reflSum μ) (dunklLaplacian μ) = 0 := by
  rw [reflSum_def, commutatorOp_sum_left]; exact Finset.sum_eq_zero fun k _ ↦ by
    rw [commutatorOp_smul_left, commutatorOp_reflOp_dunklLaplacian, smul_zero]

@[simp] theorem commutatorOp_reflOp_dunklEuler (k : Fin d) :
    commutatorOp (reflOp d k) (dunklEuler μ) = 0 := by
  rw [dunklEuler_def, commutatorOp_sum_right]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hki : k = i
  · subst hki; exact commutatorOp_mul_of_anticommutatorOp_eq_zero
      (anticommutatorOp_reflOp_coordOp d k) (anticommutatorOp_reflOp_dunklOp μ k)
  · rw [commutatorOp_mul_right, commutatorOp_reflOp_coordOp_of_ne hki,
      commutatorOp_reflOp_dunklOp_of_ne μ hki, zero_mul, mul_zero, add_zero]

@[simp] theorem commutatorOp_reflSum_dunklEuler : commutatorOp (reflSum μ) (dunklEuler μ) = 0 := by
  rw [reflSum_def, commutatorOp_sum_left]; exact Finset.sum_eq_zero fun k _ ↦ by
    rw [commutatorOp_smul_left, commutatorOp_reflOp_dunklEuler, smul_zero]

/-- Product commutativity `R_k Δ_μ = Δ_μ R_k`. -/
theorem reflOp_mul_dunklLaplacian (k : Fin d) :
    reflOp d k * dunklLaplacian μ = dunklLaplacian μ * reflOp d k :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflOp_dunklLaplacian μ k)

/-- Product commutativity `S_μ Δ_μ = Δ_μ S_μ`. -/
theorem reflSum_mul_dunklLaplacian : reflSum μ * dunklLaplacian μ = dunklLaplacian μ * reflSum μ :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflSum_dunklLaplacian μ)

/-- Product commutativity `R_k E_μ = E_μ R_k`. -/
theorem reflOp_mul_dunklEuler (k : Fin d) : reflOp d k * dunklEuler μ = dunklEuler μ * reflOp d k :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflOp_dunklEuler μ k)

/-- Product commutativity `S_μ E_μ = E_μ S_μ`. -/
theorem reflSum_mul_dunklEuler : reflSum μ * dunklEuler μ = dunklEuler μ * reflSum μ :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflSum_dunklEuler μ)

/-- Commutator `[S_μ, X_i] = -2 μ_i X_i R_i` of the reflection sum with `coordOp`. -/
theorem commutatorOp_reflSum_coordOp (i : Fin d) :
    commutatorOp (reflSum μ) (coordOp d i) = -(2 * (μ i : ℂ)) • (coordOp d i * reflOp d i) := by
  rw [reflSum_def, commutatorOp_sum_left]
  have hterm : ∀ k : Fin d, commutatorOp ((μ k : ℂ) • reflOp d k) (coordOp d i) =
      if k = i then -(2 * (μ i : ℂ)) • (coordOp d i * reflOp d i) else 0 := fun k ↦ by
    rw [commutatorOp_smul_left]; split_ifs with hki
    · subst hki
      have hsub : -(coordOp d k * reflOp d k) - coordOp d k * reflOp d k =
          -(2 : ℂ) • (coordOp d k * reflOp d k) := by rw [neg_smul, two_smul]; abel
      have hm : (μ k : ℂ) * -(2 : ℂ) = -(2 * (μ k : ℂ)) := by ring
      rw [commutatorOp_eq_mul_sub_mul, reflOp_mul_coordOp_self, hsub, smul_smul, hm]
    · rw [commutatorOp_reflOp_coordOp_of_ne hki, smul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Commutator `[S_μ, D_i] = 2 μ_i R_i D_i` of the reflection sum with `dunklOp`. -/
theorem commutatorOp_reflSum_dunklOp (i : Fin d) :
    commutatorOp (reflSum μ) (dunklOp μ i) = (2 * (μ i : ℂ)) • (reflOp d i * dunklOp μ i) := by
  rw [reflSum_def, commutatorOp_sum_left]
  have hterm : ∀ k : Fin d, commutatorOp ((μ k : ℂ) • reflOp d k) (dunklOp μ i) =
      if k = i then (2 * (μ i : ℂ)) • (reflOp d i * dunklOp μ i) else 0 := fun k ↦ by
    rw [commutatorOp_smul_left, commutatorOp_reflOp_dunklOp]; split_ifs with hki
    · subst hki; rw [← smul_neg, ← reflOp_mul_dunklOp_self, smul_smul, mul_comm (μ k : ℂ) 2]
    · rw [smul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end CoordinateExpansions

/-! ### Second-Order, Euler, and Radial Commutators -/

section SecondOrderCommutators
variable {d : ℕ} (μ : Fin d → ℝ)

/-- Commutator `[Δ_μ, X_i] = 2 D_i` of the Dunkl Laplacian with `coordOp`. -/
theorem commutatorOp_dunklLaplacian_coordOp (i : Fin d) :
    commutatorOp (dunklLaplacian μ) (coordOp d i) = (2 : ℂ) • dunklOp μ i := by
  rw [dunklLaplacian_def, commutatorOp_sum_left]
  have hterm : ∀ k : Fin d, commutatorOp (dunklOp μ k ^ 2) (coordOp d i) =
      if k = i then (2 : ℂ) • dunklOp μ i else 0 := fun k ↦ by
    rw [commutatorOp_sq_left, commutatorOp_dunklOp_coordOp]; split_ifs with hki
    · subst hki; rw [mul_add, mul_one, add_mul, one_mul, mul_smul_comm, Algebra.smul_mul_assoc,
        reflOp_mul_dunklOp_self, smul_neg, two_smul]; abel
    · rw [mul_zero, zero_mul, add_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp] theorem commutatorOp_dunklLaplacian_dunklOp (i : Fin d) :
    commutatorOp (dunklLaplacian μ) (dunklOp μ i) = 0 := by
  rw [dunklLaplacian_def, commutatorOp_sum_left]; exact Finset.sum_eq_zero fun k _ ↦ by
    rw [commutatorOp_sq_left, commutatorOp_dunklOp_dunklOp, mul_zero, zero_mul, add_zero]

/-- Commutator `[E_μ, X_i] = X_i (1 + 2 μ_i R_i)` of the Dunkl Euler operator with `coordOp`. -/
theorem commutatorOp_dunklEuler_coordOp (i : Fin d) : commutatorOp (dunklEuler μ) (coordOp d i) =
    coordOp d i * (1 + (2 * (μ i : ℂ)) • reflOp d i) := by
  rw [dunklEuler_def, commutatorOp_sum_left]
  have hterm : ∀ k : Fin d, commutatorOp (coordOp d k * dunklOp μ k) (coordOp d i) =
      if k = i then coordOp d i * (1 + (2 * (μ i : ℂ)) • reflOp d i) else 0 := fun k ↦ by
    rw [commutatorOp_mul_left, commutatorOp_coordOp_coordOp, zero_mul, add_zero,
      commutatorOp_dunklOp_coordOp]; split_ifs with hki; · subst hki; rfl
    · rw [mul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Undeformed homogeneity commutator `[E_μ + S_μ, X_i] = X_i`. -/
theorem commutatorOp_dunklEuler_add_reflSum_coordOp (i : Fin d) :
    commutatorOp (dunklEuler μ + reflSum μ) (coordOp d i) = coordOp d i := by
  rw [commutatorOp_add_left, commutatorOp_dunklEuler_coordOp, commutatorOp_reflSum_coordOp,
    mul_add, mul_one, mul_smul_comm, neg_smul]; abel

/-- Commutator `[E_μ, D_i] = -(1 + 2 μ_i R_i) D_i` of the Dunkl Euler operator with `dunklOp`. -/
theorem commutatorOp_dunklEuler_dunklOp (i : Fin d) : commutatorOp (dunklEuler μ) (dunklOp μ i) =
    -(1 + (2 * (μ i : ℂ)) • reflOp d i) * dunklOp μ i := by
  rw [dunklEuler_def, commutatorOp_sum_left]
  have hterm : ∀ k : Fin d, commutatorOp (coordOp d k * dunklOp μ k) (dunklOp μ i) =
      if i = k then -(1 + (2 * (μ i : ℂ)) • reflOp d i) * dunklOp μ i else 0 := fun k ↦ by
    rw [commutatorOp_mul_left, commutatorOp_dunklOp_dunklOp, mul_zero, zero_add,
      commutatorOp_skew (coordOp d k), commutatorOp_dunklOp_coordOp]; split_ifs with hik
    · subst hik; rfl
    · rw [neg_zero, zero_mul]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Undeformed homogeneity commutator `[E_μ + S_μ, D_i] = -D_i`. -/
theorem commutatorOp_dunklEuler_add_reflSum_dunklOp (i : Fin d) :
    commutatorOp (dunklEuler μ + reflSum μ) (dunklOp μ i) = -dunklOp μ i := by
  rw [commutatorOp_add_left, commutatorOp_dunklEuler_dunklOp, commutatorOp_reflSum_dunklOp,
    neg_mul, add_mul, one_mul, Algebra.smul_mul_assoc, neg_add_rev]; abel

/-- Homogeneity shift `D_i (E_μ + c · 1 + S_μ) = (E_μ + (c + 1) · 1 + S_μ) D_i` for `c : ℂ`. -/
theorem dunklOp_mul_dunklEuler_add_reflSum (i : Fin d) (c : ℂ) :
    dunklOp μ i * (dunklEuler μ + c • 1 + reflSum μ) =
      (dunklEuler μ + (c + 1) • 1 + reflSum μ) * dunklOp μ i := by
  have hES : dunklOp μ i * (dunklEuler μ + reflSum μ) =
      (dunklEuler μ + reflSum μ) * dunklOp μ i + dunklOp μ i := by
    rw [mul_eq_swap_add_commutatorOp, commutatorOp_skew,
      commutatorOp_dunklEuler_add_reflSum_dunklOp, neg_neg]
  rw [add_right_comm (dunklEuler μ) (c • 1), add_right_comm (dunklEuler μ) ((c + 1) • 1), add_smul,
    one_smul, mul_add, hES, add_mul (dunklEuler μ + reflSum μ), add_mul (c • 1) 1,
    mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]; abel

/-- Commutator `[E_μ + S_μ, Δ_μ] = -2 Δ_μ`. -/
theorem commutatorOp_dunklEuler_add_reflSum_dunklLaplacian :
    commutatorOp (dunklEuler μ + reflSum μ) (dunklLaplacian μ) = -(2 : ℂ) • dunklLaplacian μ := by
  rw [dunklLaplacian_def, commutatorOp_sum_right, Finset.smul_sum]; refine Finset.sum_congr rfl ?_
  intro k _; rw [commutatorOp_sq_right, commutatorOp_dunklEuler_add_reflSum_dunklOp, neg_mul,
    mul_neg, ← sq, neg_smul, two_smul, neg_add]

/-- Commutator `[E_μ, Δ_μ] = -2 Δ_μ` of the Dunkl Euler operator with the Dunkl Laplacian. -/
theorem commutatorOp_dunklEuler_dunklLaplacian :
    commutatorOp (dunklEuler μ) (dunklLaplacian μ) = -(2 : ℂ) • dunklLaplacian μ := by
  have h := commutatorOp_dunklEuler_add_reflSum_dunklLaplacian μ
  rwa [commutatorOp_add_left, commutatorOp_reflSum_dunklLaplacian, add_zero] at h

/-- Commutator `[Δ_μ, r²] = 4 (E_μ + (d / 2) · 1 + S_μ)` with `radialSqOp`. -/
theorem commutatorOp_dunklLaplacian_radialSqOp :
    commutatorOp (dunklLaplacian μ) (radialSqOp d) =
      (4 : ℂ) • (dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) := by
  rw [radialSqOp_def, commutatorOp_sum_right]; have h22 : (2 : ℂ) * 2 = 4 := by norm_num
  have hterm : ∀ j : Fin d, commutatorOp (dunklLaplacian μ) (coordOp d j ^ 2) =
      (4 : ℂ) • (coordOp d j * dunklOp μ j) + (2 : ℂ) • 1 +
        (4 : ℂ) • ((μ j : ℂ) • reflOp d j) := fun j ↦ by
    rw [commutatorOp_sq_right, commutatorOp_dunklLaplacian_coordOp, Algebra.smul_mul_assoc,
      mul_smul_comm, ← smul_add, dunklOp_mul_coordOp]; simp only [↓reduceIte]
    have hsum : coordOp d j * dunklOp μ j + (1 + (2 * (μ j : ℂ)) • reflOp d j) +
        coordOp d j * dunklOp μ j = (2 : ℂ) • (coordOp d j * dunklOp μ j) + 1 +
        (2 : ℂ) • ((μ j : ℂ) • reflOp d j) := by rw [two_smul, smul_smul]; abel
    rw [hsum, smul_add, smul_add, smul_smul, smul_smul, h22]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← dunklEuler_def, ← reflSum_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  have hd : (2 : ℂ) * (d : ℂ) = 4 * ((d : ℂ) / 2) := by ring
  rw [smul_add, smul_add, smul_smul, smul_smul, hd]

/-- Commutator `[E_μ, r²] = 2 r²` of the Dunkl Euler operator with `radialSqOp`. -/
theorem commutatorOp_dunklEuler_radialSqOp :
    commutatorOp (dunklEuler μ) (radialSqOp d) = (2 : ℂ) • radialSqOp d := by
  rw [radialSqOp_def, commutatorOp_sum_right, Finset.smul_sum]; refine Finset.sum_congr rfl ?_
  intro j _; rw [commutatorOp_sq_right, commutatorOp_dunklEuler_coordOp,
    ← mul_assoc (coordOp d j) (coordOp d j), mul_add (coordOp d j), mul_one, add_mul,
    mul_add (coordOp d j * coordOp d j), mul_one, mul_smul_comm (2 * (μ j : ℂ)),
    Algebra.smul_mul_assoc, mul_assoc (coordOp d j), reflOp_mul_coordOp_self, mul_neg, smul_neg,
    ← mul_assoc, ← sq, mul_smul_comm, two_smul ℂ]; abel

end SecondOrderCommutators

section RadialSecondOrderCommutators
variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

private theorem commutatorOp_radialInvOp_eq
    (A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) :
    commutatorOp A (radialInvOp d) = -(radialInvOp d * commutatorOp A (radialOp d) * radialInvOp d)
    := by
  have h0 : commutatorOp A (radialOp d * radialInvOp d) = 0 := by
    rw [radialOp_mul_radialInvOp, commutatorOp_one_right]
  rw [commutatorOp_mul_right] at h0
  calc commutatorOp A (radialInvOp d)
      = radialInvOp d * (radialOp d * commutatorOp A (radialInvOp d)) := by
        rw [← mul_assoc, radialInvOp_mul_radialOp, one_mul]
    _ = -(radialInvOp d * commutatorOp A (radialOp d) * radialInvOp d) := by
        rw [eq_neg_of_add_eq_zero_right h0, mul_neg, mul_assoc]

@[simp] theorem commutatorOp_reflSum_radialOp : commutatorOp (reflSum μ) (radialOp d) = 0 := by
  rw [reflSum_def, commutatorOp_sum_left]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [commutatorOp_smul_left, commutatorOp_reflOp_radialOp, smul_zero]

@[simp] theorem commutatorOp_reflSum_radialInvOp :
    commutatorOp (reflSum μ) (radialInvOp d) = 0 := by
  rw [reflSum_def, commutatorOp_sum_left]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [commutatorOp_smul_left, commutatorOp_reflOp_radialInvOp, smul_zero]

/-- Radial homogeneity commutator `[E_μ, r] = r` (`d ≥ 1`). -/
theorem commutatorOp_dunklEuler_radialOp :
    commutatorOp (dunklEuler μ) (radialOp d) = radialOp d := by
  rw [dunklEuler_def, commutatorOp_sum_left]
  have hterm : ∀ k : Fin d, commutatorOp (coordOp d k * dunklOp μ k) (radialOp d) =
      coordOp d k ^ 2 * radialInvOp d := fun k ↦ by
    rw [commutatorOp_mul_left, commutatorOp_coordOp_radialOp, zero_mul, add_zero,
      commutatorOp_dunklOp_radialOp, ← mul_assoc, ← sq]
  simp only [hterm, ← Finset.sum_mul, sum_coordOp_sq_eq_radialOp_sq, sq (radialOp d), mul_assoc,
    radialOp_mul_radialInvOp, mul_one]

/-- Radial homogeneity commutator `[E_μ + S_μ, r] = r` (`d ≥ 1`). -/
theorem commutatorOp_dunklEuler_add_reflSum_radialOp :
    commutatorOp (dunklEuler μ + reflSum μ) (radialOp d) = radialOp d := by
  rw [commutatorOp_add_left, commutatorOp_dunklEuler_radialOp, commutatorOp_reflSum_radialOp,
    add_zero]

/-- Inverse-radial homogeneity commutator `[E_μ, r⁻¹] = -r⁻¹` (`d ≥ 1`). -/
theorem commutatorOp_dunklEuler_radialInvOp :
    commutatorOp (dunklEuler μ) (radialInvOp d) = -radialInvOp d := by
  rw [commutatorOp_radialInvOp_eq, commutatorOp_dunklEuler_radialOp, radialInvOp_mul_radialOp,
    one_mul]

/-- Inverse-radial homogeneity commutator `[E_μ + S_μ, r⁻¹] = -r⁻¹` (`d ≥ 1`). -/
theorem commutatorOp_dunklEuler_add_reflSum_radialInvOp :
    commutatorOp (dunklEuler μ + reflSum μ) (radialInvOp d) = -radialInvOp d := by
  rw [commutatorOp_add_left, commutatorOp_dunklEuler_radialInvOp, commutatorOp_reflSum_radialInvOp,
    add_zero]

private theorem dunklOp_sq_radialOp_term (i : Fin d) :
    commutatorOp (dunklOp μ i ^ 2) (radialOp d) =
      (2 : ℂ) • (radialInvOp d * (coordOp d i * dunklOp μ i)) -
        coordOp d i ^ 2 * radialInvOp d ^ 3 + radialInvOp d +
        (2 : ℂ) • (radialInvOp d * ((μ i : ℂ) • reflOp d i)) := by
  have hxr : coordOp d i * radialInvOp d = radialInvOp d * coordOp d i :=
    (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_coordOp_radialInvOp d i)
  have hrr : reflOp d i * radialInvOp d = radialInvOp d * reflOp d i :=
    (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflOp_radialInvOp d i)
  have hdr : dunklOp μ i * radialInvOp d =
      radialInvOp d * dunklOp μ i - coordOp d i * radialInvOp d ^ 3 := by
    rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklOp_radialInvOp, sub_eq_add_neg]
  rw [commutatorOp_sq_left, commutatorOp_dunklOp_radialOp, ← mul_assoc (dunklOp μ i),
    dunklOp_mul_coordOp]; simp only [↓reduceIte]
  rw [add_mul, mul_assoc (coordOp d i), hdr, mul_sub, ← mul_assoc (coordOp d i) (radialInvOp d),
    hxr, ← mul_assoc (coordOp d i) (coordOp d i), ← sq, add_mul, one_mul, Algebra.smul_mul_assoc,
    hrr, mul_assoc (radialInvOp d), mul_smul_comm (μ i : ℂ), smul_smul (2 : ℂ), two_smul]; abel

/-- Radial commutator `[Δ_μ, r] = 2 r⁻¹ (E_μ + ((d - 1) / 2) · 1 + S_μ)` (`d ≥ 1`). -/
theorem commutatorOp_dunklLaplacian_radialOp :
    commutatorOp (dunklLaplacian μ) (radialOp d) =
      (2 : ℂ) • (radialInvOp d * (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ)) := by
  rw [dunklLaplacian_def, commutatorOp_sum_left,
    Finset.sum_congr rfl fun i _ ↦ dunklOp_sq_radialOp_term μ i, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
    ← dunklEuler_def, ← Finset.sum_mul, sum_coordOp_sq_eq_radialOp_sq, ← Finset.smul_sum,
    ← Finset.mul_sum, ← reflSum_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  have hr3 : radialOp d ^ 2 * radialInvOp d ^ 3 = radialInvOp d := by
    have h3 : radialInvOp d ^ 3 = radialInvOp d * (radialInvOp d * radialInvOp d) := by
      simp [pow_succ, mul_assoc]
    rw [sq, h3, mul_assoc (radialOp d), ← mul_assoc (radialOp d) (radialInvOp d),
      radialOp_mul_radialInvOp, one_mul, ← mul_assoc, radialOp_mul_radialInvOp, one_mul]
  have hd : (2 : ℂ) * (((d : ℂ) - 1) / 2) = (d : ℂ) - 1 := by ring
  rw [hr3, mul_add, mul_add, mul_smul_comm, mul_one, smul_add, smul_add, smul_smul, hd, sub_smul,
    one_smul]; abel

/-- Inverse-radial commutator `[Δ_μ, r⁻¹] = -2 r⁻³ (E_μ + ((d - 3) / 2) · 1 + S_μ)` (`d ≥ 1`). -/
theorem commutatorOp_dunklLaplacian_radialInvOp :
    commutatorOp (dunklLaplacian μ) (radialInvOp d) =
      -(2 : ℂ) • (radialInvOp d ^ 3 * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) := by
  have hES : (dunklEuler μ + reflSum μ) * radialInvOp d =
      radialInvOp d * (dunklEuler μ + reflSum μ) - radialInvOp d := by
    rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklEuler_add_reflSum_radialInvOp,
      sub_eq_add_neg]
  have hshift : (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * radialInvOp d =
      radialInvOp d * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) := by
    have hd : (((d : ℂ) - 3) / 2) = (((d : ℂ) - 1) / 2) - 1 := by ring
    rw [add_right_comm (dunklEuler μ), add_mul, hES, Algebra.smul_mul_assoc, one_mul,
      add_right_comm (dunklEuler μ), mul_add (radialInvOp d) (dunklEuler μ + reflSum μ),
      mul_add (radialInvOp d) (dunklEuler μ), mul_smul_comm, mul_one, hd, sub_smul, one_smul]; abel
  have hp : radialInvOp d * radialInvOp d * radialInvOp d = radialInvOp d ^ 3 := by
    simp [pow_succ, mul_assoc]
  rw [commutatorOp_radialInvOp_eq, commutatorOp_dunklLaplacian_radialOp, mul_smul_comm,
    Algebra.smul_mul_assoc, ← neg_smul, ← mul_assoc (radialInvOp d),
    mul_assoc (radialInvOp d * radialInvOp d), hshift, ← mul_assoc, hp]

end RadialSecondOrderCommutators

/-! ### Deformed Angular Momentum and `𝔰𝔬(d)` Commutation Relations -/

section AngularMomentum
variable {d : ℕ} (μ : Fin d → ℝ)

private def angBase (i j : Fin d) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  coordOp d i * dunklOp μ j - coordOp d j * dunklOp μ i

private theorem dunklAngular_eq_angBase (i j : Fin d) :
    dunklAngular μ i j = (-Complex.I) • angBase μ i j := by
  rw [dunklAngular_def]; rfl

private theorem coordOp_mul_dunklOp_mul_coordOp_mul_dunklOp (a b c m : Fin d) :
    coordOp d a * dunklOp μ b * (coordOp d c * dunklOp μ m) =
      (coordOp d a * coordOp d c) * (dunklOp μ b * dunklOp μ m) +
        if b = c then coordOp d a * (1 + (2 * (μ c : ℂ)) • reflOp d c) * dunklOp μ m else 0 := by
  calc coordOp d a * dunklOp μ b * (coordOp d c * dunklOp μ m)
      = coordOp d a * (dunklOp μ b * coordOp d c) * dunklOp μ m := by simp only [mul_assoc]
    _ = _ := by
        rw [dunklOp_mul_coordOp, mul_add, add_mul]; simp only [mul_assoc]
        congr 1; split_ifs with hbc; · subst hbc; rfl
        · rw [zero_mul, mul_zero]

/-- Skew-symmetry `J_{ij} = -J_{ji}` of the Dunkl angular momentum components. -/
theorem dunklAngular_swap (i j : Fin d) : dunklAngular μ i j = -dunklAngular μ j i := by
  rw [dunklAngular_def, dunklAngular_def, ← smul_neg, neg_sub]

@[simp] theorem dunklAngular_self (i : Fin d) : dunklAngular μ i i = 0 := by
  rw [dunklAngular_def, sub_self, smul_zero]

/-- Reflection `R_k` commutes with `J_{ij}` whenever `k ≠ i` and `k ≠ j`. -/
theorem commutatorOp_reflOp_dunklAngular_of_ne {i j k : Fin d} (hki : k ≠ i) (hkj : k ≠ j) :
    commutatorOp (reflOp d k) (dunklAngular μ i j) = 0 := by
  rw [dunklAngular_def, commutatorOp_smul_right, commutatorOp_sub_right, commutatorOp_mul_right,
    commutatorOp_mul_right, commutatorOp_reflOp_coordOp_of_ne hki,
    commutatorOp_reflOp_dunklOp_of_ne μ hkj, commutatorOp_reflOp_coordOp_of_ne hkj,
    commutatorOp_reflOp_dunklOp_of_ne μ hki]; simp

private theorem anticommutatorOp_reflOp_dunklAngular_left (i j : Fin d) :
    anticommutatorOp (reflOp d i) (dunklAngular μ i j) = 0 := by
  by_cases hij : i = j
  · subst hij; rw [dunklAngular_self, anticommutatorOp_zero_right]
  · rw [dunklAngular_def, anticommutatorOp_smul_right, anticommutatorOp_sub_right,
      anticommutatorOp_mul_of_anticomm_of_comm (anticommutatorOp_reflOp_coordOp d i)
        (commutatorOp_reflOp_dunklOp_of_ne μ hij),
      anticommutatorOp_mul_of_comm_of_anticomm (commutatorOp_reflOp_coordOp_of_ne hij)
        (anticommutatorOp_reflOp_dunklOp μ i), sub_zero, smul_zero]

/-- Reflection `R_k` anticommutes with `J_{ij}` whenever `k = i` or `k = j`. -/
theorem anticommutatorOp_reflOp_dunklAngular_of_eq {i j k : Fin d} (hk : k = i ∨ k = j) :
    anticommutatorOp (reflOp d k) (dunklAngular μ i j) = 0 := by
  rcases hk with rfl | rfl
  · exact anticommutatorOp_reflOp_dunklAngular_left μ k j
  · rw [dunklAngular_swap μ i k, anticommutatorOp_neg_right,
      anticommutatorOp_reflOp_dunklAngular_left, neg_zero]

private theorem commutatorOp_coordOp_mul_dunklOp (a b c m : Fin d) :
    commutatorOp (coordOp d a * dunklOp μ b) (coordOp d c * dunklOp μ m) =
      (if b = c then coordOp d a * (1 + (2 * (μ c : ℂ)) • reflOp d c) * dunklOp μ m else 0) -
        (if m = a then coordOp d c * (1 + (2 * (μ a : ℂ)) • reflOp d a) * dunklOp μ b else 0) := by
  rw [commutatorOp_eq_mul_sub_mul, coordOp_mul_dunklOp_mul_coordOp_mul_dunklOp μ a b c m,
    coordOp_mul_dunklOp_mul_coordOp_mul_dunklOp μ c m a b, coordOp_comm d c a, dunklOp_comm μ m b]
  abel

private theorem angBase_weyl_shift (a b p : Fin d) :
    coordOp d b * (1 + (2 * (μ p : ℂ)) • reflOp d p) * dunklOp μ a -
      coordOp d a * (1 + (2 * (μ p : ℂ)) • reflOp d p) * dunklOp μ b =
      -(angBase μ a b * (1 + (2 * (μ p : ℂ)) • reflOp d p)) -
        ((if p = a then (4 * (μ p : ℂ)) • (coordOp d b * dunklOp μ p * reflOp d p) else 0) -
          (if p = b then (4 * (μ p : ℂ)) • (coordOp d a * dunklOp μ p * reflOp d p) else 0)) := by
  have hw : ∀ q : Fin d, (1 + (2 * (μ p : ℂ)) • reflOp d p) * dunklOp μ q =
      dunklOp μ q * (1 + (2 * (μ p : ℂ)) • reflOp d p) -
        if p = q then (4 * (μ p : ℂ)) • (dunklOp μ p * reflOp d p) else 0 := fun q ↦ by
    rw [add_mul, one_mul, mul_add, mul_one, Algebra.smul_mul_assoc, mul_smul_comm,
      mul_eq_swap_add_commutatorOp (reflOp d p), smul_add, commutatorOp_reflOp_dunklOp]
    split_ifs with hpq
    · subst hpq; have h4 : 2 * (μ p : ℂ) * 2 = 4 * (μ p : ℂ) := by ring
      rw [smul_neg, smul_smul, ← sub_eq_add_neg, add_sub_assoc, h4]
    · rw [smul_zero, add_zero, sub_zero]
  have hterm : ∀ x q : Fin d,
      coordOp d x * ((1 + (2 * (μ p : ℂ)) • reflOp d p) * dunklOp μ q) =
      coordOp d x * dunklOp μ q * (1 + (2 * (μ p : ℂ)) • reflOp d p) -
        if p = q then (4 * (μ p : ℂ)) • (coordOp d x * dunklOp μ p * reflOp d p) else 0 :=
    fun x q ↦ by
      rw [hw q, mul_sub, ← mul_assoc]; congr 1; split_ifs with hpq
      · rw [mul_smul_comm, mul_assoc]
      · rw [mul_zero]
  rw [mul_assoc (coordOp d b), mul_assoc (coordOp d a), hterm b a, hterm a b, angBase, sub_mul]
  abel

private theorem ite_eq_symm {α : Type*} [Zero α] (a b : Fin d) (X : α) :
    (if b = a then X else 0) = if a = b then X else 0 := by
  by_cases h : a = b; · subst h; simp
  · have h' : b ≠ a := Ne.symm h; simp [h, h']

private theorem ite_eq_symm_dep {α : Type*} [Zero α] (a b : Fin d) (f : Fin d → α) :
    (if b = a then f a else 0) = if a = b then f b else 0 := by
  by_cases h : a = b; · subst h; simp
  · have h' : b ≠ a := Ne.symm h; simp [h, h']

private theorem ite_sub_ite {α : Type*} [AddGroup α] (P : Prop) [Decidable P] (A B : α) :
    (if P then A else 0) - (if P then B else 0) = if P then A - B else 0 := by
  split_ifs <;> simp

private theorem ite_nested_eq {α : Type*} [Zero α] (a k l : Fin d) (f : Fin d → α) :
    (if a = k then if k = l then f k else 0 else 0) =
      if a = l then if l = k then f l else 0 else 0 := by
  split_ifs <;> subst_vars <;> (try contradiction) <;> rfl

private theorem ite_nested_comm {α : Type*} [Zero α] (P Q : Prop) [Decidable P] [Decidable Q]
    (X : α) : (if P then if Q then X else 0 else 0) = if Q then if P then X else 0 else 0 := by
  split_ifs <;> rfl

private theorem commutatorOp_angBase_angBase (i j k l : Fin d) :
    commutatorOp (angBase μ i j) (angBase μ k l) =
      -((if i = k then angBase μ j l * (1 + (2 * (μ k : ℂ)) • reflOp d k) else 0) +
        (if i = l then angBase μ k j * (1 + (2 * (μ l : ℂ)) • reflOp d l) else 0) +
        (if j = k then angBase μ l i * (1 + (2 * (μ k : ℂ)) • reflOp d k) else 0) +
        (if j = l then angBase μ i k * (1 + (2 * (μ l : ℂ)) • reflOp d l) else 0)) := by
  have hexp : commutatorOp (angBase μ i j) (angBase μ k l) =
      (if i = k then coordOp d l * (1 + (2 * (μ k : ℂ)) • reflOp d k) * dunklOp μ j -
          coordOp d j * (1 + (2 * (μ k : ℂ)) • reflOp d k) * dunklOp μ l else 0) +
      (if i = l then coordOp d j * (1 + (2 * (μ l : ℂ)) • reflOp d l) * dunklOp μ k -
          coordOp d k * (1 + (2 * (μ l : ℂ)) • reflOp d l) * dunklOp μ j else 0) +
      (if j = k then coordOp d i * (1 + (2 * (μ k : ℂ)) • reflOp d k) * dunklOp μ l -
          coordOp d l * (1 + (2 * (μ k : ℂ)) • reflOp d k) * dunklOp μ i else 0) +
      (if j = l then coordOp d k * (1 + (2 * (μ l : ℂ)) • reflOp d l) * dunklOp μ i -
          coordOp d i * (1 + (2 * (μ l : ℂ)) • reflOp d l) * dunklOp μ k else 0) := by
    rw [angBase, angBase, commutatorOp_sub_left, commutatorOp_sub_right, commutatorOp_sub_right,
      commutatorOp_coordOp_mul_dunklOp, commutatorOp_coordOp_mul_dunklOp,
      commutatorOp_coordOp_mul_dunklOp, commutatorOp_coordOp_mul_dunklOp,
      ite_eq_symm_dep i l (fun x ↦ coordOp d k * (1 + (2 * (μ x : ℂ)) • reflOp d x) * dunklOp μ j),
      ite_eq_symm_dep i k (fun x ↦ coordOp d l * (1 + (2 * (μ x : ℂ)) • reflOp d x) * dunklOp μ j),
      ite_eq_symm_dep j l (fun x ↦ coordOp d k * (1 + (2 * (μ x : ℂ)) • reflOp d x) * dunklOp μ i),
      ite_eq_symm_dep j k (fun x ↦ coordOp d l * (1 + (2 * (μ x : ℂ)) • reflOp d x) * dunklOp μ i),
      ← ite_sub_ite, ← ite_sub_ite, ← ite_sub_ite, ← ite_sub_ite]; abel
  rw [hexp, angBase_weyl_shift μ j l k, angBase_weyl_shift μ k j l, angBase_weyl_shift μ l i k,
    angBase_weyl_shift μ i k l]
  have hite_neg : ∀ (P : Prop) [Decidable P]
      (A B C : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)),
      (if P then -A - (B - C) else 0) =
        -(if P then A else 0) - (if P then B else 0) + if P then C else 0 := by
    intro P _ A B C; split_ifs <;> abel
  simp only [hite_neg]
  rw [ite_eq_symm j k, ite_eq_symm j l, ite_eq_symm i k, ite_eq_symm i l,
    ite_nested_eq i k l (fun p ↦ (4 * (μ p : ℂ)) • (coordOp d j * dunklOp μ p * reflOp d p)),
    ite_nested_eq j k l (fun p ↦ (4 * (μ p : ℂ)) • (coordOp d i * dunklOp μ p * reflOp d p)),
    ite_nested_comm (i = k) (j = k), ite_nested_comm (i = l) (j = l)]; abel

/-- Reflection-deformed `𝔰𝔬(d)` commutation relations for `dunklAngular`. -/
theorem commutatorOp_dunklAngular_dunklAngular (i j k l : Fin d) :
    commutatorOp (dunklAngular μ i j) (dunklAngular μ k l) = Complex.I •
      ((if i = k then dunklAngular μ j l * (1 + (2 * (μ k : ℂ)) • reflOp d k) else 0) +
        (if i = l then dunklAngular μ k j * (1 + (2 * (μ l : ℂ)) • reflOp d l) else 0) +
        (if j = k then dunklAngular μ l i * (1 + (2 * (μ k : ℂ)) • reflOp d k) else 0) +
        (if j = l then dunklAngular μ i k * (1 + (2 * (μ l : ℂ)) • reflOp d l) else 0)) := by
  have hI1 : (-Complex.I) * (-Complex.I) = -1 := by simp
  rw [dunklAngular_eq_angBase, dunklAngular_eq_angBase, commutatorOp_smul_left,
    commutatorOp_smul_right, smul_smul, hI1, neg_one_smul, commutatorOp_angBase_angBase, neg_neg]
  simp only [smul_add, dunklAngular_eq_angBase]
  have hit : ∀ (P : Prop) [Decidable P]
      (X : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)),
      Complex.I • (if P then ((-Complex.I) • X) else 0) = if P then X else 0 := by
    intro P _ X; split_ifs <;> simp [smul_smul]
  simp only [Algebra.smul_mul_assoc, hit]

@[simp] theorem commutatorOp_dunklLaplacian_dunklAngular (i j : Fin d) :
    commutatorOp (dunklLaplacian μ) (dunklAngular μ i j) = 0 := by
  rw [dunklAngular_def, commutatorOp_smul_right, commutatorOp_sub_right, commutatorOp_mul_right,
    commutatorOp_mul_right, commutatorOp_dunklLaplacian_coordOp,
    commutatorOp_dunklLaplacian_dunklOp, mul_zero, add_zero, commutatorOp_dunklLaplacian_coordOp,
    commutatorOp_dunklLaplacian_dunklOp, mul_zero, add_zero, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, dunklOp_comm μ i j, sub_self, smul_zero]

@[simp] theorem commutatorOp_dunklEuler_add_reflSum_dunklAngular (i j : Fin d) :
    commutatorOp (dunklEuler μ + reflSum μ) (dunklAngular μ i j) = 0 := by
  rw [dunklAngular_def, commutatorOp_smul_right, commutatorOp_sub_right, commutatorOp_mul_right,
    commutatorOp_mul_right, commutatorOp_dunklEuler_add_reflSum_coordOp,
    commutatorOp_dunklEuler_add_reflSum_dunklOp, mul_neg, add_neg_cancel,
    commutatorOp_dunklEuler_add_reflSum_coordOp, commutatorOp_dunklEuler_add_reflSum_dunklOp,
    mul_neg, add_neg_cancel, sub_self, smul_zero]

/-! ### Spherical Decomposition of Squared Dunkl Angular Momentum -/

private theorem dunklAngularSq_eq_double_sum : dunklAngularSq μ =
    (∑ i : Fin d, ∑ j : Fin d, coordOp d i * dunklOp μ j * (coordOp d j * dunklOp μ i)) -
      ∑ i : Fin d, ∑ j : Fin d, coordOp d i * dunklOp μ j * (coordOp d i * dunklOp μ j) := by
  have hsq : ∀ i j : Fin d, dunklAngular μ i j ^ 2 =
      -((coordOp d i * dunklOp μ j) * (coordOp d i * dunklOp μ j) +
        (coordOp d j * dunklOp μ i) * (coordOp d j * dunklOp μ i) -
        (coordOp d i * dunklOp μ j) * (coordOp d j * dunklOp μ i) -
        (coordOp d j * dunklOp μ i) * (coordOp d i * dunklOp μ j)) := fun i j ↦ by
    have hI : (-Complex.I) * (-Complex.I) = -1 := by simp
    rw [dunklAngular_def, sq, Algebra.smul_mul_assoc, mul_smul_comm, smul_smul, hI, neg_one_smul,
      sub_mul, mul_sub, mul_sub]; abel
  rw [dunklAngularSq_def]
  simp only [hsq, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ (coordOp d j * dunklOp μ i) * (coordOp d j * dunklOp μ i)),
    Finset.sum_comm (f := fun i j ↦ (coordOp d j * dunklOp μ i) * (coordOp d i * dunklOp μ j))]
  set A := ∑ x : Fin d, ∑ y : Fin d, coordOp d x * dunklOp μ y * (coordOp d x * dunklOp μ y)
  set B := ∑ x : Fin d, ∑ y : Fin d, coordOp d x * dunklOp μ y * (coordOp d y * dunklOp μ x)
  have h2 : -(A + A - B - B) = (2 : ℂ) • (B - A) := by rw [two_smul]; abel
  rw [h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private theorem double_sum_same_eq :
    (∑ i : Fin d, ∑ j : Fin d, coordOp d i * dunklOp μ j * (coordOp d i * dunklOp μ j)) =
      radialSqOp d * dunklLaplacian μ +
        ∑ i : Fin d, coordOp d i * (1 + (2 * (μ i : ℂ)) • reflOp d i) * dunklOp μ i := by
  simp only [coordOp_mul_dunklOp_mul_coordOp_mul_dunklOp]
  simp only [← sq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, ← Finset.sum_mul, ← radialSqOp_def, ← dunklLaplacian_def]

private theorem dunklEuler_sq_eq : dunklEuler μ ^ 2 =
    (∑ i : Fin d, ∑ j : Fin d, (coordOp d i * coordOp d j) * (dunklOp μ i * dunklOp μ j)) +
      ∑ i : Fin d, coordOp d i * (1 + (2 * (μ i : ℂ)) • reflOp d i) * dunklOp μ i := by
  rw [sq, dunklEuler_def, Finset.sum_mul]; simp only [Finset.mul_sum,
    coordOp_mul_dunklOp_mul_coordOp_mul_dunklOp, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Spherical decomposition `J² = -r² Δ_μ + E_μ² + E_μ ((d - 2) · 1 + 2 S_μ)` for all `d ≥ 0`. -/
theorem dunklAngularSq_eq : dunklAngularSq μ = -(radialSqOp d * dunklLaplacian μ) +
    dunklEuler μ ^ 2 + dunklEuler μ * (((d : ℂ) - 2) • 1 + (2 : ℂ) • reflSum μ) := by
  have hr : ∀ i j : Fin d, reflOp d j * dunklOp μ i = dunklOp μ i * reflOp d j +
      if j = i then (2 : ℂ) • (reflOp d i * dunklOp μ i) else 0 := fun i j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; rw [reflOp_mul_dunklOp_self, two_smul]; abel
    · simp only [hji, ↓reduceIte, add_zero]; exact reflOp_mul_dunklOp_of_ne μ hji
  have hcross : ∀ i j : Fin d, coordOp d i * dunklOp μ j * (coordOp d j * dunklOp μ i) =
      (coordOp d i * coordOp d j) * (dunklOp μ i * dunklOp μ j) + coordOp d i * dunklOp μ i +
        (2 : ℂ) • ((coordOp d i * dunklOp μ i) * ((μ j : ℂ) • reflOp d j)) +
        if j = i then (4 * (μ i : ℂ)) • (coordOp d i * reflOp d i * dunklOp μ i) else 0 :=
    fun i j ↦ by
      have hs1 : coordOp d i * (dunklOp μ j * coordOp d j) * dunklOp μ i =
          (coordOp d i * coordOp d j) * (dunklOp μ i * dunklOp μ j) + coordOp d i * dunklOp μ i +
            (2 * (μ j : ℂ)) • (coordOp d i * (reflOp d j * dunklOp μ i)) := by
        rw [dunklOp_mul_coordOp]; simp only [↓reduceIte, mul_add, add_mul, mul_one, mul_smul_comm,
          Algebra.smul_mul_assoc, mul_assoc]; rw [dunklOp_comm μ j i]; abel
      have hs2 : (2 * (μ j : ℂ)) • (coordOp d i * (reflOp d j * dunklOp μ i)) =
          (2 : ℂ) • ((coordOp d i * dunklOp μ i) * ((μ j : ℂ) • reflOp d j)) +
            if j = i then (4 * (μ i : ℂ)) • (coordOp d i * reflOp d i * dunklOp μ i) else 0 := by
        rw [hr i j, mul_add, smul_add]; congr 1; · rw [mul_smul_comm, smul_smul, mul_assoc]
        · split_ifs with hji
          · subst hji; have h4 : (2 * (μ j : ℂ)) * 2 = 4 * (μ j : ℂ) := by ring
            rw [mul_smul_comm, smul_smul, h4, mul_assoc]
          · rw [mul_zero, smul_zero]
      calc coordOp d i * dunklOp μ j * (coordOp d j * dunklOp μ i)
          = coordOp d i * (dunklOp μ j * coordOp d j) * dunklOp μ i := by simp only [mul_assoc]
        _ = _ := by rw [hs1, hs2, ← add_assoc]
  have hdiag : (2 : ℂ) • (∑ i : Fin d, coordOp d i * (1 + (2 * (μ i : ℂ)) • reflOp d i) *
      dunklOp μ i) = (2 : ℂ) • dunklEuler μ +
        ∑ i : Fin d, (4 * (μ i : ℂ)) • (coordOp d i * reflOp d i * dunklOp μ i) := by
    have hd : ∀ i : Fin d, coordOp d i * (1 + (2 * (μ i : ℂ)) • reflOp d i) * dunklOp μ i =
        coordOp d i * dunklOp μ i + (2 * (μ i : ℂ)) • (coordOp d i * reflOp d i * dunklOp μ i) :=
      fun i ↦ by rw [mul_add, mul_one, add_mul, mul_smul_comm, Algebra.smul_mul_assoc]
    simp only [hd, Finset.sum_add_distrib, smul_add, ← dunklEuler_def, Finset.smul_sum, smul_smul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h4 : (2 : ℂ) * (2 * (μ i : ℂ)) = 4 * (μ i : ℂ) := by ring
    rw [h4]
  rw [dunklAngularSq_eq_double_sum, double_sum_same_eq]
  simp only [hcross, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    ← Finset.smul_sum, ← Finset.mul_sum, ← reflSum_def, ← Finset.sum_mul, ← dunklEuler_def]
  rw [eq_sub_of_add_eq (dunklEuler_sq_eq μ).symm]
  set S := ∑ i : Fin d, coordOp d i * (1 + (2 * (μ i : ℂ)) • reflOp d i) * dunklOp μ i
  set R := ∑ i : Fin d, (4 * (μ i : ℂ)) • (coordOp d i * reflOp d i * dunklOp μ i)
  have hlin : dunklEuler μ ^ 2 - S + (d : ℂ) • dunklEuler μ +
      (2 : ℂ) • (dunklEuler μ * reflSum μ) + R - (radialSqOp d * dunklLaplacian μ + S) =
      -(radialSqOp d * dunklLaplacian μ) + dunklEuler μ ^ 2 + (d : ℂ) • dunklEuler μ +
        (2 : ℂ) • (dunklEuler μ * reflSum μ) + R - (S + S) := by abel
  rw [hlin, ← two_smul ℂ S, hdiag, mul_add, mul_smul_comm, mul_one, mul_smul_comm, sub_smul,
    two_smul ℂ (dunklEuler μ)]; abel

@[simp] theorem commutatorOp_reflOp_dunklAngularSq (k : Fin d) :
    commutatorOp (reflOp d k) (dunklAngularSq μ) = 0 := by
  rw [dunklAngularSq_def, commutatorOp_smul_right, commutatorOp_sum_right,
    Finset.sum_eq_zero fun i _ ↦ ?_, smul_zero]
  rw [commutatorOp_sum_right]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hk : k = i ∨ k = j
  · exact commutatorOp_sq_of_anticommutatorOp_eq_zero
      (anticommutatorOp_reflOp_dunklAngular_of_eq μ hk)
  · push Not at hk; rw [commutatorOp_sq_right, commutatorOp_reflOp_dunklAngular_of_ne μ hk.1 hk.2,
      zero_mul, mul_zero, add_zero]

@[simp] theorem commutatorOp_reflSum_dunklAngularSq :
    commutatorOp (reflSum μ) (dunklAngularSq μ) = 0 := by
  rw [reflSum_def, commutatorOp_sum_left]; exact Finset.sum_eq_zero fun k _ ↦ by
    rw [commutatorOp_smul_left, commutatorOp_reflOp_dunklAngularSq, smul_zero]

@[simp] theorem commutatorOp_dunklLaplacian_dunklAngularSq :
    commutatorOp (dunklLaplacian μ) (dunklAngularSq μ) = 0 := by
  rw [dunklAngularSq_def, commutatorOp_smul_right, commutatorOp_sum_right,
    Finset.sum_eq_zero fun i _ ↦ ?_, smul_zero]
  rw [commutatorOp_sum_right]; exact Finset.sum_eq_zero fun j _ ↦ by
    rw [commutatorOp_sq_right, commutatorOp_dunklLaplacian_dunklAngular, zero_mul, mul_zero,
      add_zero]

end AngularMomentum

section RadialAngularAndSq
variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i j : Fin d)

@[simp] theorem commutatorOp_radialOp_dunklAngular :
    commutatorOp (radialOp d) (dunklAngular μ i j) = 0 := by
  rw [dunklAngular_def, commutatorOp_smul_right, commutatorOp_sub_right, commutatorOp_mul_right,
    commutatorOp_mul_right, commutatorOp_skew (radialOp d) (coordOp d i),
    commutatorOp_coordOp_radialOp, neg_zero, zero_mul, zero_add,
    commutatorOp_skew (radialOp d) (coordOp d j), commutatorOp_coordOp_radialOp, neg_zero,
    zero_mul, zero_add, commutatorOp_skew (radialOp d) (dunklOp μ j), commutatorOp_dunklOp_radialOp,
    commutatorOp_skew (radialOp d) (dunklOp μ i), commutatorOp_dunklOp_radialOp, mul_neg, mul_neg,
    ← mul_assoc, ← mul_assoc, coordOp_comm d i j, sub_self, smul_zero]

@[simp] theorem commutatorOp_radialInvOp_dunklAngular :
    commutatorOp (radialInvOp d) (dunklAngular μ i j) = 0 := by
  rw [dunklAngular_def, commutatorOp_smul_right, commutatorOp_sub_right, commutatorOp_mul_right,
    commutatorOp_mul_right, commutatorOp_skew (radialInvOp d) (coordOp d i),
    commutatorOp_coordOp_radialInvOp, neg_zero, zero_mul, zero_add,
    commutatorOp_skew (radialInvOp d) (coordOp d j), commutatorOp_coordOp_radialInvOp, neg_zero,
    zero_mul, zero_add, commutatorOp_skew (radialInvOp d) (dunklOp μ j),
    commutatorOp_dunklOp_radialInvOp, commutatorOp_skew (radialInvOp d) (dunklOp μ i),
    commutatorOp_dunklOp_radialInvOp, neg_neg, neg_neg, ← mul_assoc, ← mul_assoc,
    coordOp_comm d i j, sub_self, smul_zero]

/-- Spherical decomposition `J² = -r² Δ_μ + E_μ² + E_μ ((d - 2) · 1 + 2 S_μ)` written in terms of
`radialOp d ^ 2` (`d ≥ 1`). -/
theorem dunklAngularSq_eq_of_neZero : dunklAngularSq μ = -(radialOp d ^ 2 * dunklLaplacian μ) +
    dunklEuler μ ^ 2 + dunklEuler μ * (((d : ℂ) - 2) • 1 + (2 : ℂ) • reflSum μ) := by
  rw [radialOp_sq_eq_radialSqOp, dunklAngularSq_eq]

end RadialAngularAndSq

/-! ### Non-Vacuity Evaluation on `regularLocusOpens d` -/

/-- Evaluating `([E_μ, X_i] 1)(x)` at `x : regularLocusOpens d` yields `(1 + 2 μ_i) x_i`. -/
theorem commutatorOp_dunklEuler_coordOp_one_apply {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    (x : regularLocusOpens d) :
    commutatorOp (dunklEuler μ) (coordOp d i) 1 x = (1 + 2 * (μ i : ℂ)) * (x.val i : ℂ) := by
  rw [commutatorOp_dunklEuler_coordOp, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
    LinearMap.smul_apply, reflOp_one, coordOp_apply, IsAddApply.add_apply,
    IsSMulApply.smul_apply, IsOneApply.one_apply]
  ring

end DunklCalculus
