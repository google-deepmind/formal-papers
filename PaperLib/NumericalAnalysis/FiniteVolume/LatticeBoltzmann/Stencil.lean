module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Isotropic Lattice Velocity Stencils and Canonical Models

Reusable quadrature infrastructure for Lattice Boltzmann methods (LBM) and Lattice Kinetic
Schemes (LKS) on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$). Defines discrete $DdQq$ velocity
quadrature stencils `LatticeStencil d Q`, the fourth-order isotropy mixin `IsIsotropicStencil` at
sound speed squared $c_{\mathrm{s}}^2 = 1/3$, tensor-product composition of isotropic stencils, the
canonical `d1q3`, `d2q9`, `d3q19`, and `d3q27` lattices with weight positivity, and a sharp
counterexample showing that dropping the diagonal weights in `d2q9` preserves zeroth- through
third-order moments while violating fourth-order isotropy.

## Main definitions

* `PaperLib.NumericalAnalysis.LatticeBoltzmann.LatticeStencil`: discrete velocity–weight quadrature
  pair `(vel, weight)` on `EuclideanSpace ℝ (Fin d)` indexed by `Fin Q`.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.IsIsotropicStencil`: fourth-order isotropy typeclass
  at sound speed squared $c_{\mathrm{s}}^2 = 1/3$.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.LatticeStencil.tensorProd`: tensor product of
  quadrature stencils concatenating velocities and multiplying weights.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.d1q3`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q9`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.d3q19`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.d3q27`: canonical one-, two-, and three-dimensional
  lattice stencils.

## Main results

* `PaperLib.NumericalAnalysis.LatticeBoltzmann.isIsotropicStencil_def`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.isIsotropicStencil_iff`: unfolding characterizations
  of fourth-order isotropy.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_weight`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_weight_mul_vel`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_weight_mul_vel_mul_vel`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_weight_mul_vel_three`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_weight_mul_vel_four`: `@[simp]` moment API
  lemmas for isotropic stencils.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.instIsIsotropicStencilTensorProd`: tensor product of
  fourth-order isotropic stencils is fourth-order isotropic.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.instIsIsotropicStencilD1q3`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.instIsIsotropicStencilD2q9`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.instIsIsotropicStencilD3q19`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.instIsIsotropicStencilD3q27`: fourth-order isotropy
  instances for the canonical lattices, with strict weight positivity (`d1q3_weight_pos`,
  `d2q9_weight_pos`, `d3q19_weight_pos`, `d3q27_weight_pos`).
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.exists_not_isIsotropicStencil_d2q9Weights`: sharpness
  witness retaining `d2q9.vel` with weights `(1/3, 1/6, 1/6, 1/6, 1/6, 0, 0, 0, 0)` that satisfies
  zeroth- through third-order moments yet fails fourth-order isotropy.

## References

* Y. H. Qian, D. d'Humières, P. Lallemand, *Lattice BGK Models for Navier-Stokes Equation*,
  Europhysics Letters 17(6), 479–484 (1992). doi:10.1209/0295-5075/17/6/001
* S. Succi, *The Lattice Boltzmann Equation for Fluid Dynamics and Beyond*,
  Oxford University Press, Oxford (2001). doi:10.1093/oso/9780198503989.001.0001
* Yuta Tanabe, Kentaro Yaji, Kuniharu Ushijima, *Adjoint lattice kinetic scheme for topology
  optimization in fluid problems*, arXiv:2411.03090 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumericalAnalysis.LatticeBoltzmann

/-! ### 1. Discrete Lattice Stencils and Fourth-Order Isotropy -/

/-- Discrete `DdQq` lattice velocity quadrature stencil in `ℝ^d` consisting of `Q` discrete
lattice velocities `vel i ∈ EuclideanSpace ℝ (Fin d)` and quadrature weights `weight i : ℝ`. -/
@[ext]
structure LatticeStencil (d Q : ℕ) where
  /-- Discrete lattice velocity vectors `c_i ∈ ℝ^d` (`i : Fin Q`). -/
  vel : Fin Q → EuclideanSpace ℝ (Fin d)
  /-- Quadrature weights `w_i ∈ ℝ` (`i : Fin Q`). -/
  weight : Fin Q → ℝ

@[simp]
theorem vel_mk {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (w : Fin Q → ℝ) :
    (⟨v, w⟩ : LatticeStencil d Q).vel = v := rfl

@[simp]
theorem weight_mk {d Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin d)) (w : Fin Q → ℝ) :
    (⟨v, w⟩ : LatticeStencil d Q).weight = w := rfl

/-- Fourth-order isotropy condition on a `DdQq` lattice quadrature stencil `S` at sound speed
squared `c_s² = 1 / 3`, encoding the zeroth- through fourth-order discrete velocity moments. -/
class IsIsotropicStencil {d Q : ℕ} (S : LatticeStencil d Q) : Prop where
  /-- Zeroth-order weight normalization `∑ i, w_i = 1`. -/
  iso0 : ∑ i : Fin Q, S.weight i = 1
  /-- First-order vanishing moment `∑ i, w_i c_{iα} = 0`. -/
  iso1 : ∀ α : Fin d, ∑ i : Fin Q, S.weight i * S.vel i α = 0
  /-- Second-order isotropy `∑ i, w_i c_{iα} c_{iβ} = (1 / 3) δ_{αβ}`. -/
  iso2 : ∀ α β : Fin d,
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β = if α = β then 1 / 3 else 0
  /-- Third-order vanishing moment `∑ i, w_i c_{iα} c_{iβ} c_{iη} = 0`. -/
  iso3 : ∀ α β η : Fin d,
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η = 0
  /-- Fourth-order isotropy
  `∑ i, w_i c_{iα} c_{iβ} c_{iη} c_{iζ} = (δ_{αβ}δ_{ηζ} + δ_{αη}δ_{βζ} + δ_{αζ}δ_{βη}) / 9`. -/
  iso4 : ∀ α β η ζ : Fin d,
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η * S.vel i ζ =
      ((if α = β ∧ η = ζ then 1 else 0) + (if α = η ∧ β = ζ then 1 else 0) +
        (if α = ζ ∧ β = η then 1 else 0)) / 9

/-- Explicit conjunction characterizing `IsIsotropicStencil S`. -/
theorem isIsotropicStencil_def {d Q : ℕ} (S : LatticeStencil d Q) :
    IsIsotropicStencil S ↔
      (∑ i : Fin Q, S.weight i = 1) ∧
      (∀ α : Fin d, ∑ i : Fin Q, S.weight i * S.vel i α = 0) ∧
      (∀ α β : Fin d,
        ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β = if α = β then 1 / 3 else 0) ∧
      (∀ α β η : Fin d,
        ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η = 0) ∧
      (∀ α β η ζ : Fin d,
        ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η * S.vel i ζ =
          ((if α = β ∧ η = ζ then 1 else 0) + (if α = η ∧ β = ζ then 1 else 0) +
            (if α = ζ ∧ β = η then 1 else 0)) / 9) :=
  ⟨fun h ↦ ⟨h.iso0, h.iso1, h.iso2, h.iso3, h.iso4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0, h1, h2, h3, h4⟩⟩

/-- Equational characterization of `IsIsotropicStencil S`. -/
@[grind =]
theorem isIsotropicStencil_iff {d Q : ℕ} (S : LatticeStencil d Q) :
    IsIsotropicStencil S ↔
      (∑ i : Fin Q, S.weight i = 1) ∧
      (∀ α : Fin d, ∑ i : Fin Q, S.weight i * S.vel i α = 0) ∧
      (∀ α β : Fin d,
        ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β = if α = β then 1 / 3 else 0) ∧
      (∀ α β η : Fin d,
        ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η = 0) ∧
      (∀ α β η ζ : Fin d,
        ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η * S.vel i ζ =
          ((if α = β ∧ η = ζ then 1 else 0) + (if α = η ∧ β = ζ then 1 else 0) +
            (if α = ζ ∧ β = η then 1 else 0)) / 9) :=
  isIsotropicStencil_def S

section MomentAPI

variable {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]

/-- Zeroth-order weight normalization of an isotropic lattice stencil. -/
@[simp]
theorem sum_weight : ∑ i : Fin Q, S.weight i = 1 := IsIsotropicStencil.iso0

/-- First-order velocity moment of an isotropic lattice stencil vanishes. -/
@[simp]
theorem sum_weight_mul_vel (α : Fin d) : ∑ i : Fin Q, S.weight i * S.vel i α = 0 :=
  IsIsotropicStencil.iso1 α

/-- Second-order velocity moment of an isotropic lattice stencil equals `(1 / 3) δ_{αβ}`. -/
@[simp]
theorem sum_weight_mul_vel_mul_vel (α β : Fin d) :
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β = if α = β then 1 / 3 else 0 :=
  IsIsotropicStencil.iso2 α β

/-- Third-order velocity moment of an isotropic lattice stencil vanishes. -/
@[simp]
theorem sum_weight_mul_vel_three (α β η : Fin d) :
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η = 0 :=
  IsIsotropicStencil.iso3 α β η

/-- Fourth-order velocity moment of an isotropic lattice stencil equals
`(δ_{αβ}δ_{ηζ} + δ_{αη}δ_{βζ} + δ_{αζ}δ_{βη}) / 9`. -/
@[simp]
theorem sum_weight_mul_vel_four (α β η ζ : Fin d) :
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η * S.vel i ζ =
      ((if α = β ∧ η = ζ then 1 else 0) + (if α = η ∧ β = ζ then 1 else 0) +
        (if α = ζ ∧ β = η then 1 else 0)) / 9 :=
  IsIsotropicStencil.iso4 α β η ζ

end MomentAPI

/-! ### 2. Tensor-Product Composition of Lattice Stencils -/

section TensorProduct

/-- Tensor product of two lattice stencils `S₁ : LatticeStencil d₁ Q₁` and
`S₂ : LatticeStencil d₂ Q₂`, concatenating velocity vectors and multiplying quadrature weights. -/
@[expose]
def LatticeStencil.tensorProd {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂) :
    LatticeStencil (d₁ + d₂) (Q₁ * Q₂) where
  vel k :=
    let p := finProdFinEquiv.symm k
    WithLp.toLp 2 (Fin.append (S₁.vel p.1) (S₂.vel p.2))
  weight k :=
    let p := finProdFinEquiv.symm k
    S₁.weight p.1 * S₂.weight p.2

theorem LatticeStencil.tensorProd_def {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂) :
    S₁.tensorProd S₂ =
      { vel := fun k ↦
          let p := finProdFinEquiv.symm k
          WithLp.toLp 2 (Fin.append (S₁.vel p.1) (S₂.vel p.2))
        weight := fun k ↦
          let p := finProdFinEquiv.symm k
          S₁.weight p.1 * S₂.weight p.2 } := rfl

@[simp, grind =]
theorem LatticeStencil.tensorProd_vel {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂) (i : Fin Q₁) (j : Fin Q₂) :
    (S₁.tensorProd S₂).vel (finProdFinEquiv (i, j)) =
      WithLp.toLp 2 (Fin.append (S₁.vel i) (S₂.vel j)) := by
  simp only [LatticeStencil.tensorProd, Equiv.symm_apply_apply]

@[simp, grind =]
theorem LatticeStencil.tensorProd_weight {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂) (i : Fin Q₁) (j : Fin Q₂) :
    (S₁.tensorProd S₂).weight (finProdFinEquiv (i, j)) = S₁.weight i * S₂.weight j := by
  simp only [LatticeStencil.tensorProd, Equiv.symm_apply_apply]

private lemma fin_castAdd_ne_natAdd {m n : ℕ} (a : Fin m) (b : Fin n) :
    Fin.castAdd n a ≠ Fin.natAdd m b := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma fin_natAdd_ne_castAdd {m n : ℕ} (a : Fin n) (b : Fin m) :
    Fin.natAdd m a ≠ Fin.castAdd n b :=
  (fin_castAdd_ne_natAdd b a).symm

private lemma sum_tensorProd_weight_factor {Q₁ Q₂ : ℕ}
    (f : Fin Q₁ → ℝ) (g : Fin Q₂ → ℝ) :
    (∑ k : Fin (Q₁ * Q₂),
      f (finProdFinEquiv.symm k).1 * g (finProdFinEquiv.symm k).2) =
      (∑ i : Fin Q₁, f i) * (∑ j : Fin Q₂, g j) := by
  rw [← finProdFinEquiv.sum_comp]
  simp [Fintype.sum_prod_type, Finset.sum_mul_sum]

private lemma sum_tensorProd_one {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂)
    [IsIsotropicStencil S₁] [IsIsotropicStencil S₂] (α : Fin (d₁ + d₂)) :
    ∑ k : Fin (Q₁ * Q₂), (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k α = 0 := by
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) α
  · have h : (∑ k : Fin (Q₁ * Q₂),
        (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k (Fin.castAdd d₂ a)) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a) * (∑ j : Fin Q₂, S₂.weight j) := by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left]; ring
    rw [h, sum_weight_mul_vel, zero_mul]
  · have h : (∑ k : Fin (Q₁ * Q₂),
        (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k (Fin.natAdd d₁ a)) =
        (∑ i : Fin Q₁, S₁.weight i) * (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a) := by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_right]; ring
    rw [h, sum_weight_mul_vel, mul_zero]

private lemma sum_tensorProd_two {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂)
    [IsIsotropicStencil S₁] [IsIsotropicStencil S₂] (α β : Fin (d₁ + d₂)) :
    ∑ k : Fin (Q₁ * Q₂),
      (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k α *
        (S₁.tensorProd S₂).vel k β =
      if α = β then 1 / 3 else 0 := by
  refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) β)
    (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) β) α
  · have h : (∑ k : Fin (Q₁ * Q₂),
        (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k (Fin.castAdd d₂ a) *
          (S₁.tensorProd S₂).vel k (Fin.castAdd d₂ b)) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i b) *
          (∑ j : Fin Q₂, S₂.weight j) := by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left]; ring
    rw [h, sum_weight_mul_vel_mul_vel, sum_weight, mul_one]
    simp [Fin.castAdd_inj]
  · have h : (∑ k : Fin (Q₁ * Q₂),
        (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k (Fin.castAdd d₂ a) *
          (S₁.tensorProd S₂).vel k (Fin.natAdd d₁ b)) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j b) := by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring
    rw [h, sum_weight_mul_vel, zero_mul]
    simp [fin_castAdd_ne_natAdd]
  · have h : (∑ k : Fin (Q₁ * Q₂),
        (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k (Fin.natAdd d₁ a) *
          (S₁.tensorProd S₂).vel k (Fin.castAdd d₂ b)) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i b) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a) := by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring
    rw [h, sum_weight_mul_vel, zero_mul]
    simp [fin_natAdd_ne_castAdd]
  · have h : (∑ k : Fin (Q₁ * Q₂),
        (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k (Fin.natAdd d₁ a) *
          (S₁.tensorProd S₂).vel k (Fin.natAdd d₁ b)) =
        (∑ i : Fin Q₁, S₁.weight i) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j b) := by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_right]; ring
    rw [h, sum_weight, one_mul, sum_weight_mul_vel_mul_vel]
    simp [Fin.natAdd_inj]

private lemma sum_tensorProd_three {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂)
    [IsIsotropicStencil S₁] [IsIsotropicStencil S₂] (α β η : Fin (d₁ + d₂)) :
    ∑ k : Fin (Q₁ * Q₂),
      (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k α *
        (S₁.tensorProd S₂).vel k β * (S₁.tensorProd S₂).vel k η = 0 := by
  refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) η)
      (fun b ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) η) β)
    (fun a ↦ Fin.addCases (fun b ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) η)
      (fun b ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) η) β) α
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i b * S₁.vel i c) *
          (∑ j : Fin Q₂, S₂.weight j) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left]; ring]
    simp
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i b) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j c) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i c) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j b) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j b * S₂.vel j c) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i b * S₁.vel i c) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i b) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j c) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i c) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j b) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j b * S₂.vel j c) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_right]; ring]
    simp

private lemma sum_tensorProd_four {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂)
    [IsIsotropicStencil S₁] [IsIsotropicStencil S₂] (α β η ζ : Fin (d₁ + d₂)) :
    ∑ k : Fin (Q₁ * Q₂),
      (S₁.tensorProd S₂).weight k * (S₁.tensorProd S₂).vel k α *
        (S₁.tensorProd S₂).vel k β * (S₁.tensorProd S₂).vel k η *
        (S₁.tensorProd S₂).vel k ζ =
      ((if α = β ∧ η = ζ then 1 else 0) + (if α = η ∧ β = ζ then 1 else 0) +
        (if α = ζ ∧ β = η then 1 else 0)) / 9 := by
  refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ Fin.addCases (fun c ↦ Fin.addCases
      (fun e ↦ ?_) (fun e ↦ ?_) ζ) (fun c ↦ Fin.addCases (fun e ↦ ?_) (fun e ↦ ?_) ζ) η)
    (fun b ↦ Fin.addCases (fun c ↦ Fin.addCases (fun e ↦ ?_) (fun e ↦ ?_) ζ)
      (fun c ↦ Fin.addCases (fun e ↦ ?_) (fun e ↦ ?_) ζ) η) β)
    (fun a ↦ Fin.addCases (fun b ↦ Fin.addCases (fun c ↦ Fin.addCases
      (fun e ↦ ?_) (fun e ↦ ?_) ζ) (fun c ↦ Fin.addCases (fun e ↦ ?_) (fun e ↦ ?_) ζ) η)
    (fun b ↦ Fin.addCases (fun c ↦ Fin.addCases (fun e ↦ ?_) (fun e ↦ ?_) ζ)
      (fun c ↦ Fin.addCases (fun e ↦ ?_) (fun e ↦ ?_) ζ) η) β) α
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i b * S₁.vel i c * S₁.vel i e) *
          (∑ j : Fin Q₂, S₂.weight j) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left]; ring]
    simp [Fin.castAdd_inj]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i b * S₁.vel i c) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j e) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp [fin_castAdd_ne_natAdd]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i b * S₁.vel i e) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j c) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp [fin_castAdd_ne_natAdd, fin_natAdd_ne_castAdd]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i b) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j c * S₂.vel j e) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    by_cases h1 : a = b <;> by_cases h2 : c = e <;>
      simp [h1, h2, Fin.castAdd_inj, Fin.natAdd_inj, fin_castAdd_ne_natAdd]; norm_num
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i c * S₁.vel i e) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j b) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp [fin_castAdd_ne_natAdd, fin_natAdd_ne_castAdd]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i c) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j b * S₂.vel j e) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    by_cases h1 : a = c <;> by_cases h2 : b = e <;>
      simp [h1, h2, Fin.castAdd_inj, Fin.natAdd_inj, fin_castAdd_ne_natAdd,
        fin_natAdd_ne_castAdd]; norm_num
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a * S₁.vel i e) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j b * S₂.vel j c) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    by_cases h1 : a = e <;> by_cases h2 : b = c <;>
      simp [h1, h2, Fin.castAdd_inj, Fin.natAdd_inj, fin_castAdd_ne_natAdd,
        fin_natAdd_ne_castAdd]; norm_num
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i a) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j b * S₂.vel j c * S₂.vel j e) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp [fin_castAdd_ne_natAdd]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i b * S₁.vel i c * S₁.vel i e) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp [fin_natAdd_ne_castAdd]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i b * S₁.vel i c) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j e) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    by_cases h1 : a = e <;> by_cases h2 : b = c <;>
      simp [h1, h2, Fin.castAdd_inj, Fin.natAdd_inj, fin_castAdd_ne_natAdd,
        fin_natAdd_ne_castAdd]; norm_num
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i b * S₁.vel i e) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j c) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    by_cases h1 : a = c <;> by_cases h2 : b = e <;>
      simp [h1, h2, Fin.castAdd_inj, Fin.natAdd_inj, fin_castAdd_ne_natAdd,
        fin_natAdd_ne_castAdd]; norm_num
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i b) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j c * S₂.vel j e) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp [fin_castAdd_ne_natAdd, fin_natAdd_ne_castAdd]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i c * S₁.vel i e) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j b) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    by_cases h1 : a = b <;> by_cases h2 : c = e <;>
      simp [h1, h2, Fin.castAdd_inj, Fin.natAdd_inj, fin_natAdd_ne_castAdd]; norm_num
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i c) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j b * S₂.vel j e) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp [fin_castAdd_ne_natAdd, fin_natAdd_ne_castAdd]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i * S₁.vel i e) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j b * S₂.vel j c) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_left, Fin.append_right]; ring]
    simp [fin_natAdd_ne_castAdd]
  · rw [show (∑ k : Fin (Q₁ * Q₂), _) =
        (∑ i : Fin Q₁, S₁.weight i) *
          (∑ j : Fin Q₂, S₂.weight j * S₂.vel j a * S₂.vel j b * S₂.vel j c * S₂.vel j e) by
      rw [← sum_tensorProd_weight_factor]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LatticeStencil.tensorProd, Fin.append_right]; ring]
    simp [Fin.natAdd_inj]

/-- The tensor product of two fourth-order isotropic lattice stencils is fourth-order
isotropic. -/
instance instIsIsotropicStencilTensorProd {d₁ d₂ Q₁ Q₂ : ℕ}
    (S₁ : LatticeStencil d₁ Q₁) (S₂ : LatticeStencil d₂ Q₂)
    [IsIsotropicStencil S₁] [IsIsotropicStencil S₂] :
    IsIsotropicStencil (S₁.tensorProd S₂) where
  iso0 := by
    rw [show (∑ k : Fin (Q₁ * Q₂), (S₁.tensorProd S₂).weight k) =
        (∑ i : Fin Q₁, S₁.weight i) * (∑ j : Fin Q₂, S₂.weight j) from
      sum_tensorProd_weight_factor S₁.weight S₂.weight, sum_weight, sum_weight, mul_one]
  iso1 := sum_tensorProd_one S₁ S₂
  iso2 := sum_tensorProd_two S₁ S₂
  iso3 := sum_tensorProd_three S₁ S₂
  iso4 := sum_tensorProd_four S₁ S₂

end TensorProduct

/-! ### 3. Canonical D1Q3, D2Q9, D3Q19, and D3Q27 Lattices -/

/-- Canonical one-dimensional three-velocity (`D1Q3`) lattice stencil with velocities
`0`, `1`, `-1` and weights `2 / 3`, `1 / 6`, `1 / 6`. -/
@[expose]
noncomputable def d1q3 : LatticeStencil 1 3 where
  vel := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  weight := ![2 / 3, 1 / 6, 1 / 6]

theorem d1q3_def : d1q3 =
    { vel := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
      weight := ![2 / 3, 1 / 6, 1 / 6] } := rfl

@[simp, grind =]
theorem d1q3_vel_apply (i : Fin 3) :
    d1q3.vel i =
      (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]] :
        Fin 3 → EuclideanSpace ℝ (Fin 1)) i := rfl

@[simp, grind =]
theorem d1q3_weight_apply (i : Fin 3) :
    d1q3.weight i = (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) i := rfl

/-- Every quadrature weight of `d1q3` is strictly positive. -/
theorem d1q3_weight_pos (i : Fin 3) : 0 < d1q3.weight i := by
  fin_cases i <;> norm_num [d1q3]

/-- The canonical `D1Q3` lattice stencil satisfies fourth-order isotropy. -/
instance instIsIsotropicStencilD1q3 : IsIsotropicStencil d1q3 where
  iso0 := by simp [d1q3, Fin.sum_univ_three]; norm_num
  iso1 α := by fin_cases α; simp [d1q3, Fin.sum_univ_three]
  iso2 α β := by fin_cases α; fin_cases β; simp [d1q3, Fin.sum_univ_three]; norm_num
  iso3 α β η := by fin_cases α; fin_cases β; fin_cases η; simp [d1q3, Fin.sum_univ_three]
  iso4 α β η ζ := by
    fin_cases α; fin_cases β; fin_cases η; fin_cases ζ
    simp [d1q3, Fin.sum_univ_three]; norm_num

/-- Canonical two-dimensional nine-velocity (`D2Q9`) lattice stencil with velocities
`c_0 = (0,0)`, `c_1 = (1,0)`, `c_2 = (0,1)`, `c_3 = (-1,0)`, `c_4 = (0,-1)`, `c_5 = (1,1)`,
`c_6 = (-1,1)`, `c_7 = (-1,-1)`, `c_8 = (1,-1)` and weights `4/9`, `1/9`, `1/36`. -/
@[expose]
noncomputable def d2q9 : LatticeStencil 2 9 where
  vel := ![
    WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, -1],
    WithLp.toLp 2 ![1, 1],
    WithLp.toLp 2 ![-1, 1],
    WithLp.toLp 2 ![-1, -1],
    WithLp.toLp 2 ![1, -1]
  ]
  weight := ![4 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 36, 1 / 36, 1 / 36, 1 / 36]

theorem d2q9_def : d2q9 =
    { vel := ![
        WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![-1, 0],
        WithLp.toLp 2 ![0, -1],
        WithLp.toLp 2 ![1, 1],
        WithLp.toLp 2 ![-1, 1],
        WithLp.toLp 2 ![-1, -1],
        WithLp.toLp 2 ![1, -1]
      ]
      weight := ![4 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 36, 1 / 36, 1 / 36, 1 / 36] } := rfl

@[simp, grind =]
theorem d2q9_vel_apply (i : Fin 9) :
    d2q9.vel i = (![
      WithLp.toLp 2 ![0, 0],
      WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![0, 1],
      WithLp.toLp 2 ![-1, 0],
      WithLp.toLp 2 ![0, -1],
      WithLp.toLp 2 ![1, 1],
      WithLp.toLp 2 ![-1, 1],
      WithLp.toLp 2 ![-1, -1],
      WithLp.toLp 2 ![1, -1]
    ] : Fin 9 → EuclideanSpace ℝ (Fin 2)) i := rfl

@[simp, grind =]
theorem d2q9_weight_apply (i : Fin 9) :
    d2q9.weight i =
      (![4 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 36, 1 / 36, 1 / 36, 1 / 36] : Fin 9 → ℝ) i :=
  rfl

/-- Every quadrature weight of `d2q9` is strictly positive. -/
theorem d2q9_weight_pos (i : Fin 9) : 0 < d2q9.weight i := by
  fin_cases i <;> norm_num [d2q9]

private def d2q9VelInt : Fin 9 → Fin 2 → ℤ :=
  ![![0, 0], ![1, 0], ![0, 1], ![-1, 0], ![0, -1], ![1, 1], ![-1, 1], ![-1, -1], ![1, -1]]

private def d2q9Weight36 : Fin 9 → ℤ := ![16, 4, 4, 4, 4, 1, 1, 1, 1]

private lemma d2q9_vel_eq_int (i : Fin 9) (α : Fin 2) :
    d2q9.vel i α = (d2q9VelInt i α : ℝ) := by
  fin_cases i <;> fin_cases α <;> norm_num [d2q9, d2q9VelInt]

private lemma d2q9_weight_eq_int (i : Fin 9) :
    d2q9.weight i = (d2q9Weight36 i : ℝ) / 36 := by
  fin_cases i <;> norm_num [d2q9, d2q9Weight36]

private lemma d2q9_iso0_int : ∑ i : Fin 9, d2q9Weight36 i = 36 := by decide

private lemma d2q9_iso1_int : ∀ α : Fin 2, ∑ i : Fin 9, d2q9Weight36 i * d2q9VelInt i α = 0 := by
  decide

private lemma d2q9_iso2_int :
    ∀ α β : Fin 2, ∑ i : Fin 9, d2q9Weight36 i * d2q9VelInt i α * d2q9VelInt i β =
      if α = β then 12 else 0 := by decide

private lemma d2q9_iso3_int :
    ∀ α β η : Fin 2,
      ∑ i : Fin 9, d2q9Weight36 i * d2q9VelInt i α * d2q9VelInt i β * d2q9VelInt i η = 0 := by
  decide

private lemma d2q9_iso4_int :
    ∀ α β η ζ : Fin 2,
      ∑ i : Fin 9, d2q9Weight36 i * d2q9VelInt i α * d2q9VelInt i β * d2q9VelInt i η *
        d2q9VelInt i ζ =
      4 * ((if α = β ∧ η = ζ then 1 else 0) + (if α = η ∧ β = ζ then 1 else 0) +
        (if α = ζ ∧ β = η then 1 else 0)) := by decide

/-- The canonical `D2Q9` lattice stencil satisfies fourth-order isotropy. -/
instance instIsIsotropicStencilD2q9 : IsIsotropicStencil d2q9 where
  iso0 := by
    simp_rw [d2q9_weight_eq_int, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) d2q9_iso0_int
    push_cast at h
    linarith
  iso1 α := by
    simp_rw [d2q9_weight_eq_int, d2q9_vel_eq_int, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) (d2q9_iso1_int α)
    push_cast at h
    rw [h, zero_div]
  iso2 α β := by
    simp_rw [d2q9_weight_eq_int, d2q9_vel_eq_int, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) (d2q9_iso2_int α β)
    push_cast at h
    rw [h]
    split_ifs <;> norm_num
  iso3 α β η := by
    simp_rw [d2q9_weight_eq_int, d2q9_vel_eq_int, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) (d2q9_iso3_int α β η)
    push_cast at h
    rw [h, zero_div]
  iso4 α β η ζ := by
    simp_rw [d2q9_weight_eq_int, d2q9_vel_eq_int, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) (d2q9_iso4_int α β η ζ)
    push_cast at h
    rw [h]
    ring_nf

/-- Canonical three-dimensional nineteen-velocity (`D3Q19`) lattice stencil with rest weight
`1/3`, six axial velocities `(±1,0,0)` (and permutations) of weight `1/18`, and twelve
face-diagonal velocities `(±1,±1,0)` (and permutations) of weight `1/36`. -/
@[expose]
noncomputable def d3q19 : LatticeStencil 3 19 where
  vel := ![
    WithLp.toLp 2 ![0, 0, 0],
    WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![-1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, -1, 0],
    WithLp.toLp 2 ![0, 0, 1],
    WithLp.toLp 2 ![0, 0, -1],
    WithLp.toLp 2 ![1, 1, 0],
    WithLp.toLp 2 ![-1, 1, 0],
    WithLp.toLp 2 ![-1, -1, 0],
    WithLp.toLp 2 ![1, -1, 0],
    WithLp.toLp 2 ![1, 0, 1],
    WithLp.toLp 2 ![-1, 0, 1],
    WithLp.toLp 2 ![-1, 0, -1],
    WithLp.toLp 2 ![1, 0, -1],
    WithLp.toLp 2 ![0, 1, 1],
    WithLp.toLp 2 ![0, -1, 1],
    WithLp.toLp 2 ![0, -1, -1],
    WithLp.toLp 2 ![0, 1, -1]
  ]
  weight := ![
    1 / 3,
    1 / 18, 1 / 18, 1 / 18, 1 / 18, 1 / 18, 1 / 18,
    1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36,
    1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36
  ]

theorem d3q19_def : d3q19 =
    { vel := ![
        WithLp.toLp 2 ![0, 0, 0],
        WithLp.toLp 2 ![1, 0, 0],
        WithLp.toLp 2 ![-1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0],
        WithLp.toLp 2 ![0, -1, 0],
        WithLp.toLp 2 ![0, 0, 1],
        WithLp.toLp 2 ![0, 0, -1],
        WithLp.toLp 2 ![1, 1, 0],
        WithLp.toLp 2 ![-1, 1, 0],
        WithLp.toLp 2 ![-1, -1, 0],
        WithLp.toLp 2 ![1, -1, 0],
        WithLp.toLp 2 ![1, 0, 1],
        WithLp.toLp 2 ![-1, 0, 1],
        WithLp.toLp 2 ![-1, 0, -1],
        WithLp.toLp 2 ![1, 0, -1],
        WithLp.toLp 2 ![0, 1, 1],
        WithLp.toLp 2 ![0, -1, 1],
        WithLp.toLp 2 ![0, -1, -1],
        WithLp.toLp 2 ![0, 1, -1]
      ]
      weight := ![
        1 / 3,
        1 / 18, 1 / 18, 1 / 18, 1 / 18, 1 / 18, 1 / 18,
        1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36,
        1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36
      ] } := rfl

@[simp, grind =]
theorem d3q19_vel_apply (i : Fin 19) :
    d3q19.vel i =
      (![
        WithLp.toLp 2 ![0, 0, 0],
        WithLp.toLp 2 ![1, 0, 0],
        WithLp.toLp 2 ![-1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0],
        WithLp.toLp 2 ![0, -1, 0],
        WithLp.toLp 2 ![0, 0, 1],
        WithLp.toLp 2 ![0, 0, -1],
        WithLp.toLp 2 ![1, 1, 0],
        WithLp.toLp 2 ![-1, 1, 0],
        WithLp.toLp 2 ![-1, -1, 0],
        WithLp.toLp 2 ![1, -1, 0],
        WithLp.toLp 2 ![1, 0, 1],
        WithLp.toLp 2 ![-1, 0, 1],
        WithLp.toLp 2 ![-1, 0, -1],
        WithLp.toLp 2 ![1, 0, -1],
        WithLp.toLp 2 ![0, 1, 1],
        WithLp.toLp 2 ![0, -1, 1],
        WithLp.toLp 2 ![0, -1, -1],
        WithLp.toLp 2 ![0, 1, -1]
      ] : Fin 19 → EuclideanSpace ℝ (Fin 3)) i := rfl

@[simp, grind =]
theorem d3q19_weight_apply (i : Fin 19) :
    d3q19.weight i =
      (![
        1 / 3,
        1 / 18, 1 / 18, 1 / 18, 1 / 18, 1 / 18, 1 / 18,
        1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36,
        1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36, 1 / 36
      ] : Fin 19 → ℝ) i := rfl

/-- Every quadrature weight of `d3q19` is strictly positive. -/
theorem d3q19_weight_pos (i : Fin 19) : 0 < d3q19.weight i := by
  fin_cases i <;> norm_num [d3q19]

private def d3q19VelInt : Fin 19 → Fin 3 → ℤ :=
  ![
    ![0, 0, 0],
    ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
    ![1, 1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, -1, 0],
    ![1, 0, 1], ![-1, 0, 1], ![-1, 0, -1], ![1, 0, -1],
    ![0, 1, 1], ![0, -1, 1], ![0, -1, -1], ![0, 1, -1]
  ]

private def d3q19Weight36 : Fin 19 → ℤ :=
  ![12, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private lemma d3q19_vel_eq_int (i : Fin 19) (α : Fin 3) :
    d3q19.vel i α = (d3q19VelInt i α : ℝ) := by
  fin_cases i <;> fin_cases α <;> norm_num [d3q19, d3q19VelInt]

private lemma d3q19_weight_eq_int (i : Fin 19) :
    d3q19.weight i = (d3q19Weight36 i : ℝ) / 36 := by
  fin_cases i <;> norm_num [d3q19, d3q19Weight36]

private lemma d3q19_iso0_int : ∑ i : Fin 19, d3q19Weight36 i = 36 := by decide

private lemma d3q19_iso1_int :
    ∀ α : Fin 3, ∑ i : Fin 19, d3q19Weight36 i * d3q19VelInt i α = 0 := by decide

private lemma d3q19_iso2_int :
    ∀ α β : Fin 3, ∑ i : Fin 19, d3q19Weight36 i * d3q19VelInt i α * d3q19VelInt i β =
      if α = β then 12 else 0 := by decide

private lemma d3q19_iso3_int :
    ∀ α β η : Fin 3,
      ∑ i : Fin 19, d3q19Weight36 i * d3q19VelInt i α * d3q19VelInt i β * d3q19VelInt i η = 0 := by
  decide

private lemma d3q19_iso4_int :
    ∀ α β η ζ : Fin 3,
      ∑ i : Fin 19, d3q19Weight36 i * d3q19VelInt i α * d3q19VelInt i β * d3q19VelInt i η *
        d3q19VelInt i ζ =
      4 * ((if α = β ∧ η = ζ then 1 else 0) + (if α = η ∧ β = ζ then 1 else 0) +
        (if α = ζ ∧ β = η then 1 else 0)) := by decide

/-- The canonical `D3Q19` lattice stencil satisfies fourth-order isotropy. -/
instance instIsIsotropicStencilD3q19 : IsIsotropicStencil d3q19 where
  iso0 := by
    simp_rw [d3q19_weight_eq_int, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) d3q19_iso0_int
    push_cast at h
    linarith
  iso1 α := by
    simp_rw [d3q19_weight_eq_int, d3q19_vel_eq_int, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) (d3q19_iso1_int α)
    push_cast at h
    rw [h, zero_div]
  iso2 α β := by
    simp_rw [d3q19_weight_eq_int, d3q19_vel_eq_int, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) (d3q19_iso2_int α β)
    push_cast at h
    rw [h]
    split_ifs <;> norm_num
  iso3 α β η := by
    simp_rw [d3q19_weight_eq_int, d3q19_vel_eq_int, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) (d3q19_iso3_int α β η)
    push_cast at h
    rw [h, zero_div]
  iso4 α β η ζ := by
    simp_rw [d3q19_weight_eq_int, d3q19_vel_eq_int, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℝ)) (d3q19_iso4_int α β η ζ)
    push_cast at h
    rw [h]
    ring_nf

/-- Canonical three-dimensional twenty-seven-velocity (`D3Q27`) lattice stencil constructed as
the threefold tensor product `(d1q3 ⊗ d1q3) ⊗ d1q3` over `{-1, 0, 1}³`. -/
@[expose]
noncomputable def d3q27 : LatticeStencil 3 27 :=
  (d1q3.tensorProd d1q3).tensorProd d1q3

theorem d3q27_def : d3q27 = (d1q3.tensorProd d1q3).tensorProd d1q3 := rfl

@[simp, grind =]
theorem d3q27_vel_apply (i j k : Fin 3) :
    d3q27.vel (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      WithLp.toLp 2 (Fin.append (WithLp.toLp 2 (Fin.append (d1q3.vel i) (d1q3.vel j)))
        (d1q3.vel k)) := by
  rw [d3q27_def, LatticeStencil.tensorProd_vel, LatticeStencil.tensorProd_vel]

@[simp, grind =]
theorem d3q27_weight_apply (i j k : Fin 3) :
    d3q27.weight (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      d1q3.weight i * d1q3.weight j * d1q3.weight k := by
  rw [d3q27_def, LatticeStencil.tensorProd_weight, LatticeStencil.tensorProd_weight]

/-- Every quadrature weight of `d3q27` is strictly positive. -/
theorem d3q27_weight_pos (i : Fin 27) : 0 < d3q27.weight i := by
  dsimp [d3q27, LatticeStencil.tensorProd]
  exact mul_pos (mul_pos (d1q3_weight_pos _) (d1q3_weight_pos _)) (d1q3_weight_pos _)

/-- The canonical `D3Q27` lattice stencil satisfies fourth-order isotropy. -/
instance instIsIsotropicStencilD3q27 : IsIsotropicStencil d3q27 := by
  dsimp [d3q27]
  infer_instance

/-! ### 4. Sharpness Witness: Dropping Diagonal Weights in D2Q9 -/

/-- Negative sharpness witness: retaining `d2q9.vel` with the axial-only weights
`(1/3, 1/6, 1/6, 1/6, 1/6, 0, 0, 0, 0)` (dropping diagonal weights `w_5, ..., w_8`) satisfies the
zeroth- through third-order moment conditions yet fails fourth-order isotropy. -/
theorem exists_not_isIsotropicStencil_d2q9Weights :
    ∃ S : LatticeStencil 2 9,
      S.vel = d2q9.vel ∧
      (∑ i : Fin 9, S.weight i = 1) ∧
      (∀ α : Fin 2, ∑ i : Fin 9, S.weight i * S.vel i α = 0) ∧
      (∀ α β : Fin 2,
        ∑ i : Fin 9, S.weight i * S.vel i α * S.vel i β = if α = β then 1 / 3 else 0) ∧
      (∀ α β η : Fin 2,
        ∑ i : Fin 9, S.weight i * S.vel i α * S.vel i β * S.vel i η = 0) ∧
      ¬ IsIsotropicStencil S := by
  refine ⟨⟨d2q9.vel, ![1 / 3, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 0, 0, 0, 0]⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]; norm_num
  · intro α; fin_cases α <;> simp [d2q9, Fin.sum_univ_succ]
  · intro α β; fin_cases α <;> fin_cases β <;> simp [d2q9, Fin.sum_univ_succ] <;> norm_num
  · intro α β η; fin_cases α <;> fin_cases β <;> fin_cases η <;>
      simp [d2q9, Fin.sum_univ_succ]
  · intro hIso
    have h4 := sum_weight_mul_vel_four
      (⟨d2q9.vel, ![1 / 3, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 0, 0, 0, 0]⟩ : LatticeStencil 2 9)
      0 0 1 1
    simp [d2q9, Fin.sum_univ_succ] at h4

end PaperLib.NumericalAnalysis.LatticeBoltzmann

end
