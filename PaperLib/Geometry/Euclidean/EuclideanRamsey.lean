/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Simplex

/-!
# Euclidean Ramsey and Gallai–Ramsey Theory

Foundations of Euclidean Ramsey and Euclidean Gallai–Ramsey theory on `EuclideanSpace ℝ (Fin d)`,
including orthogonal coordinate concatenation, Cartesian products of point configurations, regular
simplex point configurations and canonical coordinate models, monochromatic and rainbow arrow
relations, De Bruijn–Erdős compactness, the Erdős–Graham–Montgomery–Rothschild–Spencer–Straus
Cartesian product theorem, Euclidean Ramseyness of all regular simplices, and non-sphericity and
non-Ramseyness of the collinear three-point configuration.

## Main declarations

* `EuclideanSpace.concat`, `EuclideanSpace.appendLinearIsometryEquiv`,
  `EuclideanSpace.padLinearIsometry`: orthogonal coordinate concatenation, its `L²`-product linear
  isometry equivalence, and isometric zero-padding embeddings across dimensions.
* `Set.euclideanProd`, `Finset.euclideanProd`, `Set.ncard_euclideanProd`,
  `Set.AreCongruent.euclideanProd`: Cartesian products `K₁ * K₂` of Euclidean point configurations,
  cardinality multiplicativity, factor embeddings, and congruence invariance.
* `Set.IsRegularSimplexConfig`, `EuclideanSpace.regularSimplexCoord`,
  `EuclideanSpace.regularSimplexCoordFinset`, `EuclideanSpace.regularCoordSimplex`: intrinsic
  `k`-dimensional regular simplex point configurations, canonical coordinate models `Q_{s, a}`,
  uniqueness up to congruence, sphericity, and realization as regular equilateral `Affine.Simplex`.
* `Set.IsMonoConfig`, `Set.IsRainbowConfig`, `EuclideanSpace.ArrowsRamsey`,
  `EuclideanSpace.IsEuclideanRamsey`, `EuclideanSpace.ArrowsGallaiRamsey`,
  `EuclideanSpace.IsEuclideanGallaiRamsey`: monochromatic, rainbow, Euclidean Ramsey, and Euclidean
  Gallai–Ramsey predicates together with congruence invariance, dimension/color monotonicity,
  hereditary subconfiguration closure, and the rainbow cardinality obstruction.
* `EuclideanSpace.arrowsRamsey_iff_exists_finset`,
  `EuclideanSpace.arrowsGallaiRamsey_iff_exists_finset`: De Bruijn–Erdős compactness for Euclidean
  Ramsey and Euclidean Gallai–Ramsey arrow relations.
* `EuclideanSpace.IsEuclideanRamsey.euclideanProd`: Cartesian product theorem for Euclidean Ramsey
  configurations.
* `Set.IsRegularSimplexConfig.arrowsRamsey_hypergraphRamsey`,
  `Set.IsRegularSimplexConfig.isEuclideanRamsey_of_pos`,
  `Set.IsRegularSimplexConfig.isEuclideanRamsey`,
  `EuclideanSpace.isEuclideanRamsey_regularSimplexCoord`: every regular simplex is Euclidean Ramsey.
* `EuclideanSpace.collinearThreeConfig`, `EuclideanSpace.not_isSpherical_collinearThreeConfig`,
  `EuclideanSpace.not_arrowsRamsey_six_collinearThreeConfig`,
  `EuclideanSpace.not_isEuclideanRamsey_collinearThreeConfig`: non-sphericity and non-Ramseyness of
  the collinear three-point configuration `l₃ = {-1, 0, 1}`.

## References

* Isabel McGuigan, Katherine Pan, *Bipartite and Euclidean Gallai-Ramsey Theory*,
  arXiv:2410.07634 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

/-! ## Section 1: Concatenation Isometries and Cartesian Products of Point Configurations -/

namespace EuclideanSpace

section Concat

variable {d₁ d₂ : ℕ}

/-- Orthogonal coordinate concatenation of `x ∈ ℝ^{d₁}` and `y ∈ ℝ^{d₂}` in `ℝ^{d₁ + d₂}`. -/
@[expose] noncomputable def concat (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

theorem concat_def (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) :
    concat x y = WithLp.toLp 2 (Fin.append x.ofLp y.ofLp) := rfl

@[simp, grind =]
theorem concat_apply_castAdd (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂))
    (i : Fin d₁) : concat x y (Fin.castAdd d₂ i) = x i := by simp [concat]

@[simp, grind =]
theorem concat_apply_natAdd (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂))
    (j : Fin d₂) : concat x y (Fin.natAdd d₁ j) = y j := by simp [concat]

@[simp, grind =]
theorem concat_zero :
    concat (0 : EuclideanSpace ℝ (Fin d₁)) (0 : EuclideanSpace ℝ (Fin d₂)) = 0 := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Componentwise additivity of `EuclideanSpace.concat`. -/
theorem concat_add (x₁ x₂ : EuclideanSpace ℝ (Fin d₁)) (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    concat (x₁ + x₂) (y₁ + y₂) = concat x₁ y₁ + concat x₂ y₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Componentwise subtraction for `EuclideanSpace.concat`. -/
theorem concat_sub (x₁ x₂ : EuclideanSpace ℝ (Fin d₁)) (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    concat (x₁ - x₂) (y₁ - y₂) = concat x₁ y₁ - concat x₂ y₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Scalar multiplication commutes with `EuclideanSpace.concat`. -/
theorem concat_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) :
    concat (c • x) (c • y) = c • concat x y := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp, grind =]
theorem concat_inj {x₁ x₂ : EuclideanSpace ℝ (Fin d₁)} {y₁ y₂ : EuclideanSpace ℝ (Fin d₂)} :
    concat x₁ y₁ = concat x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  · ext i; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (d₁ + d₂)) ↦ z (Fin.castAdd d₂ i)) h
  · ext j; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (d₁ + d₂)) ↦ z (Fin.natAdd d₁ j)) h

/-- Uncurried injectivity of `EuclideanSpace.concat`. -/
theorem concat_injective :
    Function.Injective (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      concat p.1 p.2) :=
  fun _ _ h ↦ Prod.ext (concat_inj.mp h).1 (concat_inj.mp h).2

/-- Concatenating two standard basis multiples decomposes as a sum in `ℝ^{d₁ + d₂}`. -/
theorem concat_single_single (i : Fin d₁) (a : ℝ) (j : Fin d₂) (b : ℝ) :
    concat (EuclideanSpace.single i a) (EuclideanSpace.single j b) =
      EuclideanSpace.single (Fin.castAdd d₂ i) a + EuclideanSpace.single (Fin.natAdd d₁ j) b := by
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · have hne : Fin.castAdd d₂ i' ≠ Fin.natAdd d₁ j := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp [PiLp.single_apply, Fin.castAdd_inj, hne]
  · have hne : Fin.natAdd d₁ j' ≠ Fin.castAdd d₂ i := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp [PiLp.single_apply, hne]

/-- Orthogonality of block concatenation: the inner product splits additively across factors. -/
theorem inner_concat (x₁ x₂ : EuclideanSpace ℝ (Fin d₁)) (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    ⟪concat x₁ y₁, concat x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, concat_apply_castAdd, concat_apply_natAdd]

/-- Pythagorean squared-norm identity for `EuclideanSpace.concat`. -/
theorem norm_concat_sq (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) :
    ‖concat x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, concat_apply_castAdd,
    concat_apply_natAdd]

/-- Pythagorean squared-distance identity for `EuclideanSpace.concat`. -/
theorem dist_concat_sq (x₁ x₂ : EuclideanSpace ℝ (Fin d₁)) (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    dist (concat x₁ y₁) (concat x₂ y₂) ^ 2 = dist x₁ x₂ ^ 2 + dist y₁ y₂ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← concat_sub, norm_concat_sq]

/-- Fixing the right coordinate `y` makes `x ↦ concat x y` an isometry. -/
theorem isometry_concat_left (y : EuclideanSpace ℝ (Fin d₂)) :
    Isometry (fun x : EuclideanSpace ℝ (Fin d₁) ↦ concat x y) :=
  Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_concat_sq, dist_self, zero_pow two_ne_zero,
      add_zero]

/-- Fixing the left coordinate `x` makes `y ↦ concat x y` an isometry. -/
theorem isometry_concat_right (x : EuclideanSpace ℝ (Fin d₁)) :
    Isometry (fun y : EuclideanSpace ℝ (Fin d₂) ↦ concat x y) :=
  Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_concat_sq, dist_self, zero_pow two_ne_zero,
      zero_add]

/-- Canonical linear isometry equivalence identifying the `L²`-product of `ℝ^{d₁}` and `ℝ^{d₂}`
with `ℝ^{d₁ + d₂}` via coordinate concatenation. -/
@[expose] noncomputable def appendLinearIsometryEquiv (d₁ d₂ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂)) where
  toLinearEquiv :=
    { toFun := fun p ↦ concat p.fst p.snd
      map_add' := fun p q ↦ by rw [WithLp.add_fst, WithLp.add_snd, concat_add]
      map_smul' := fun c p ↦ by rw [WithLp.smul_fst, WithLp.smul_snd, concat_smul]; rfl
      invFun := fun z ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ z (Fin.castAdd d₂ i)),
         WithLp.toLp 2 (fun j ↦ z (Fin.natAdd d₁ j)))
      left_inv := fun p ↦ (WithLp.ofLp_injective 2) (Prod.ext (by ext i; simp) (by ext j; simp))
      right_inv := fun z ↦ by ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp }
  norm_map' p := by
    change ‖concat p.fst p.snd‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_concat_sq, WithLp.prod_norm_sq_eq_of_L2]

theorem appendLinearIsometryEquiv_def (d₁ d₂ : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))) :
    appendLinearIsometryEquiv d₁ d₂ p = concat p.fst p.snd := rfl

@[simp, grind =]
theorem appendLinearIsometryEquiv_apply
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))) :
    appendLinearIsometryEquiv d₁ d₂ p = concat p.fst p.snd := rfl

@[simp, grind =]
theorem appendLinearIsometryEquiv_symm_fst_apply
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) (i : Fin d₁) :
    ((appendLinearIsometryEquiv d₁ d₂).symm z).fst i = z (Fin.castAdd d₂ i) := rfl

@[simp, grind =]
theorem appendLinearIsometryEquiv_symm_snd_apply
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) (j : Fin d₂) :
    ((appendLinearIsometryEquiv d₁ d₂).symm z).snd j = z (Fin.natAdd d₁ j) := rfl

/-- Isometric zero-padding linear embedding `ℝ^d →ₗᵢ[ℝ] ℝ^{d'}` when `d ≤ d'`. -/
@[expose] noncomputable def padLinearIsometry {d d' : ℕ} (hd : d ≤ d') :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d') :=
  let padMap : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + (d' - d))) :=
    { toFun := fun x ↦ concat x (0 : EuclideanSpace ℝ (Fin (d' - d)))
      map_add' := fun x y ↦ by rw [← concat_add, add_zero]
      map_smul' := fun c x ↦ by simp only [RingHom.id_apply, ← concat_smul, smul_zero] }
  let padIso : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + (d' - d))) :=
    LinearIsometry.mk padMap fun x ↦ by
      change ‖concat x (0 : EuclideanSpace ℝ (Fin (d' - d)))‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_concat_sq, norm_zero,
        zero_pow two_ne_zero, add_zero]
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (Nat.add_sub_of_le hd))).toLinearIsometry.comp padIso

theorem padLinearIsometry_def {d d' : ℕ} (hd : d ≤ d') (x : EuclideanSpace ℝ (Fin d)) :
    padLinearIsometry hd x =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_sub_of_le hd))
        (concat x (0 : EuclideanSpace ℝ (Fin (d' - d)))) := rfl

/-- Coordinate evaluation of `EuclideanSpace.padLinearIsometry`. -/
theorem padLinearIsometry_apply {d d' : ℕ} (hd : d ≤ d')
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d') :
    padLinearIsometry hd x j = if hj : (j : ℕ) < d then x ⟨j, hj⟩ else 0 := by
  rw [padLinearIsometry_def, LinearIsometryEquiv.piLpCongrLeft_apply]
  change (concat x (0 : EuclideanSpace ℝ (Fin (d' - d))))
    ((finCongr (Nat.add_sub_of_le hd)).symm j) = _
  have hval : (((finCongr (Nat.add_sub_of_le hd)).symm j : Fin (d + (d' - d))) : ℕ) = j := rfl
  split_ifs with hj
  · have hidx : (finCongr (Nat.add_sub_of_le hd)).symm j = Fin.castAdd (d' - d) ⟨j, hj⟩ :=
      Fin.ext hval
    rw [hidx, concat_apply_castAdd]
  · have hge : d ≤ (j : ℕ) := Nat.le_of_not_lt hj
    have hlt : (j : ℕ) - d < d' - d := by omega
    have hidx : (finCongr (Nat.add_sub_of_le hd)).symm j = Fin.natAdd d ⟨j - d, hlt⟩ :=
      Fin.ext (by simp [Nat.add_sub_cancel' hge])
    rw [hidx, concat_apply_natAdd]
    rfl

end Concat

end EuclideanSpace

namespace Set

section SubsetCongruence

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Every subset `A ⊆ B` transfers along a congruence `B.AreCongruent C` to a congruent subset
`A' ⊆ C`. -/
theorem AreCongruent.exists_subset_areCongruent {A B : Set E} {C : Set F}
    (hAB : A ⊆ B) (hBC : B.AreCongruent C) :
    ∃ A' ⊆ C, A.AreCongruent A' := by
  rw [areCongruent_def] at hBC
  obtain ⟨e, he⟩ := hBC
  let f : A → C := fun a ↦ e ⟨a.val, hAB a.property⟩
  have hf_inj : Function.Injective (fun a : A ↦ (f a : F)) :=
    Subtype.val_injective.comp (e.injective.comp fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  refine ⟨Set.range (fun a : A ↦ (f a : F)), ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact (f a).property
  · rw [areCongruent_def]
    exact ⟨Equiv.ofInjective (fun a : A ↦ (f a : F)) hf_inj,
      fun a₁ a₂ ↦ he ⟨a₁.val, hAB a₁.property⟩ ⟨a₂.val, hAB a₂.property⟩⟩

/-- Congruent subsets share finiteness. -/
theorem AreCongruent.finite_iff {A : Set E} {B : Set F} (h : A.AreCongruent B) :
    A.Finite ↔ B.Finite := by
  rw [areCongruent_def] at h
  obtain ⟨e, _⟩ := h
  exact e.finite_iff

/-- An isometry injective on `A` maps `A` congruently onto `f '' A`. -/
theorem AreCongruent.of_injOn {A : Set E} {f : E → F}
    (hf : Isometry f) (hinj : Set.InjOn f A) : A.AreCongruent (f '' A) :=
  ⟨Equiv.Set.imageOfInjOn f A hinj, fun x y ↦ (hf x.val y.val).symm⟩

end SubsetCongruence

section EuclideanProd

variable {d₁ d₂ d₁' d₂' : ℕ}

/-- The Cartesian product `K₁ * K₂ ⊆ ℝ^{d₁ + d₂}` of two Euclidean point configurations
`K₁ ⊆ ℝ^{d₁}` and `K₂ ⊆ ℝ^{d₂}`, formed by concatenating coordinates. -/
@[expose]
noncomputable def euclideanProd (K₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  Set.image2 EuclideanSpace.concat K₁ K₂

theorem euclideanProd_def (K₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    K₁.euclideanProd K₂ = Set.image2 EuclideanSpace.concat K₁ K₂ := rfl

@[simp, grind =]
theorem mem_euclideanProd {K₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {K₂ : Set (EuclideanSpace ℝ (Fin d₂))} {z : EuclideanSpace ℝ (Fin (d₁ + d₂))} :
    z ∈ K₁.euclideanProd K₂ ↔ ∃ x ∈ K₁, ∃ y ∈ K₂, EuclideanSpace.concat x y = z :=
  Set.mem_image2

/-- Membership of a concatenated vector `concat x y` in `K₁.euclideanProd K₂`. -/
theorem concat_mem_euclideanProd_iff {K₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {K₂ : Set (EuclideanSpace ℝ (Fin d₂))} {x : EuclideanSpace ℝ (Fin d₁)}
    {y : EuclideanSpace ℝ (Fin d₂)} :
    EuclideanSpace.concat x y ∈ K₁.euclideanProd K₂ ↔ x ∈ K₁ ∧ y ∈ K₂ := by
  rw [mem_euclideanProd]
  refine ⟨fun ⟨x', hx', y', hy', h⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨x, hx, y, hy, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := EuclideanSpace.concat_inj.mp h
  exact ⟨hx', hy'⟩

/-- Left empty Cartesian product is empty. -/
theorem empty_euclideanProd (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    (∅ : Set (EuclideanSpace ℝ (Fin d₁))).euclideanProd K₂ = ∅ := Set.image2_empty_left

/-- Right empty Cartesian product is empty. -/
theorem euclideanProd_empty (K₁ : Set (EuclideanSpace ℝ (Fin d₁))) :
    K₁.euclideanProd (∅ : Set (EuclideanSpace ℝ (Fin d₂))) = ∅ := Set.image2_empty_right

/-- Nonemptiness of `K₁.euclideanProd K₂`. -/
theorem nonempty_euclideanProd {K₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {K₂ : Set (EuclideanSpace ℝ (Fin d₂))} :
    (K₁.euclideanProd K₂).Nonempty ↔ K₁.Nonempty ∧ K₂.Nonempty := Set.image2_nonempty_iff

/-- Monotonicity of `Set.euclideanProd` in both set arguments. -/
theorem euclideanProd_mono {K₁ K₁' : Set (EuclideanSpace ℝ (Fin d₁))}
    {K₂ K₂' : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : K₁ ⊆ K₁') (h₂ : K₂ ⊆ K₂') :
    K₁.euclideanProd K₂ ⊆ K₁'.euclideanProd K₂' := Set.image2_subset h₁ h₂

/-- Finiteness of `K₁.euclideanProd K₂` from finiteness of `K₁` and `K₂`. -/
theorem Finite.euclideanProd {K₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {K₂ : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : K₁.Finite) (h₂ : K₂.Finite) :
    (K₁.euclideanProd K₂).Finite := h₁.image2 _ h₂

/-- Canonical bijection between `↥K₁ × ↥K₂` and `↥(K₁.euclideanProd K₂)`. -/
@[expose]
noncomputable def euclideanProdEquiv (K₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) : (K₁ × K₂) ≃ (K₁.euclideanProd K₂) :=
  Equiv.ofBijective
    (fun p ↦ ⟨EuclideanSpace.concat p.1.val p.2.val,
      mem_euclideanProd.mpr ⟨p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩⟩)
    ⟨fun _ _ h ↦ by
      obtain ⟨hx, hy⟩ := EuclideanSpace.concat_inj.mp (Subtype.mk.inj h)
      exact Prod.ext (Subtype.ext hx) (Subtype.ext hy),
     fun z ↦ by
      obtain ⟨x, hx, y, hy, hxy⟩ := mem_euclideanProd.mp z.property
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext hxy⟩⟩

theorem euclideanProdEquiv_def (K₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) (p : K₁ × K₂) :
    (euclideanProdEquiv K₁ K₂ p : EuclideanSpace ℝ (Fin (d₁ + d₂))) =
      EuclideanSpace.concat p.1.val p.2.val := rfl

@[simp, grind =]
theorem coe_euclideanProdEquiv_apply (K₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) (p : K₁ × K₂) :
    (euclideanProdEquiv K₁ K₂ p : EuclideanSpace ℝ (Fin (d₁ + d₂))) =
      EuclideanSpace.concat p.1.val p.2.val := rfl

/-- Cardinality of `K₁.euclideanProd K₂` equals `K₁.ncard * K₂.ncard`. -/
theorem ncard_euclideanProd (K₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    (K₁.euclideanProd K₂).ncard = K₁.ncard * K₂.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (euclideanProdEquiv K₁ K₂).symm

/-- When `K₂` is nonempty, `K₁.euclideanProd K₂` contains a subset congruent to `K₁`. -/
theorem exists_subset_euclideanProd_areCongruent_left
    (K₁ : Set (EuclideanSpace ℝ (Fin d₁))) {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (h₂ : K₂.Nonempty) :
    ∃ L ⊆ K₁.euclideanProd K₂, K₁.AreCongruent L := by
  obtain ⟨y₀, hy₀⟩ := h₂
  have hiso := EuclideanSpace.isometry_concat_left (d₁ := d₁) y₀
  refine ⟨(fun x ↦ EuclideanSpace.concat x y₀) '' K₁, ?_,
    AreCongruent.of_isometry hiso hiso.injective⟩
  rintro _ ⟨x, hx, rfl⟩; exact mem_euclideanProd.mpr ⟨x, hx, y₀, hy₀, rfl⟩

/-- When `K₁` is nonempty, `K₁.euclideanProd K₂` contains a subset congruent to `K₂`. -/
theorem exists_subset_euclideanProd_areCongruent_right
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} (K₂ : Set (EuclideanSpace ℝ (Fin d₂)))
    (h₁ : K₁.Nonempty) :
    ∃ L ⊆ K₁.euclideanProd K₂, K₂.AreCongruent L := by
  obtain ⟨x₀, hx₀⟩ := h₁
  have hiso := EuclideanSpace.isometry_concat_right (d₂ := d₂) x₀
  refine ⟨(fun y ↦ EuclideanSpace.concat x₀ y) '' K₂, ?_,
    AreCongruent.of_isometry hiso hiso.injective⟩
  rintro _ ⟨y, hy, rfl⟩; exact mem_euclideanProd.mpr ⟨x₀, hx₀, y, hy, rfl⟩

/-- Congruence is preserved by Cartesian products across arbitrary ambient dimensions. -/
theorem AreCongruent.euclideanProd {K₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {K₁' : Set (EuclideanSpace ℝ (Fin d₁'))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {K₂' : Set (EuclideanSpace ℝ (Fin d₂'))}
    (h₁ : K₁.AreCongruent K₁') (h₂ : K₂.AreCongruent K₂') :
    (K₁.euclideanProd K₂).AreCongruent (K₁'.euclideanProd K₂') := by
  rw [areCongruent_def] at h₁ h₂ ⊢
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  let e : (K₁.euclideanProd K₂) ≃ (K₁'.euclideanProd K₂') :=
    (euclideanProdEquiv K₁ K₂).symm.trans
      ((Equiv.prodCongr e₁ e₂).trans (euclideanProdEquiv K₁' K₂'))
  refine ⟨e, fun z₁ z₂ ↦ ?_⟩
  let p₁ := (euclideanProdEquiv K₁ K₂).symm z₁
  let p₂ := (euclideanProdEquiv K₁ K₂).symm z₂
  have hz₁ : z₁ = euclideanProdEquiv K₁ K₂ p₁ :=
    ((euclideanProdEquiv K₁ K₂).apply_symm_apply z₁).symm
  have hz₂ : z₂ = euclideanProdEquiv K₁ K₂ p₂ :=
    ((euclideanProdEquiv K₁ K₂).apply_symm_apply z₂).symm
  rw [hz₁, hz₂]
  simp only [edist_dist]
  refine congrArg ENNReal.ofReal ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, coe_euclideanProdEquiv_apply, EuclideanSpace.dist_concat_sq,
    he₁.dist_eq p₁.1 p₂.1, he₂.dist_eq p₁.2 p₂.2]

end EuclideanProd

end Set

namespace Finset

section EuclideanProd

variable {d₁ d₂ : ℕ}

/-- Finite-set Cartesian product `K₁ * K₂` of Euclidean point configurations in `ℝ^{d₁ + d₂}`. -/
@[expose]
noncomputable def euclideanProd (K₁ : Finset (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Finset (EuclideanSpace ℝ (Fin d₂))) : Finset (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  (K₁ ×ˢ K₂).map ⟨fun p ↦ EuclideanSpace.concat p.1 p.2, EuclideanSpace.concat_injective⟩

theorem euclideanProd_def (K₁ : Finset (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Finset (EuclideanSpace ℝ (Fin d₂))) :
    K₁.euclideanProd K₂ =
      (K₁ ×ˢ K₂).map ⟨fun p ↦ EuclideanSpace.concat p.1 p.2, EuclideanSpace.concat_injective⟩ := rfl

@[simp, grind =]
theorem card_euclideanProd (K₁ : Finset (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Finset (EuclideanSpace ℝ (Fin d₂))) :
    (K₁.euclideanProd K₂).card = K₁.card * K₂.card := by simp [euclideanProd]

@[simp]
theorem coe_euclideanProd (K₁ : Finset (EuclideanSpace ℝ (Fin d₁)))
    (K₂ : Finset (EuclideanSpace ℝ (Fin d₂))) :
    ((K₁.euclideanProd K₂ : Finset (EuclideanSpace ℝ (Fin (d₁ + d₂)))) :
      Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) =
      (K₁ : Set (EuclideanSpace ℝ (Fin d₁))).euclideanProd
        (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) := by
  ext z; simp [euclideanProd, Set.mem_euclideanProd]

end EuclideanProd

end Finset

/-! ## Section 2: Regular Simplex Point Configurations and Canonical Coordinate Models -/

namespace Set

section RegularSimplexConfig

variable {E E₁ E₂ : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]

/-- `K` is the vertex set of a `k`-dimensional regular simplex of side length `a` if `K` is finite
of cardinality `k + 1` and all pairs of distinct points in `K` have distance `a`. -/
@[expose]
def IsRegularSimplexConfig (K : Set E) (k : ℕ) (a : ℝ) : Prop :=
  K.Finite ∧ K.ncard = k + 1 ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = a

theorem isRegularSimplexConfig_def (K : Set E) (k : ℕ) (a : ℝ) :
    K.IsRegularSimplexConfig k a ↔
      K.Finite ∧ K.ncard = k + 1 ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = a := Iff.rfl

@[simp, grind =]
theorem isRegularSimplexConfig_iff {K : Set E} {k : ℕ} {a : ℝ} :
    K.IsRegularSimplexConfig k a ↔
      K.Finite ∧ K.ncard = k + 1 ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = a := Iff.rfl

/-- A regular simplex configuration is finite. -/
theorem IsRegularSimplexConfig.finite {K : Set E} {k : ℕ} {a : ℝ}
    (h : K.IsRegularSimplexConfig k a) : K.Finite := h.1

/-- A regular `k`-simplex configuration has `k + 1` vertices. -/
theorem IsRegularSimplexConfig.ncard_eq {K : Set E} {k : ℕ} {a : ℝ}
    (h : K.IsRegularSimplexConfig k a) : K.ncard = k + 1 := h.2.1

/-- Distinct vertices of a regular simplex configuration have distance `a`. -/
theorem IsRegularSimplexConfig.dist_eq {K : Set E} {k : ℕ} {a : ℝ}
    (h : K.IsRegularSimplexConfig k a) {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    dist x y = a := h.2.2 x hx y hy hne

/-- Every regular simplex configuration is nonempty. -/
theorem IsRegularSimplexConfig.nonempty {K : Set E} {k : ℕ} {a : ℝ}
    (h : K.IsRegularSimplexConfig k a) : K.Nonempty := by
  by_contra! hemp
  have h0 := h.ncard_eq
  rw [hemp, Set.ncard_empty] at h0
  exact Nat.succ_ne_zero k h0.symm

/-- Any singleton satisfies `IsRegularSimplexConfig {x} 0 a`. -/
theorem isRegularSimplexConfig_singleton (x : E) (a : ℝ) :
    ({x} : Set E).IsRegularSimplexConfig 0 a :=
  ⟨Set.finite_singleton x, Set.ncard_singleton x,
    fun _ hu _ hv huv ↦ (huv (hu.trans hv.symm)).elim⟩

/-- Any two `k`-dimensional regular simplex configurations of the same side length `a` are
congruent. -/
theorem IsRegularSimplexConfig.areCongruent {K₁ : Set E₁} {K₂ : Set E₂} {k : ℕ} {a : ℝ}
    (h₁ : K₁.IsRegularSimplexConfig k a) (h₂ : K₂.IsRegularSimplexConfig k a) :
    K₁.AreCongruent K₂ := by
  cases @nonempty_fintype K₁ h₁.finite
  cases @nonempty_fintype K₂ h₂.finite
  have hcard : Fintype.card K₁ = Fintype.card K₂ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, h₁.ncard_eq, h₂.ncard_eq]
  let e : K₁ ≃ K₂ := Fintype.equivOfCardEq hcard
  rw [areCongruent_def]
  refine ⟨e, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · have hxne : (x : E₁) ≠ (y : E₁) := Subtype.coe_ne_coe.mpr hxy
    have hene : (e x : E₂) ≠ (e y : E₂) := Subtype.coe_ne_coe.mpr (e.injective.ne hxy)
    simp only [edist_dist, h₁.dist_eq x.property y.property hxne, h₂.dist_eq (e x).property
        (e y).property hene]

private lemma isRegularSimplexConfig_of_areCongruent {F₁ F₂ : Type*}
    [PseudoMetricSpace F₁] [PseudoMetricSpace F₂] {S₁ : Set F₁} {S₂ : Set F₂} {k : ℕ} {a : ℝ}
    (hcong : S₁.AreCongruent S₂) (hS₁ : S₁.IsRegularSimplexConfig k a) :
    S₂.IsRegularSimplexConfig k a := by
  have hcard : S₁.ncard = S₂.ncard := hcong.ncard_eq
  rw [areCongruent_def] at hcong
  obtain ⟨e, he⟩ := hcong
  have _ : Finite S₁ := hS₁.finite
  refine ⟨Finite.of_equiv S₁ e, by rw [← hcard, hS₁.ncard_eq], fun u hu v hv huv ↦ ?_⟩
  have hd := he.dist_eq (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩)
  simp only [Equiv.apply_symm_apply] at hd
  rw [← hd]
  refine hS₁.dist_eq (e.symm ⟨u, hu⟩).property (e.symm ⟨v, hv⟩).property fun hsub ↦ huv ?_
  exact Subtype.mk.inj (e.symm.injective (Subtype.ext hsub))

/-- Congruence preserves `IsRegularSimplexConfig`. -/
theorem AreCongruent.isRegularSimplexConfig_iff {K₁ : Set E₁} {K₂ : Set E₂} {k : ℕ} {a : ℝ}
    (hc : K₁.AreCongruent K₂) :
    K₁.IsRegularSimplexConfig k a ↔ K₂.IsRegularSimplexConfig k a :=
  ⟨isRegularSimplexConfig_of_areCongruent hc, isRegularSimplexConfig_of_areCongruent hc.symm⟩

end RegularSimplexConfig

section RegularSimplexMetric

/-- In a metric space, a regular `k`-simplex configuration of dimension `1 ≤ k` has positive side
length `0 < a`. -/
theorem IsRegularSimplexConfig.pos {E : Type*} [MetricSpace E]
    {K : Set E} {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (h : K.IsRegularSimplexConfig k a) : 0 < a := by
  have h1 : 1 < K.ncard := by have := h.ncard_eq; omega
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff h.finite).mp h1
  rw [← h.dist_eq hx hy hxy]
  exact dist_pos.mpr hxy

/-- The vertex range of any affine `k`-simplex whose distinct vertices lie at distance `a` forms a
`k`-dimensional regular simplex configuration of side length `a`. -/
theorem isRegularSimplexConfig_range_points {V P : Type*} [SeminormedAddCommGroup V]
    [PseudoMetricSpace P] [Module ℝ V] [NormedAddTorsor V P] {k : ℕ}
    (s : Affine.Simplex ℝ P k) {a : ℝ}
    (hdist : ∀ i j : Fin (k + 1), i ≠ j → dist (s.points i) (s.points j) = a) :
    (Set.range s.points).IsRegularSimplexConfig k a := by
  refine ⟨Set.finite_range s.points, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective s.independent.injective, Nat.card_fin]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdist i j fun hij ↦ hne (congrArg s.points hij)

end RegularSimplexMetric

end Set

namespace EuclideanSpace

section RegularSimplexCoord

/-- The canonical coordinate simplex vertex set `Q_{s, a} = {(a / √2) eᵢ | i : Fin s} ⊆ ℝ^s`. -/
@[expose]
noncomputable def regularSimplexCoord (s : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin s)) :=
  Set.range (fun i : Fin s ↦ EuclideanSpace.single i (a / Real.sqrt 2))

theorem regularSimplexCoord_def (s : ℕ) (a : ℝ) :
    regularSimplexCoord s a =
      Set.range (fun i : Fin s ↦ EuclideanSpace.single i (a / Real.sqrt 2)) := rfl

/-- Finite-set version of the canonical coordinate simplex `Q_{s, a} ⊆ ℝ^s`. -/
@[expose]
noncomputable def regularSimplexCoordFinset (s : ℕ) (a : ℝ) : Finset (EuclideanSpace ℝ (Fin s)) :=
  by classical exact Finset.univ.image (fun i : Fin s ↦ EuclideanSpace.single i (a / Real.sqrt 2))

theorem regularSimplexCoordFinset_def (s : ℕ) (a : ℝ) :
    (regularSimplexCoordFinset s a : Set (EuclideanSpace ℝ (Fin s))) =
      regularSimplexCoord s a := by ext x; simp [regularSimplexCoordFinset, regularSimplexCoord]

@[simp]
theorem coe_regularSimplexCoordFinset (s : ℕ) (a : ℝ) :
    (regularSimplexCoordFinset s a : Set (EuclideanSpace ℝ (Fin s))) =
      regularSimplexCoord s a := regularSimplexCoordFinset_def s a

@[simp, grind =]
theorem mem_regularSimplexCoord {s : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin s)} :
    x ∈ regularSimplexCoord s a ↔
      ∃ i : Fin s, EuclideanSpace.single i (a / Real.sqrt 2) = x := Iff.rfl

@[simp, grind =]
theorem mem_regularSimplexCoordFinset {s : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin s)} :
    x ∈ regularSimplexCoordFinset s a ↔
      ∃ i : Fin s, EuclideanSpace.single i (a / Real.sqrt 2) = x := by
  rw [← Finset.mem_coe, coe_regularSimplexCoordFinset, mem_regularSimplexCoord]

/-- `regularSimplexCoord s a` is always finite. -/
theorem finite_regularSimplexCoord (s : ℕ) (a : ℝ) : (regularSimplexCoord s a).Finite :=
  Set.finite_range _

/-- Every point of `regularSimplexCoord s a` lies on the origin-centered sphere of squared radius
`a ^ 2 / 2`. -/
theorem isSphericalOn_regularSimplexCoord (s : ℕ) (a : ℝ) :
    (regularSimplexCoord s a).IsSphericalOn 0 (a ^ 2 / 2) := by
  rw [Set.isSphericalOn_def]
  rintro _ ⟨i, rfl⟩
  rw [sub_zero, PiLp.norm_single, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `regularSimplexCoord s a` is spherical in `ℝ^s`. -/
theorem isSpherical_regularSimplexCoord (s : ℕ) (a : ℝ) :
    (regularSimplexCoord s a).IsSpherical := by
  rw [Set.isSpherical_def]
  exact ⟨0, a ^ 2 / 2, isSphericalOn_regularSimplexCoord s a⟩

/-- Pairwise Euclidean distance between distinct scaled basis vectors `(a / √2) eᵢ` and
`(a / √2) eⱼ` equals `|a|`. -/
theorem dist_single_div_sqrt_two {s : ℕ} (a : ℝ) {i j : Fin s} (hij : i ≠ j) :
    dist (EuclideanSpace.single i (a / Real.sqrt 2))
      (EuclideanSpace.single j (a / Real.sqrt 2)) = |a| := by
  rw [dist_eq_norm]
  have hsq : ‖EuclideanSpace.single i (a / Real.sqrt 2) -
      EuclideanSpace.single j (a / Real.sqrt 2)‖ ^ 2 = a ^ 2 := by
    rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.inner_single_left,
      PiLp.single_apply]
    simp only [hij, ↓reduceIte, mul_zero]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg a), hsq, sq_abs]

/-- For `0 ≤ a`, distinct scaled basis vectors `(a / √2) eᵢ` and `(a / √2) eⱼ` have distance `a`. -/
theorem dist_single_div_sqrt_two_of_nonneg {s : ℕ} {a : ℝ} (ha : 0 ≤ a) {i j : Fin s}
    (hij : i ≠ j) :
    dist (EuclideanSpace.single i (a / Real.sqrt 2))
      (EuclideanSpace.single j (a / Real.sqrt 2)) = a := by
  rw [dist_single_div_sqrt_two a hij, abs_of_nonneg ha]

/-- For `a ≠ 0`, the family `i ↦ (a / √2) eᵢ` in `ℝ^s` is `ℝ`-linearly independent. -/
theorem linearIndependent_single_div_sqrt_two {s : ℕ} {a : ℝ} (ha : a ≠ 0) :
    LinearIndependent ℝ (fun i : Fin s ↦ EuclideanSpace.single i (a / Real.sqrt 2)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hj : (∑ i : Fin s, g i • EuclideanSpace.single i (a / Real.sqrt 2)) j = 0 := by
    rw [hg]; rfl
  rw [WithLp.ofLp_sum, Finset.sum_apply] at hj
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
  have hdiv : a / Real.sqrt 2 ≠ 0 :=
    div_ne_zero ha (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  exact (mul_eq_zero.mp hj).resolve_right hdiv

/-- For `a ≠ 0`, the family `i ↦ (a / √2) eᵢ` in `ℝ^s` is affinely independent. -/
theorem affineIndependent_single_div_sqrt_two {s : ℕ} {a : ℝ} (ha : a ≠ 0) :
    AffineIndependent ℝ (fun i : Fin s ↦ EuclideanSpace.single i (a / Real.sqrt 2)) :=
  (linearIndependent_single_div_sqrt_two ha).affineIndependent

/-- For `a ≠ 0`, `i ↦ (a / √2) eᵢ` is injective on `Fin s`. -/
theorem injective_single_div_sqrt_two {s : ℕ} {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (fun i : Fin s ↦ EuclideanSpace.single i (a / Real.sqrt 2)) :=
  (affineIndependent_single_div_sqrt_two ha).injective

/-- For `a ≠ 0`, `regularSimplexCoord s a` has cardinality `s`. -/
theorem ncard_regularSimplexCoord {s : ℕ} {a : ℝ} (ha : a ≠ 0) :
    (regularSimplexCoord s a).ncard = s := by
  rw [regularSimplexCoord, Set.ncard_range_of_injective (injective_single_div_sqrt_two ha),
    Nat.card_fin]

/-- For `a ≠ 0`, `regularSimplexCoordFinset s a` has cardinality `s`. -/
theorem card_regularSimplexCoordFinset {s : ℕ} {a : ℝ} (ha : a ≠ 0) :
    (regularSimplexCoordFinset s a).card = s := by
  rw [← Set.ncard_coe_finset, coe_regularSimplexCoordFinset, ncard_regularSimplexCoord ha]

/-- The canonical coordinate `k`-simplex in `ℝ^{k + 1}` with vertices `(a / √2) eᵢ` (`a ≠ 0`). -/
@[expose]
noncomputable def regularCoordSimplex (k : ℕ) {a : ℝ} (ha : a ≠ 0) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k + 1))) k where
  points i := EuclideanSpace.single i (a / Real.sqrt 2)
  independent := affineIndependent_single_div_sqrt_two ha

theorem regularCoordSimplex_def (k : ℕ) {a : ℝ} (ha : a ≠ 0) :
    (regularCoordSimplex k ha).points =
      fun i : Fin (k + 1) ↦ EuclideanSpace.single i (a / Real.sqrt 2) := rfl

@[simp, grind =]
theorem regularCoordSimplex_points (k : ℕ) {a : ℝ} (ha : a ≠ 0) (i : Fin (k + 1)) :
    (regularCoordSimplex k ha).points i = EuclideanSpace.single i (a / Real.sqrt 2) := rfl

@[simp]
theorem range_regularCoordSimplex_points (k : ℕ) {a : ℝ} (ha : a ≠ 0) :
    Set.range (regularCoordSimplex k ha).points = regularSimplexCoord (k + 1) a := rfl

/-- `regularCoordSimplex k ha` is a regular affine simplex (`Affine.Simplex.Regular`). -/
theorem regular_regularCoordSimplex (k : ℕ) {a : ℝ} (ha : a ≠ 0) :
    (regularCoordSimplex k ha).Regular := by
  intro σ
  refine ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toIsometryEquiv, ?_⟩
  ext i j
  simp [PiLp.single_apply]

/-- `regularCoordSimplex k ha` is an equilateral affine simplex (`Affine.Simplex.Equilateral`). -/
theorem equilateral_regularCoordSimplex (k : ℕ) {a : ℝ} (ha : a ≠ 0) :
    (regularCoordSimplex k ha).Equilateral :=
  ⟨|a|, fun _ _ hij ↦ dist_single_div_sqrt_two a hij⟩

/-- For `0 < a`, `regularSimplexCoord (k + 1) a` satisfies `IsRegularSimplexConfig · k a`. -/
theorem isRegularSimplexConfig_regularSimplexCoord (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (regularSimplexCoord (k + 1) a).IsRegularSimplexConfig k a := by
  rw [← range_regularCoordSimplex_points k ha.ne']
  exact Set.isRegularSimplexConfig_range_points (regularCoordSimplex k ha.ne')
    (fun _ _ hij ↦ dist_single_div_sqrt_two_of_nonneg ha.le hij)

/-- For `0 < a` and any `(k + 1)`-element index subset `I ⊆ Fin s`, the corresponding coordinate
vertices form a `k`-dimensional regular simplex configuration of side length `a` inside
`regularSimplexCoord s a`. -/
theorem isRegularSimplexConfig_image_single_div_sqrt_two {s k : ℕ} {a : ℝ} (ha : 0 < a)
    {I : Finset (Fin s)} (hI : I.card = k + 1) :
    ((fun i : Fin s ↦ EuclideanSpace.single i (a / Real.sqrt 2)) '' (I : Set (Fin s)))
      |>.IsRegularSimplexConfig k a := by
  let f : Fin s → EuclideanSpace ℝ (Fin s) := fun i ↦ EuclideanSpace.single i (a / Real.sqrt 2)
  refine ⟨I.finite_toSet.image f, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ (injective_single_div_sqrt_two ha.ne'), Set.ncard_coe_finset,
      hI]
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne
    exact dist_single_div_sqrt_two_of_nonneg ha.le fun hij ↦ hne (congrArg f hij)

end RegularSimplexCoord

end EuclideanSpace

/-! ## Section 3: Euclidean Ramsey and Euclidean Gallai–Ramsey Predicates -/

namespace Set

section ColoringPredicates

variable {E F κ κ' : Type*}

/-- A subset `S ⊆ E` is **monochromatic** under `c : E → κ` if all points of `S` share a single
color `k : κ`. -/
@[expose]
def IsMonoConfig (c : E → κ) (S : Set E) : Prop :=
  ∃ k : κ, ∀ x ∈ S, c x = k

theorem isMonoConfig_def (c : E → κ) (S : Set E) :
    IsMonoConfig c S ↔ ∃ k : κ, ∀ x ∈ S, c x = k := Iff.rfl

@[simp, grind =]
theorem isMonoConfig_iff {c : E → κ} {S : Set E} :
    IsMonoConfig c S ↔ ∃ k : κ, ∀ x ∈ S, c x = k := Iff.rfl

/-- On a nonempty palette `κ`, the empty configuration is monochromatic. -/
theorem isMonoConfig_empty [Nonempty κ] (c : E → κ) : IsMonoConfig c (∅ : Set E) :=
  let ⟨k⟩ := ‹Nonempty κ›; ⟨k, fun _ hx ↦ hx.elim⟩

/-- Every singleton configuration is monochromatic. -/
theorem isMonoConfig_singleton (c : E → κ) (x : E) : IsMonoConfig c ({x} : Set E) :=
  ⟨c x, fun _ hy ↦ congrArg c hy⟩

/-- Subset monotonicity of `Set.IsMonoConfig`. -/
theorem IsMonoConfig.mono {c : E → κ} {S T : Set E} (hST : S ⊆ T) (hT : IsMonoConfig c T) :
    IsMonoConfig c S :=
  let ⟨k, hk⟩ := hT; ⟨k, fun x hx ↦ hk x (hST hx)⟩

/-- Image characterization of `Set.IsMonoConfig`. -/
theorem isMonoConfig_image_iff {c : F → κ} {f : E → F} {S : Set E} :
    IsMonoConfig c (f '' S) ↔ IsMonoConfig (c ∘ f) S := by
  simp only [isMonoConfig_iff, Set.forall_mem_image, Function.comp_apply]

/-- Post-composing a coloring preserves monochromaticity. -/
theorem IsMonoConfig.comp {c : E → κ} {S : Set E} (g : κ → κ') (h : IsMonoConfig c S) :
    IsMonoConfig (g ∘ c) S :=
  let ⟨k, hk⟩ := h; ⟨g k, fun x hx ↦ congrArg g (hk x hx)⟩

/-- A subset `S ⊆ E` is **rainbow** under `c : E → κ` if `c` is injective on `S`. -/
@[expose]
def IsRainbowConfig (c : E → κ) (S : Set E) : Prop :=
  Set.InjOn c S

theorem isRainbowConfig_def (c : E → κ) (S : Set E) :
    IsRainbowConfig c S ↔ Set.InjOn c S := Iff.rfl

@[simp, grind =]
theorem isRainbowConfig_iff {c : E → κ} {S : Set E} :
    IsRainbowConfig c S ↔ Set.InjOn c S := Iff.rfl

/-- The empty configuration is vacuously rainbow. -/
theorem isRainbowConfig_empty (c : E → κ) : IsRainbowConfig c (∅ : Set E) := Set.injOn_empty c

/-- Every singleton configuration is rainbow. -/
theorem isRainbowConfig_singleton (c : E → κ) (x : E) : IsRainbowConfig c ({x} : Set E) :=
  Set.injOn_singleton c x

/-- Subset monotonicity of `Set.IsRainbowConfig`. -/
theorem IsRainbowConfig.mono {c : E → κ} {S T : Set E} (hST : S ⊆ T) (hT : IsRainbowConfig c T) :
    IsRainbowConfig c S :=
  Set.InjOn.mono hST hT

/-- Pushforward of `Set.IsRainbowConfig` along an injective map. -/
theorem isRainbowConfig_image_iff {c : F → κ} {f : E → F} {S : Set E}
    (hf : Function.Injective f) :
    IsRainbowConfig c (f '' S) ↔ IsRainbowConfig (c ∘ f) S := by
  rw [isRainbowConfig_iff, isRainbowConfig_iff]
  refine ⟨fun h x hx y hy hxy ↦
      hf (h (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy) hxy), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  exact congrArg f (h hx hy hxy)

/-- Cardinality bound for a rainbow configuration under a finite palette `κ`. -/
theorem IsRainbowConfig.ncard_le_natCard [Finite κ] {c : E → κ} {S : Set E}
    (h : IsRainbowConfig c S) : S.ncard ≤ Nat.card κ := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective (fun x : S ↦ c x.val) fun x y hxy ↦
    Subtype.ext (h x.property y.property hxy)

end ColoringPredicates

end Set

namespace EuclideanSpace

section RamseyPredicates

variable {E F E₁ F₁ E₂ F₂ : Type*}
  [PseudoMetricSpace E] [PseudoMetricSpace F]
  [PseudoMetricSpace E₁] [PseudoMetricSpace F₁]
  [PseudoMetricSpace E₂] [PseudoMetricSpace F₂]

/-- Euclidean Ramsey arrow predicate ($\mathbb{E}^d \xrightarrow{r} K$): every `Fin r`-coloring of
`ℝ^d` admits a monochromatic subset congruent to `K`. -/
@[expose]
def ArrowsRamsey (d r : ℕ) (K : Set E) : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin d) → Fin r,
    ∃ S : Set (EuclideanSpace ℝ (Fin d)), K.AreCongruent S ∧ Set.IsMonoConfig c S

theorem arrowsRamsey_def (d r : ℕ) (K : Set E) :
    ArrowsRamsey d r K ↔
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin r,
        ∃ S : Set (EuclideanSpace ℝ (Fin d)), K.AreCongruent S ∧ Set.IsMonoConfig c S := Iff.rfl

@[simp, grind =]
theorem arrowsRamsey_iff {d r : ℕ} {K : Set E} :
    ArrowsRamsey d r K ↔
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin r,
        ∃ S : Set (EuclideanSpace ℝ (Fin d)), K.AreCongruent S ∧ Set.IsMonoConfig c S := Iff.rfl

/-- A point configuration `K` is **Euclidean Ramsey** if for every `1 ≤ r`, there exists a
dimension `d` such that `ArrowsRamsey d r K`. -/
@[expose]
def IsEuclideanRamsey (K : Set E) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ d : ℕ, ArrowsRamsey d r K

theorem isEuclideanRamsey_def (K : Set E) :
    IsEuclideanRamsey K ↔ ∀ r : ℕ, 1 ≤ r → ∃ d : ℕ, ArrowsRamsey d r K := Iff.rfl

@[simp, grind =]
theorem isEuclideanRamsey_iff {K : Set E} :
    IsEuclideanRamsey K ↔ ∀ r : ℕ, 1 ≤ r → ∃ d : ℕ, ArrowsRamsey d r K := Iff.rfl

/-- Euclidean Gallai–Ramsey arrow predicate
($\mathbb{E}^d \xrightarrow{r} (K_1, K_2)_{\mathrm{GR}}$): every `Fin r`-coloring of `ℝ^d` admits
either a rainbow subset congruent to `K₁` or a monochromatic subset congruent to `K₂`. -/
@[expose]
def ArrowsGallaiRamsey (d r : ℕ) (K₁ : Set E₁) (K₂ : Set E₂) : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin d) → Fin r,
    (∃ S₁ : Set (EuclideanSpace ℝ (Fin d)), K₁.AreCongruent S₁ ∧ Set.IsRainbowConfig c S₁) ∨
    (∃ S₂ : Set (EuclideanSpace ℝ (Fin d)), K₂.AreCongruent S₂ ∧ Set.IsMonoConfig c S₂)

theorem arrowsGallaiRamsey_def (d r : ℕ) (K₁ : Set E₁) (K₂ : Set E₂) :
    ArrowsGallaiRamsey d r K₁ K₂ ↔
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin r,
        (∃ S₁ : Set (EuclideanSpace ℝ (Fin d)), K₁.AreCongruent S₁ ∧ Set.IsRainbowConfig c S₁) ∨
        (∃ S₂ : Set (EuclideanSpace ℝ (Fin d)), K₂.AreCongruent S₂ ∧ Set.IsMonoConfig c S₂) :=
  Iff.rfl

@[simp, grind =]
theorem arrowsGallaiRamsey_iff {d r : ℕ} {K₁ : Set E₁} {K₂ : Set E₂} :
    ArrowsGallaiRamsey d r K₁ K₂ ↔
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin r,
        (∃ S₁ : Set (EuclideanSpace ℝ (Fin d)), K₁.AreCongruent S₁ ∧ Set.IsRainbowConfig c S₁) ∨
        (∃ S₂ : Set (EuclideanSpace ℝ (Fin d)), K₂.AreCongruent S₂ ∧ Set.IsMonoConfig c S₂) :=
  Iff.rfl

/-- A point configuration `K` is **Euclidean Gallai–Ramsey** if for every `1 ≤ r`, there exists a
dimension `d` such that `ArrowsGallaiRamsey d r K K`. -/
@[expose]
def IsEuclideanGallaiRamsey (K : Set E) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ d : ℕ, ArrowsGallaiRamsey d r K K

theorem isEuclideanGallaiRamsey_def (K : Set E) :
    IsEuclideanGallaiRamsey K ↔ ∀ r : ℕ, 1 ≤ r → ∃ d : ℕ, ArrowsGallaiRamsey d r K K := Iff.rfl

@[simp, grind =]
theorem isEuclideanGallaiRamsey_iff {K : Set E} :
    IsEuclideanGallaiRamsey K ↔ ∀ r : ℕ, 1 ≤ r → ∃ d : ℕ, ArrowsGallaiRamsey d r K K := Iff.rfl

/-- For `1 ≤ r`, the empty configuration satisfies `ArrowsRamsey d r ∅` in every dimension `d`. -/
theorem arrowsRamsey_empty (d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ArrowsRamsey d r (∅ : Set E) := by
  refine fun _ ↦ ⟨∅, ?_, ⟨⟨0, hr⟩, fun _ hx ↦ hx.elim⟩⟩
  rw [Set.areCongruent_def]
  exact ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ x.property.elim⟩

/-- The empty configuration is Euclidean Ramsey. -/
theorem isEuclideanRamsey_empty : IsEuclideanRamsey (∅ : Set E) :=
  fun _ hr ↦ ⟨0, arrowsRamsey_empty 0 hr⟩

/-- Every singleton configuration is Euclidean Ramsey (already in dimension `0`). -/
theorem isEuclideanRamsey_singleton (x : E) : IsEuclideanRamsey ({x} : Set E) := by
  intro _ _
  refine ⟨0, fun c ↦ ⟨{0}, ?_, Set.isMonoConfig_singleton c 0⟩⟩
  exact (Set.isRegularSimplexConfig_singleton x 0).areCongruent
    (Set.isRegularSimplexConfig_singleton (0 : EuclideanSpace ℝ (Fin 0)) 0)

/-- Congruence transfer for `ArrowsRamsey`. -/
theorem ArrowsRamsey.of_areCongruent {d r : ℕ} {K : Set E} {K' : Set F}
    (hK : K'.AreCongruent K) (h : ArrowsRamsey d r K) : ArrowsRamsey d r K' :=
  fun c ↦ let ⟨S, hS, hm⟩ := h c; ⟨S, hK.trans hS, hm⟩

/-- Congruence invariance of `ArrowsRamsey`. -/
theorem arrowsRamsey_congr {d r : ℕ} {K : Set E} {K' : Set F} (hK : K.AreCongruent K') :
    ArrowsRamsey d r K ↔ ArrowsRamsey d r K' :=
  ⟨ArrowsRamsey.of_areCongruent hK.symm, ArrowsRamsey.of_areCongruent hK⟩

/-- Congruence invariance of `IsEuclideanRamsey`. -/
theorem isEuclideanRamsey_congr {K : Set E} {K' : Set F} (hK : K.AreCongruent K') :
    IsEuclideanRamsey K ↔ IsEuclideanRamsey K' :=
  forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ arrowsRamsey_congr hK

/-- Congruence transfer for `ArrowsGallaiRamsey`. -/
theorem ArrowsGallaiRamsey.of_areCongruent {d r : ℕ} {K₁ : Set E₁} {K₁' : Set F₁}
    {K₂ : Set E₂} {K₂' : Set F₂} (h₁ : K₁'.AreCongruent K₁) (h₂ : K₂'.AreCongruent K₂)
    (h : ArrowsGallaiRamsey d r K₁ K₂) : ArrowsGallaiRamsey d r K₁' K₂' :=
  fun c ↦ (h c).imp
    (fun ⟨S₁, hS₁, hr⟩ ↦ ⟨S₁, h₁.trans hS₁, hr⟩)
    (fun ⟨S₂, hS₂, hm⟩ ↦ ⟨S₂, h₂.trans hS₂, hm⟩)

/-- Congruence invariance of `ArrowsGallaiRamsey`. -/
theorem arrowsGallaiRamsey_congr {d r : ℕ} {K₁ : Set E₁} {K₁' : Set F₁}
    {K₂ : Set E₂} {K₂' : Set F₂} (h₁ : K₁.AreCongruent K₁') (h₂ : K₂.AreCongruent K₂') :
    ArrowsGallaiRamsey d r K₁ K₂ ↔ ArrowsGallaiRamsey d r K₁' K₂' :=
  ⟨ArrowsGallaiRamsey.of_areCongruent h₁.symm h₂.symm,
    ArrowsGallaiRamsey.of_areCongruent h₁ h₂⟩

/-- Congruence invariance of `IsEuclideanGallaiRamsey`. -/
theorem isEuclideanGallaiRamsey_congr {K : Set E} {K' : Set F} (hK : K.AreCongruent K') :
    IsEuclideanGallaiRamsey K ↔ IsEuclideanGallaiRamsey K' :=
  forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ arrowsGallaiRamsey_congr hK hK

/-- Hereditary subset monotonicity of `ArrowsRamsey`. -/
theorem ArrowsRamsey.mono_config {d r : ℕ} {K' K : Set E}
    (hsub : K' ⊆ K) (h : ArrowsRamsey d r K) : ArrowsRamsey d r K' := fun c ↦ by
  obtain ⟨S, hKS, hm⟩ := h c
  obtain ⟨S', hS'S, hK'S'⟩ := hKS.exists_subset_areCongruent hsub
  exact ⟨S', hK'S', hm.mono hS'S⟩

/-- Hereditary subset monotonicity of `IsEuclideanRamsey`. -/
theorem IsEuclideanRamsey.mono_config {K' K : Set E}
    (hsub : K' ⊆ K) (h : IsEuclideanRamsey K) : IsEuclideanRamsey K' :=
  fun r hr ↦ let ⟨d, hd⟩ := h r hr; ⟨d, hd.mono_config hsub⟩

/-- Hereditary subset monotonicity of `ArrowsGallaiRamsey` in both target configurations. -/
theorem ArrowsGallaiRamsey.mono_config {d r : ℕ} {K₁' K₁ : Set E₁} {K₂' K₂ : Set E₂}
    (h₁ : K₁' ⊆ K₁) (h₂ : K₂' ⊆ K₂) (h : ArrowsGallaiRamsey d r K₁ K₂) :
    ArrowsGallaiRamsey d r K₁' K₂' := fun c ↦ by
  rcases h c with ⟨S₁, hK₁S₁, hr⟩ | ⟨S₂, hK₂S₂, hm⟩
  · obtain ⟨S₁', hS₁'S₁, hK₁'S₁'⟩ := hK₁S₁.exists_subset_areCongruent h₁
    exact Or.inl ⟨S₁', hK₁'S₁', hr.mono hS₁'S₁⟩
  · obtain ⟨S₂', hS₂'S₂, hK₂'S₂'⟩ := hK₂S₂.exists_subset_areCongruent h₂
    exact Or.inr ⟨S₂', hK₂'S₂', hm.mono hS₂'S₂⟩

/-- Hereditary subset monotonicity of `IsEuclideanGallaiRamsey`. -/
theorem IsEuclideanGallaiRamsey.mono_config {K' K : Set E}
    (hsub : K' ⊆ K) (h : IsEuclideanGallaiRamsey K) : IsEuclideanGallaiRamsey K' :=
  fun r hr ↦ let ⟨d, hd⟩ := h r hr; ⟨d, hd.mono_config hsub hsub⟩

/-- Dimension monotonicity of `ArrowsRamsey` (`d ≤ d'`). -/
theorem ArrowsRamsey.mono_dim {d d' r : ℕ} {K : Set E}
    (hd : d ≤ d') (h : ArrowsRamsey d r K) : ArrowsRamsey d' r K := fun c' ↦ by
  let ι := padLinearIsometry hd
  obtain ⟨S, hKS, hm⟩ := h (c' ∘ ι)
  exact ⟨ι '' S, hKS.trans (Set.AreCongruent.of_isometry ι.isometry ι.injective),
    Set.isMonoConfig_image_iff.mpr hm⟩

/-- Dimension monotonicity of `ArrowsGallaiRamsey` (`d ≤ d'`). -/
theorem ArrowsGallaiRamsey.mono_dim {d d' r : ℕ} {K₁ : Set E₁} {K₂ : Set E₂}
    (hd : d ≤ d') (h : ArrowsGallaiRamsey d r K₁ K₂) : ArrowsGallaiRamsey d' r K₁ K₂ := fun c' ↦ by
  let ι := padLinearIsometry hd
  rcases h (c' ∘ ι) with ⟨S₁, hS₁, hr⟩ | ⟨S₂, hS₂, hm⟩
  · exact Or.inl ⟨ι '' S₁, hS₁.trans (Set.AreCongruent.of_isometry ι.isometry ι.injective),
      (Set.isRainbowConfig_image_iff ι.injective).mpr hr⟩
  · exact Or.inr ⟨ι '' S₂, hS₂.trans (Set.AreCongruent.of_isometry ι.isometry ι.injective),
      Set.isMonoConfig_image_iff.mpr hm⟩

/-- Palette antitonicity of `ArrowsRamsey`: fewer colors (`r' ≤ r`) preserve arrowing. -/
theorem ArrowsRamsey.anti_colors {d r' r : ℕ} {K : Set E}
    (hr : r' ≤ r) (h : ArrowsRamsey d r K) : ArrowsRamsey d r' K := fun c' ↦ by
  rcases Nat.eq_zero_or_pos r' with rfl | hr'pos
  · exact Fin.elim0 (c' 0)
  · obtain ⟨S, hKS, col, hcol⟩ := h (Fin.castLE hr ∘ c')
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨∅, hKS, ⟨0, hr'pos⟩, fun _ hx ↦ hx.elim⟩
    · exact ⟨S, hKS, c' x₀,
        fun x hx ↦ Fin.castLE_injective hr ((hcol x hx).trans (hcol x₀ hx₀).symm)⟩

/-- Palette antitonicity of `ArrowsGallaiRamsey` (`r' ≤ r`). -/
theorem ArrowsGallaiRamsey.anti_colors {d r' r : ℕ} {K₁ : Set E₁} {K₂ : Set E₂}
    (hr : r' ≤ r) (h : ArrowsGallaiRamsey d r K₁ K₂) : ArrowsGallaiRamsey d r' K₁ K₂ := fun c' ↦ by
  rcases Nat.eq_zero_or_pos r' with rfl | hr'pos
  · exact Fin.elim0 (c' 0)
  · rcases h (Fin.castLE hr ∘ c') with ⟨S₁, hS₁, hrb⟩ | ⟨S₂, hS₂, col, hcol⟩
    · exact Or.inl ⟨S₁, hS₁, fun _ hx _ hy hxy ↦ hrb hx hy (congrArg (Fin.castLE hr) hxy)⟩
    · rcases S₂.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · exact Or.inr ⟨∅, hS₂, ⟨0, hr'pos⟩, fun _ hx ↦ hx.elim⟩
      · exact Or.inr ⟨S₂, hS₂, c' x₀,
          fun x hx ↦ Fin.castLE_injective hr ((hcol x hx).trans (hcol x₀ hx₀).symm)⟩

/-- `ArrowsRamsey d r K₂` immediately implies `ArrowsGallaiRamsey d r K₁ K₂`. -/
theorem ArrowsRamsey.arrowsGallaiRamsey {d r : ℕ} (K₁ : Set E₁) {K₂ : Set E₂}
    (h : ArrowsRamsey d r K₂) : ArrowsGallaiRamsey d r K₁ K₂ :=
  fun c ↦ Or.inr (h c)

/-- Every Euclidean Ramsey configuration is Euclidean Gallai–Ramsey. -/
theorem IsEuclideanRamsey.isEuclideanGallaiRamsey {K : Set E} (h : IsEuclideanRamsey K) :
    IsEuclideanGallaiRamsey K :=
  fun r hr ↦ let ⟨d, hd⟩ := h r hr; ⟨d, hd.arrowsGallaiRamsey K⟩

/-- Rainbow cardinality obstruction: when `r < K₁.ncard`, no `Fin r`-coloring can contain a
rainbow copy of `K₁`, so `ArrowsGallaiRamsey d r K₁ K₂ ↔ ArrowsRamsey d r K₂`. -/
theorem arrowsGallaiRamsey_iff_arrowsRamsey_of_lt_ncard {d r : ℕ} {K₁ : Set E₁} {K₂ : Set E₂}
    (hr : r < K₁.ncard) :
    ArrowsGallaiRamsey d r K₁ K₂ ↔ ArrowsRamsey d r K₂ := by
  refine ⟨fun h c ↦ ?_, ArrowsRamsey.arrowsGallaiRamsey K₁⟩
  rcases h c with ⟨S₁, hK₁S₁, hrb⟩ | hmono
  · have hle : S₁.ncard ≤ r := by simpa using hrb.ncard_le_natCard
    rw [← hK₁S₁.ncard_eq] at hle
    omega
  · exact hmono

end RamseyPredicates

section ProductInheritance

/-- Left factor inheritance of `ArrowsRamsey` from `K₁.euclideanProd K₂` when `K₂.Nonempty`. -/
theorem ArrowsRamsey.of_euclideanProd_left {d₁ d₂ d r : ℕ}
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (h₂ : K₂.Nonempty) (h : ArrowsRamsey d r (K₁.euclideanProd K₂)) :
    ArrowsRamsey d r K₁ := by
  obtain ⟨L, hLsub, hKL⟩ := Set.exists_subset_euclideanProd_areCongruent_left K₁ h₂
  exact (h.mono_config hLsub).of_areCongruent hKL

/-- Right factor inheritance of `ArrowsRamsey` from `K₁.euclideanProd K₂` when `K₁.Nonempty`. -/
theorem ArrowsRamsey.of_euclideanProd_right {d₁ d₂ d r : ℕ}
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (h₁ : K₁.Nonempty) (h : ArrowsRamsey d r (K₁.euclideanProd K₂)) :
    ArrowsRamsey d r K₂ := by
  obtain ⟨L, hLsub, hKL⟩ := Set.exists_subset_euclideanProd_areCongruent_right K₂ h₁
  exact (h.mono_config hLsub).of_areCongruent hKL

/-- Reduction from Gallai–Ramsey products to Ramseyness: if `K₁ ⊆ ℝ^{d₁}` is finite and
`K₁.euclideanProd (regularSimplexCoord (r + 1) 1)` is Euclidean Gallai–Ramsey for every `1 ≤ r`,
then `K₁` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_of_forall_euclideanProd_isEuclideanGallaiRamsey {d₁ : ℕ}
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} (hfin : K₁.Finite)
    (hprod : ∀ r : ℕ, 1 ≤ r →
      IsEuclideanGallaiRamsey (K₁.euclideanProd (regularSimplexCoord (r + 1) 1))) :
    IsEuclideanRamsey K₁ := by
  rcases K₁.eq_empty_or_nonempty with rfl | hne₁
  · exact isEuclideanRamsey_empty
  · intro r hr
    set K₂ := regularSimplexCoord (r + 1) (1 : ℝ)
    obtain ⟨d, hd⟩ := hprod r hr r hr
    have hnc₁ : 1 ≤ K₁.ncard := (Set.ncard_pos hfin).mpr hne₁
    have hnc₂ : K₂.ncard = r + 1 := ncard_regularSimplexCoord one_ne_zero
    have hlt : r < (K₁.euclideanProd K₂).ncard := by
      rw [Set.ncard_euclideanProd, hnc₂]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_mul_of_pos_left (r + 1) hnc₁)
    have hram := (arrowsGallaiRamsey_iff_arrowsRamsey_of_lt_ncard hlt).mp hd
    have hne₂ : K₂.Nonempty :=
      ⟨EuclideanSpace.single 0 (1 / Real.sqrt 2), mem_regularSimplexCoord.mpr ⟨0, rfl⟩⟩
    exact ⟨d, hram.of_euclideanProd_left hne₂⟩

end ProductInheritance

/-! ## Section 4: Compactness, Product Theorem, Regular Simplices, and Collinear `l₃` -/

section MainTheorems

private lemma exists_finset_of_local_coloring {d r : ℕ} (hr : 1 ≤ r)
    (P : ∀ X : Finset (EuclideanSpace ℝ (Fin d)), (X → Fin r) → Prop)
    (hmono : ∀ {X₁ X₂ : Finset (EuclideanSpace ℝ (Fin d))}, X₁ ⊆ X₂ →
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin r,
        P X₁ (fun x ↦ c x.val) → P X₂ (fun x ↦ c x.val))
    (hglobal : ∀ c : EuclideanSpace ℝ (Fin d) → Fin r,
      ∃ X : Finset (EuclideanSpace ℝ (Fin d)), P X (fun x ↦ c x.val)) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)), ∀ c₀ : X → Fin r, P X c₀ := by
  classical
  let Bad : Finset (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d) → Fin r) :=
    fun X ↦ (fun (c : EuclideanSpace ℝ (Fin d) → Fin r) (x : X) ↦ c x.val) ⁻¹'
      {c₀ : X → Fin r | ¬ P X c₀}
  have hClosed : ∀ X, IsClosed (Bad X) := fun X ↦
    (Set.toFinite _).isCompact.isClosed.preimage (continuous_pi fun x ↦ continuous_apply x.val)
  have hDisj : Disjoint Set.univ (⋂ X, Bad X) := by
    rw [Set.disjoint_left]
    intro c _ hc
    obtain ⟨X, hX⟩ := hglobal c
    exact Set.mem_iInter.mp hc X hX
  have hDir : Directed (· ⊇ ·) Bad := fun X₁ X₂ ↦
    ⟨X₁ ∪ X₂,
      fun c hc h₁ ↦ hc (hmono Finset.subset_union_left c h₁),
      fun c hc h₂ ↦ hc (hmono Finset.subset_union_right c h₂)⟩
  obtain ⟨X, hX⟩ := isCompact_univ.elim_directed_family_closed Bad hClosed hDisj hDir
  refine ⟨X, fun c₀ ↦ ?_⟩
  let c : EuclideanSpace ℝ (Fin d) → Fin r :=
    fun x ↦ if hx : x ∈ X then c₀ ⟨x, hx⟩ else ⟨0, hr⟩
  have hcNotBad : c ∉ Bad X := Set.disjoint_left.mp hX (Set.mem_univ c)
  rw [Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hcNotBad
  have hres : (fun x : X ↦ c x.val) = c₀ := by ext x; simp [c, x.property]
  rwa [hres] at hcNotBad

/-- De Bruijn–Erdős compactness for `ArrowsRamsey`: if `K` is finite, `1 ≤ r`, and
`ArrowsRamsey d r K`, there exists a finite subset `X ⊆ ℝ^d` every `Fin r`-coloring of which
admits a monochromatic subset `S ⊆ X` congruent to `K`. -/
theorem exists_finset_of_arrowsRamsey {E : Type*} [PseudoMetricSpace E]
    {d r : ℕ} {K : Set E} (hK : K.Finite) (hr : 1 ≤ r) (h : ArrowsRamsey d r K) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      ∀ c : X → Fin r,
        ∃ S ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
          K.AreCongruent S ∧ Set.IsMonoConfig c (Subtype.val ⁻¹' S) := by
  classical
  refine exists_finset_of_local_coloring hr
    (fun X c₀ ↦ ∃ S ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
      K.AreCongruent S ∧ Set.IsMonoConfig c₀ (Subtype.val ⁻¹' S))
    (fun {X₁ X₂} hsub c ⟨S, hSX₁, hKS, col, hcol⟩ ↦
      ⟨S, hSX₁.trans (Finset.coe_subset.mpr hsub), hKS, col,
        fun x hx ↦ hcol ⟨x.val, hSX₁ hx⟩ hx⟩)
    fun c ↦ ?_
  obtain ⟨S, hKS, col, hcol⟩ := h c
  have hSfin : S.Finite := hKS.finite_iff.mp hK
  exact ⟨hSfin.toFinset, S, by simp, hKS, col, fun x hx ↦ hcol x.val hx⟩

/-- De Bruijn–Erdős compactness characterization of `ArrowsRamsey` for finite `K` and `1 ≤ r`. -/
theorem arrowsRamsey_iff_exists_finset {E : Type*} [PseudoMetricSpace E]
    {d r : ℕ} {K : Set E} (hK : K.Finite) (hr : 1 ≤ r) :
    ArrowsRamsey d r K ↔
      ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
        ∀ c : X → Fin r,
          ∃ S ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
            K.AreCongruent S ∧ Set.IsMonoConfig c (Subtype.val ⁻¹' S) := by
  refine ⟨exists_finset_of_arrowsRamsey hK hr, fun ⟨X, hX⟩ c ↦ ?_⟩
  obtain ⟨S, hSX, hKS, col, hcol⟩ := hX (fun x : X ↦ c x.val)
  exact ⟨S, hKS, col, fun y hy ↦ hcol ⟨y, hSX hy⟩ hy⟩

/-- De Bruijn–Erdős compactness for `ArrowsGallaiRamsey`: if `K₁` and `K₂` are finite, `1 ≤ r`,
and `ArrowsGallaiRamsey d r K₁ K₂`, there exists a finite subset `X ⊆ ℝ^d` forcing either a
rainbow congruent copy of `K₁` or a monochromatic congruent copy of `K₂`. -/
theorem exists_finset_of_arrowsGallaiRamsey {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {d r : ℕ} {K₁ : Set E₁} {K₂ : Set E₂}
    (hK₁ : K₁.Finite) (hK₂ : K₂.Finite) (hr : 1 ≤ r) (h : ArrowsGallaiRamsey d r K₁ K₂) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      ∀ c : X → Fin r,
        (∃ S₁ ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
          K₁.AreCongruent S₁ ∧ Set.IsRainbowConfig c (Subtype.val ⁻¹' S₁)) ∨
        (∃ S₂ ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
          K₂.AreCongruent S₂ ∧ Set.IsMonoConfig c (Subtype.val ⁻¹' S₂)) := by
  classical
  refine exists_finset_of_local_coloring hr
    (fun X c₀ ↦
      (∃ S₁ ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
        K₁.AreCongruent S₁ ∧ Set.IsRainbowConfig c₀ (Subtype.val ⁻¹' S₁)) ∨
      (∃ S₂ ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
        K₂.AreCongruent S₂ ∧ Set.IsMonoConfig c₀ (Subtype.val ⁻¹' S₂)))
    (fun {X₁ X₂} hsub c hp ↦ hp.imp
      (fun ⟨S₁, hS₁X₁, hKS₁, hrb⟩ ↦
        ⟨S₁, hS₁X₁.trans (Finset.coe_subset.mpr hsub), hKS₁, fun x hx y hy hxy ↦ by
          have heq : (⟨x.val, hS₁X₁ hx⟩ : X₁) = ⟨y.val, hS₁X₁ hy⟩ :=
            hrb (show (⟨x.val, hS₁X₁ hx⟩ : X₁) ∈ Subtype.val ⁻¹' S₁ from hx)
              (show (⟨y.val, hS₁X₁ hy⟩ : X₁) ∈ Subtype.val ⁻¹' S₁ from hy) hxy
          exact Subtype.ext (congrArg (Subtype.val : X₁ → _) heq)⟩)
      (fun ⟨S₂, hS₂X₁, hKS₂, col, hcol⟩ ↦
        ⟨S₂, hS₂X₁.trans (Finset.coe_subset.mpr hsub), hKS₂, col,
          fun x hx ↦ hcol ⟨x.val, hS₂X₁ hx⟩ hx⟩))
    fun c ↦ ?_
  rcases h c with ⟨S₁, hK₁S₁, hrb⟩ | ⟨S₂, hK₂S₂, col, hcol⟩
  · have hS₁fin : S₁.Finite := hK₁S₁.finite_iff.mp hK₁
    exact ⟨hS₁fin.toFinset, Or.inl ⟨S₁, by simp, hK₁S₁,
      fun x hx y hy hxy ↦ Subtype.ext (hrb hx hy hxy)⟩⟩
  · have hS₂fin : S₂.Finite := hK₂S₂.finite_iff.mp hK₂
    exact ⟨hS₂fin.toFinset, Or.inr ⟨S₂, by simp, hK₂S₂, col, fun x hx ↦ hcol x.val hx⟩⟩

/-- De Bruijn–Erdős compactness characterization of `ArrowsGallaiRamsey` for finite `K₁, K₂` and
`1 ≤ r`. -/
theorem arrowsGallaiRamsey_iff_exists_finset {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {d r : ℕ} {K₁ : Set E₁} {K₂ : Set E₂}
    (hK₁ : K₁.Finite) (hK₂ : K₂.Finite) (hr : 1 ≤ r) :
    ArrowsGallaiRamsey d r K₁ K₂ ↔
      ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
        ∀ c : X → Fin r,
          (∃ S₁ ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
            K₁.AreCongruent S₁ ∧ Set.IsRainbowConfig c (Subtype.val ⁻¹' S₁)) ∨
          (∃ S₂ ⊆ (X : Set (EuclideanSpace ℝ (Fin d))),
            K₂.AreCongruent S₂ ∧ Set.IsMonoConfig c (Subtype.val ⁻¹' S₂)) := by
  refine ⟨exists_finset_of_arrowsGallaiRamsey hK₁ hK₂ hr, fun ⟨X, hX⟩ c ↦ ?_⟩
  rcases hX (fun x : X ↦ c x.val) with ⟨S₁, hS₁X, hK₁S₁, hrb⟩ | ⟨S₂, hS₂X, hK₂S₂, col, hcol⟩
  · refine Or.inl ⟨S₁, hK₁S₁, fun x hx y hy hxy ↦ ?_⟩
    have heq : (⟨x, hS₁X hx⟩ : X) = ⟨y, hS₁X hy⟩ :=
      hrb (show (⟨x, hS₁X hx⟩ : X) ∈ Subtype.val ⁻¹' S₁ from hx)
        (show (⟨y, hS₁X hy⟩ : X) ∈ Subtype.val ⁻¹' S₁ from hy) hxy
    exact congrArg Subtype.val heq
  · exact Or.inr ⟨S₂, hK₂S₂, col, fun y hy ↦ hcol ⟨y, hS₂X hy⟩ hy⟩

/-- Quantitative product step: if a finite subset `X₁ ⊆ ℝ^{d₁}` forces a monochromatic copy of
`K₁` under `Fin r`-colorings and `ArrowsRamsey d₂ (r ^ X₁.card) K₂`, then
`ArrowsRamsey (d₁ + d₂) r (K₁.euclideanProd K₂)`. -/
theorem arrowsRamsey_add_of_finset_arrowsRamsey {n₁ n₂ d₁ d₂ r : ℕ}
    {K₁ : Set (EuclideanSpace ℝ (Fin n₁))} {K₂ : Set (EuclideanSpace ℝ (Fin n₂))}
    {X₁ : Finset (EuclideanSpace ℝ (Fin d₁))}
    (hX₁ : ∀ c₁ : X₁ → Fin r,
      ∃ S₁ ⊆ (X₁ : Set (EuclideanSpace ℝ (Fin d₁))),
        K₁.AreCongruent S₁ ∧ Set.IsMonoConfig c₁ (Subtype.val ⁻¹' S₁))
    (hd₂ : ArrowsRamsey d₂ (r ^ X₁.card) K₂) :
    ArrowsRamsey (d₁ + d₂) r (K₁.euclideanProd K₂) := by
  classical
  have hcard : Fintype.card (X₁ → Fin r) = r ^ X₁.card := by simp
  let e : (X₁ → Fin r) ≃ Fin (r ^ X₁.card) := Fintype.equivFinOfCardEq hcard
  intro c
  let c₂ : EuclideanSpace ℝ (Fin d₂) → Fin (r ^ X₁.card) :=
    fun y ↦ e (fun x : X₁ ↦ c (concat x.val y))
  obtain ⟨S₂, hK₂S₂, col₂, hcol₂⟩ := hd₂ c₂
  let c₁ : X₁ → Fin r := e.symm col₂
  obtain ⟨S₁, hS₁X₁, hK₁S₁, col, hcol⟩ := hX₁ c₁
  refine ⟨S₁.euclideanProd S₂, hK₁S₁.euclideanProd hK₂S₂, col, ?_⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_euclideanProd.mp hz
  have hc₂ : e.symm (c₂ y) = c₁ := congrArg e.symm (hcol₂ y hy)
  have heval : c (concat x y) = c₁ ⟨x, hS₁X₁ hx⟩ := by
    simpa [c₂] using congrFun hc₂ ⟨x, hS₁X₁ hx⟩
  exact heval.trans (hcol ⟨x, hS₁X₁ hx⟩ hx)

/-- **Euclidean Ramsey Cartesian Product Theorem**
(Erdős–Graham–Montgomery–Rothschild–Spencer–Straus 1973; Frankl–Rödl 1990): if `K₁ ⊆ ℝ^{n₁}` is
finite and `K₁` and `K₂ ⊆ ℝ^{n₂}` are Euclidean Ramsey, then `K₁.euclideanProd K₂` is Euclidean
Ramsey. -/
theorem IsEuclideanRamsey.euclideanProd {n₁ n₂ : ℕ}
    {K₁ : Set (EuclideanSpace ℝ (Fin n₁))} {K₂ : Set (EuclideanSpace ℝ (Fin n₂))}
    (hK₁ : K₁.Finite) (h₁ : IsEuclideanRamsey K₁) (h₂ : IsEuclideanRamsey K₂) :
    IsEuclideanRamsey (K₁.euclideanProd K₂) := by
  intro r hr
  obtain ⟨d₁, hd₁⟩ := h₁ r hr
  obtain ⟨X₁, hX₁⟩ := exists_finset_of_arrowsRamsey hK₁ hr hd₁
  obtain ⟨d₂, hd₂⟩ := h₂ (r ^ X₁.card) (Nat.one_le_pow X₁.card r hr)
  exact ⟨d₁ + d₂, arrowsRamsey_add_of_finset_arrowsRamsey hX₁ hd₂⟩

end MainTheorems

end EuclideanSpace

namespace Set

section RegularSimplexRamsey

/-- Quantitative dimension bound for regular simplices: for `0 < b`, any `k`-dimensional regular
simplex configuration `K` of side length `b` satisfies `EuclideanSpace.ArrowsRamsey N r K` with
`N = Finset.hypergraphRamsey k (fun _ : Fin r ↦ k + 1)`. -/
theorem IsRegularSimplexConfig.arrowsRamsey_hypergraphRamsey {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {k : ℕ} {b : ℝ} (hb : 0 < b) (hK : K.IsRegularSimplexConfig k b) (r : ℕ) :
    EuclideanSpace.ArrowsRamsey (Finset.hypergraphRamsey k (fun _ : Fin r ↦ k + 1)) r K := by
  set N := Finset.hypergraphRamsey k (fun _ : Fin r ↦ k + 1)
  intro c
  let c' : {e : Finset (Fin N) // e.card = k} → Fin r :=
    fun e ↦ c (∑ i ∈ e.val, EuclideanSpace.single i (b / Real.sqrt 2))
  obtain ⟨col, U, hUcard, hUmono⟩ := Finset.isHypergraphRamsey_iff.mp
    (Finset.isHypergraphRamsey_hypergraphRamsey k (fun _ : Fin r ↦ k + 1)) c'
  let p : U → EuclideanSpace ℝ (Fin N) :=
    fun u ↦ ∑ i ∈ U.erase u.val, EuclideanSpace.single i (b / Real.sqrt 2)
  have hp_dist : ∀ {u v : U}, u ≠ v → dist (p u) (p v) = b := fun {u v} huv ↦ by
    have hne : u.val ≠ v.val := Subtype.coe_ne_coe.mpr huv
    have hv_mem : v.val ∈ U.erase u.val := Finset.mem_erase.mpr ⟨hne.symm, v.property⟩
    have hu_mem : u.val ∈ U.erase v.val := Finset.mem_erase.mpr ⟨hne, u.property⟩
    let W : Finset (Fin N) := (U.erase u.val).erase v.val
    have hW₁ : U.erase u.val = insert v.val W := (Finset.insert_erase hv_mem).symm
    have hW₂ : U.erase v.val = insert u.val W := by
      rw [show W = (U.erase v.val).erase u.val from Finset.erase_right_comm]
      exact (Finset.insert_erase hu_mem).symm
    have hvW : v.val ∉ W := Finset.notMem_erase v.val (U.erase u.val)
    have huW : u.val ∉ W := by
      rw [show W = (U.erase v.val).erase u.val from Finset.erase_right_comm]
      exact Finset.notMem_erase u.val (U.erase v.val)
    have hsub : p u - p v =
        EuclideanSpace.single v.val (b / Real.sqrt 2) -
          EuclideanSpace.single u.val (b / Real.sqrt 2) := by
      simp only [p]; rw [hW₁, hW₂, Finset.sum_insert hvW, Finset.sum_insert huW]; abel
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact EuclideanSpace.dist_single_div_sqrt_two_of_nonneg hb.le hne.symm
  have hp_inj : Function.Injective p := fun u v huv ↦ by
    by_contra hne; have hd := hp_dist hne; rw [huv, dist_self] at hd; linarith
  have hS_reg : (Set.range p).IsRegularSimplexConfig k b :=
    ⟨Set.finite_range p,
      by rw [Set.ncard_range_of_injective hp_inj, Nat.card_eq_fintype_card, Fintype.card_coe,
        hUcard],
      by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne; exact hp_dist fun huv ↦ hne (congrArg p huv)⟩
  refine ⟨Set.range p, hK.areCongruent hS_reg, col, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hcard_erase : (U.erase u.val).card = k := by
      have := Finset.card_erase_add_one u.property; omega
  exact Finset.isUniformMono_iff.mp hUmono (U.erase u.val) hcard_erase (Finset.erase_subset u.val U)

/-- Every regular `k`-simplex configuration of positive side length `0 < b` in a pseudometric space
is Euclidean Ramsey (Erdős–Graham–Montgomery–Rothschild–Spencer–Straus, 1973). -/
theorem IsRegularSimplexConfig.isEuclideanRamsey_of_pos {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {k : ℕ} {b : ℝ} (hb : 0 < b) (hK : K.IsRegularSimplexConfig k b) :
    EuclideanSpace.IsEuclideanRamsey K :=
  fun r _ ↦ ⟨_, hK.arrowsRamsey_hypergraphRamsey hb r⟩

/-- In a metric space, every regular `k`-simplex configuration `K` (of any side length `b`) is
Euclidean Ramsey. -/
theorem IsRegularSimplexConfig.isEuclideanRamsey {E : Type*} [MetricSpace E]
    {K : Set E} {k : ℕ} {b : ℝ} (hK : K.IsRegularSimplexConfig k b) :
    EuclideanSpace.IsEuclideanRamsey K := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcong : ({(0 : EuclideanSpace ℝ (Fin 0))} : Set _).AreCongruent K :=
      (isRegularSimplexConfig_singleton (0 : EuclideanSpace ℝ (Fin 0)) b).areCongruent hK
    exact (EuclideanSpace.isEuclideanRamsey_congr hcong).mp
      (EuclideanSpace.isEuclideanRamsey_singleton 0)
  · exact hK.isEuclideanRamsey_of_pos (hK.pos hk)

end RegularSimplexRamsey

end Set

namespace EuclideanSpace

section RegularSimplexAndCollinear

/-- Every canonical coordinate simplex set `regularSimplexCoord s a` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_regularSimplexCoord (s : ℕ) (a : ℝ) :
    IsEuclideanRamsey (regularSimplexCoord s a) := by
  rcases s with _ | k
  · have hemp : regularSimplexCoord 0 a = ∅ := by ext x; simp [regularSimplexCoord]
    rw [hemp]; exact isEuclideanRamsey_empty
  · by_cases ha : a = 0
    · subst ha
      have h0 : ∀ i : Fin (k + 1), EuclideanSpace.single i (0 : ℝ) = 0 := fun i ↦ by
        ext j; simp [PiLp.single_apply]
      have hsing : regularSimplexCoord (k + 1) 0 = {0} := by
        ext x; simp [mem_regularSimplexCoord, h0, eq_comm]
      rw [hsing]; exact isEuclideanRamsey_singleton 0
    · have hreg : (regularSimplexCoord (k + 1) a).IsRegularSimplexConfig k |a| := by
        rw [← range_regularCoordSimplex_points k ha]
        exact Set.isRegularSimplexConfig_range_points (regularCoordSimplex k ha)
          (fun _ _ hij ↦ dist_single_div_sqrt_two a hij)
      exact hreg.isEuclideanRamsey_of_pos (abs_pos.mpr ha)

/-- The canonical collinear three-point configuration `l₃ = {-1, 0, 1}` in `ℝ¹`, with pairwise
distances `1`, `1`, and `2`. -/
@[expose]
noncomputable def collinearThreeConfig : Set (EuclideanSpace ℝ (Fin 1)) :=
  {EuclideanSpace.single 0 (-1), 0, EuclideanSpace.single 0 1}

theorem collinearThreeConfig_def :
    collinearThreeConfig = {EuclideanSpace.single 0 (-1), 0, EuclideanSpace.single 0 1} := rfl

/-- `collinearThreeConfig` is finite. -/
theorem finite_collinearThreeConfig : collinearThreeConfig.Finite :=
  ((Set.finite_singleton _).insert _).insert _

private lemma single_zero_ne_zero {a : ℝ} (ha : a ≠ 0) :
    (EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
  intro h
  have h0 : (EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by rw [h]; rfl
  simp [ha] at h0

private lemma single_neg_one_ne_single_one :
    (EuclideanSpace.single 0 (-1) : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 1 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
  norm_num at h0

@[simp]
theorem ncard_collinearThreeConfig : collinearThreeConfig.ncard = 3 := by
  rw [collinearThreeConfig_def, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton]
  · exact Set.notMem_singleton_iff.mpr (single_zero_ne_zero one_ne_zero).symm
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨single_zero_ne_zero (by norm_num), single_neg_one_ne_single_one⟩

/-- Every subset `S` congruent to `collinearThreeConfig` contains three points `x, y, z` with
`dist x y = 1`, `dist y z = 1`, and `dist x z = 2`. -/
theorem exists_collinear_triple_of_areCongruent {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (h : collinearThreeConfig.AreCongruent S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, dist x y = 1 ∧ dist y z = 1 ∧ dist x z = 2 := by
  rw [Set.areCongruent_def] at h
  obtain ⟨e, he⟩ := h
  let pm : collinearThreeConfig := ⟨EuclideanSpace.single 0 (-1), by simp [collinearThreeConfig]⟩
  let p0 : collinearThreeConfig := ⟨0, by simp [collinearThreeConfig]⟩
  let pp : collinearThreeConfig := ⟨EuclideanSpace.single 0 1, by simp [collinearThreeConfig]⟩
  refine ⟨(e pm).val, (e pm).property, (e p0).val, (e p0).property, (e pp).val,
      (e pp).property, ?_, ?_, ?_⟩
  · rw [← he.dist_eq pm p0]; simp [pm, p0, dist_eq_norm]
  · rw [← he.dist_eq p0 pp]; simp [p0, pp, dist_eq_norm]
  · rw [← he.dist_eq pm pp]
    have hdiff : (EuclideanSpace.single 0 (-1) : EuclideanSpace ℝ (Fin 1)) -
        EuclideanSpace.single 0 1 = EuclideanSpace.single 0 (-2) := by
      ext i; fin_cases i; simp; norm_num
    simp [pm, pp, dist_eq_norm, hdiff]

/-- Midpoint parallelogram identity: in any real inner product space, three points `x, y, z` with
`dist x y = 1`, `dist y z = 1`, and `dist x z = 2` satisfy
`‖x - o‖ ^ 2 + ‖z - o‖ ^ 2 = 2 * ‖y - o‖ ^ 2 + 2` for every `o`. -/
theorem norm_sub_sq_add_of_collinear_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y z : E}
    (hxy : dist x y = 1) (hyz : dist y z = 1) (hxz : dist x z = 2) (o : E) :
    ‖x - o‖ ^ 2 + ‖z - o‖ ^ 2 = 2 * ‖y - o‖ ^ 2 + 2 := by
  rw [dist_eq_norm] at hxy hyz hxz
  set u := x - y; set v := y - z
  have huv_add : u + v = x - z := by simp [u, v]
  have hadd_sq : ‖u + v‖ ^ 2 = 4 := by rw [huv_add, hxz]; norm_num
  rw [norm_add_sq_real, hxy, hyz] at hadd_sq
  have hinner : ⟪u, v⟫_ℝ = 1 := by linarith
  have hsub_sq : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hxy, hyz, hinner]; norm_num
  have huv_eq : u = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
  set a := x - o; set b := z - o
  have hab_add : a + b = (2 : ℝ) • (y - o) := by
    have hmid : x + z = (2 : ℝ) • y := by
      rw [two_smul]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr huv_eq]; simp [u, v]; abel)
    calc (x - o) + (z - o) = (x + z) - (2 : ℝ) • o := by rw [two_smul]; abel
    _ = (2 : ℝ) • (y - o) := by rw [hmid, smul_sub]
  have hab_sub : a - b = x - z := by simp [a, b]
  have hp₁ := norm_add_sq_real a b
  have hp₂ := norm_sub_sq_real a b
  have hp_sum : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by linarith
  rw [hab_add, hab_sub, hxz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hp_sum
  linarith

/-- No congruent copy of `collinearThreeConfig` in any real inner product space is spherical. -/
theorem not_isSpherical_of_areCongruent_collinearThreeConfig {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hS : collinearThreeConfig.AreCongruent S) : ¬ S.IsSpherical := by
  rw [Set.isSpherical_def]
  rintro ⟨o, t, hsph⟩
  rw [Set.isSphericalOn_def] at hsph
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩ := exists_collinear_triple_of_areCongruent hS
  have hid := norm_sub_sq_add_of_collinear_unit hxy hyz hxz o
  rw [hsph x hx, hsph y hy, hsph z hz] at hid
  linarith

/-- `collinearThreeConfig` is not spherical. -/
theorem not_isSpherical_collinearThreeConfig : ¬ collinearThreeConfig.IsSpherical :=
  not_isSpherical_of_areCongruent_collinearThreeConfig (Set.AreCongruent.refl collinearThreeConfig)

/-- For every dimension `d`, `ℝ^d` admits a `6`-coloring with no monochromatic congruent copy of
`collinearThreeConfig` (`¬ ArrowsRamsey d 6 collinearThreeConfig`). -/
theorem not_arrowsRamsey_six_collinearThreeConfig (d : ℕ) :
    ¬ ArrowsRamsey d 6 collinearThreeConfig := by
  intro h
  let c : EuclideanSpace ℝ (Fin d) → Fin 6 :=
    fun p ↦ ⟨⌊2 * ‖p‖ ^ 2⌋₊ % 6, Nat.mod_lt _ (by decide)⟩
  obtain ⟨S, hS, col, hcol⟩ := h c
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩ := exists_collinear_triple_of_areCongruent hS
  have hid := norm_sub_sq_add_of_collinear_unit hxy hyz hxz 0
  simp only [sub_zero] at hid
  set mx : ℕ := ⌊2 * ‖x‖ ^ 2⌋₊; set my : ℕ := ⌊2 * ‖y‖ ^ 2⌋₊; set mz : ℕ := ⌊2 * ‖z‖ ^ 2⌋₊
  have hmx_le : (mx : ℝ) ≤ 2 * ‖x‖ ^ 2 := Nat.floor_le (by positivity)
  have hmx_lt : 2 * ‖x‖ ^ 2 < (mx : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmy_le : (my : ℝ) ≤ 2 * ‖y‖ ^ 2 := Nat.floor_le (by positivity)
  have hmy_lt : 2 * ‖y‖ ^ 2 < (my : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmz_le : (mz : ℝ) ≤ 2 * ‖z‖ ^ 2 := Nat.floor_le (by positivity)
  have hmz_lt : 2 * ‖z‖ ^ 2 < (mz : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * my + 2 < mx + mz := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  have hhi : mx + mz < 2 * my + 6 := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  have hcx : mx % 6 = col.val := congrArg Fin.val (hcol x hx)
  have hcy : my % 6 = col.val := congrArg Fin.val (hcol y hy)
  have hcz : mz % 6 = col.val := congrArg Fin.val (hcol z hz)
  omega

/-- The collinear three-point configuration `collinearThreeConfig` (`l₃`) is not Euclidean Ramsey
(Erdős–Graham–Montgomery–Rothschild–Spencer–Straus, 1973). -/
theorem not_isEuclideanRamsey_collinearThreeConfig :
    ¬ IsEuclideanRamsey collinearThreeConfig :=
  fun h ↦ let ⟨d, hd⟩ := h 6 (by decide); not_arrowsRamsey_six_collinearThreeConfig d hd

end RegularSimplexAndCollinear

end EuclideanSpace
