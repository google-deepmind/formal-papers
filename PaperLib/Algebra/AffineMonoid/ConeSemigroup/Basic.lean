module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Geometry.Convex.Cone.LatticePoints

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Affine Integer Cones, Extremal Rays, Cone Semigroups, and Irreducibility

This module develops the foundational polyhedral and combinatorial theory of affine integer cones
`C ⊆ ℕ^p` (modeled on `Fin p →₀ ℕ`), primitive integral ray generators, extremal rays, finite
complement submonoids (`C`-semigroups), gap sets, genus, minimal systems of generators (`msg`),
embedding dimension, cone-induced order-ideal boxes, special gaps, irreducible `C`-semigroups, and
saturated and Arf submonoids relative to `C`.

## Main declarations

- `ConeSemigroup.orthantToRat`, `ConeSemigroup.orthantToReal`, `ConeSemigroup.orthantToInt`,
  `ConeSemigroup.vec2`: canonical additive embeddings of `Fin p →₀ ℕ` into `Fin p → ℚ`,
  `Fin p → ℝ`, and `Fin p → ℤ`, together with the two-dimensional coordinate constructor `vec2`.
- `ConeSemigroup.latticePointsReal_eq_latticePointsRat`, `ConeSemigroup.IsAffineIntegerCone`,
  `ConeSemigroup.IsPrimitiveInCone`, `ConeSemigroup.IsExtremalRay`, `ConeSemigroup.rayGen`,
  `ConeSemigroup.extremalRays`, `ConeSemigroup.exists_nonneg_rat_sum_rayGen`,
  `ConeSemigroup.extremalRays_top`: coincidence of rational and real conic lattice points, affine
  integer cones, uniqueness of primitive ray generators, finiteness and `ℚ≥0`-spanning of extremal
  rays, and explicit coordinate extremal rays of `⊤`.
- `ConeSemigroup.IsConeSemigroup`, `ConeSemigroup.gaps`, `ConeSemigroup.genus`,
  `ConeSemigroup.msg`, `ConeSemigroup.embeddingDim`, `ConeSemigroup.closure_msg`,
  `ConeSemigroup.IsConeSemigroup.fg`, `ConeSemigroup.msg_eq_image_hilbertBasis`,
  `ConeSemigroup.eraseGenerator`: `C`-semigroups, gap sets, genus, minimal generating sets of
  atoms, automatic finite generation via degree prefix splitting, Hilbert-basis identification, and
  single-atom erasure.
- `ConeSemigroup.coneLe`, `ConeSemigroup.coneBox`, `ConeSemigroup.ceil_half_coneBox_le_genus`,
  `ConeSemigroup.specialGaps`, `ConeSemigroup.adjoinSpecialGap`,
  `ConeSemigroup.IsIrreducibleConeSemigroup`,
  `ConeSemigroup.isIrreducibleConeSemigroup_iff_ncard_specialGaps_eq_one`,
  `ConeSemigroup.IsArfConeSemigroup`, `ConeSemigroup.IsSaturatedConeSemigroup`,
  `ConeSemigroup.IsSaturatedConeSemigroup.isArfConeSemigroup`: cone partial order, order-ideal
  boxes, genus lower bound, special-gap over-semigroups, characterization of irreducibility by a
  unique special gap, and saturation implying the Arf property.

## References

* J. C. Rosales, R. Tapia-Ramos, A. Vigneron-Tenorio, *A computational approach to the study of
  finite-complement submonoids of an affine cone*, arXiv:2409.06376 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ConeSemigroup

/-! ### Ambient orthant embeddings and two-dimensional coordinate constructor -/

section OrthantEmbeddings

/-- Coordinatewise additive monoid embedding of `Fin p →₀ ℕ` into `Fin p → ℚ`. -/
def orthantToRat (p : ℕ) : (Fin p →₀ ℕ) →+ (Fin p → ℚ) where
  toFun x i := (x i : ℚ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Explicit coordinate formula for `orthantToRat`. -/
theorem orthantToRat_def (p : ℕ) (x : Fin p →₀ ℕ) : orthantToRat p x = fun i ↦ (x i : ℚ) := rfl

@[simp]
theorem orthantToRat_apply {p : ℕ} (x : Fin p →₀ ℕ) (i : Fin p) : orthantToRat p x i = (x i : ℚ) :=
  rfl

/-- The coordinatewise embedding `orthantToRat p` is injective. -/
theorem orthantToRat_injective (p : ℕ) : Function.Injective (orthantToRat p) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)

/-- Every image vector under `orthantToRat p` is componentwise nonnegative in `Fin p → ℚ`. -/
theorem orthantToRat_nonneg {p : ℕ} (x : Fin p →₀ ℕ) : 0 ≤ orthantToRat p x :=
  fun i ↦ Nat.cast_nonneg (x i)

/-- Coordinatewise additive monoid embedding of `Fin p →₀ ℕ` into `Fin p → ℝ`. -/
def orthantToReal (p : ℕ) : (Fin p →₀ ℕ) →+ (Fin p → ℝ) where
  toFun x i := (x i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Explicit coordinate formula for `orthantToReal`. -/
theorem orthantToReal_def (p : ℕ) (x : Fin p →₀ ℕ) : orthantToReal p x = fun i ↦ (x i : ℝ) := rfl

@[simp]
theorem orthantToReal_apply {p : ℕ} (x : Fin p →₀ ℕ) (i : Fin p) :
    orthantToReal p x i = (x i : ℝ) := rfl

/-- The coordinatewise embedding `orthantToReal p` is injective. -/
theorem orthantToReal_injective (p : ℕ) : Function.Injective (orthantToReal p) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)

/-- Every image vector under `orthantToReal p` is componentwise nonnegative in `Fin p → ℝ`. -/
theorem orthantToReal_nonneg {p : ℕ} (x : Fin p →₀ ℕ) : 0 ≤ orthantToReal p x :=
  fun i ↦ Nat.cast_nonneg (x i)

/-- Coordinatewise additive monoid embedding of `Fin p →₀ ℕ` into `Fin p → ℤ`. -/
def orthantToInt (p : ℕ) : (Fin p →₀ ℕ) →+ (Fin p → ℤ) where
  toFun x i := (x i : ℤ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Explicit coordinate formula for `orthantToInt`. -/
theorem orthantToInt_def (p : ℕ) (x : Fin p →₀ ℕ) : orthantToInt p x = fun i ↦ (x i : ℤ) := rfl

@[simp]
theorem orthantToInt_apply {p : ℕ} (x : Fin p →₀ ℕ) (i : Fin p) : orthantToInt p x i = (x i : ℤ) :=
  rfl

/-- The coordinatewise embedding `orthantToInt p` is injective. -/
theorem orthantToInt_injective (p : ℕ) : Function.Injective (orthantToInt p) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)

/-- Two-dimensional coordinate constructor `(a, b) ↦ a e_0 + b e_1` in `Fin 2 →₀ ℕ`. -/
noncomputable def vec2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Explicit unfolding of `vec2` in terms of `Finsupp.single`. -/
theorem vec2_def (a b : ℕ) : vec2 a b = Finsupp.single 0 a + Finsupp.single 1 b := rfl

@[simp] theorem vec2_zero_zero : vec2 0 0 = 0 := by simp [vec2_def]

@[simp] theorem vec2_apply_zero (a b : ℕ) : vec2 a b 0 = a := by simp [vec2_def]

@[simp] theorem vec2_apply_one (a b : ℕ) : vec2 a b 1 = b := by simp [vec2_def]

@[simp]
theorem vec2_add (a₁ b₁ a₂ b₂ : ℕ) : vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem nsmul_vec2 (n a b : ℕ) : n • vec2 a b = vec2 (n * a) (n * b) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem vec2_inj {a₁ b₁ a₂ b₂ : ℕ} : vec2 a₁ b₁ = vec2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  · simpa using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h
  · simpa using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) h

@[simp]
theorem vec2_eq_zero_iff {a b : ℕ} : vec2 a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← vec2_zero_zero, vec2_inj]

@[simp]
theorem vec2_le_vec2 {a₁ b₁ a₂ b₂ : ℕ} : vec2 a₁ b₁ ≤ vec2 a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  rw [Finsupp.le_def]; simp [Fin.forall_fin_two]

/-- The total coordinate degree of `vec2 a b` is `a + b`. -/
@[simp]
theorem degree_vec2 (a b : ℕ) : (vec2 a b).degree = a + b := by
  rw [vec2_def, map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- Every element of `Fin 2 →₀ ℕ` equals `vec2 (x 0) (x 1)`. -/
theorem eq_vec2 (x : Fin 2 →₀ ℕ) : x = vec2 (x 0) (x 1) := by
  ext i; fin_cases i <;> simp

end OrthantEmbeddings

/-! ### Affine integer cones, primitive generators, and extremal rays -/

section AffineIntegerCones

variable {p : ℕ}

/-- For every finite subset `B ⊆ Fin p →₀ ℕ`, the nonnegative integral lattice points of the real
pointed cone generated by `B` coincide with those of the rational pointed cone generated by `B`. -/
theorem latticePointsReal_eq_latticePointsRat (B : Finset (Fin p →₀ ℕ)) :
    (PointedCone.hull ℝ (orthantToReal p '' (B : Set (Fin p →₀ ℕ)))).latticePoints
      (orthantToReal p) =
    (PointedCone.hull ℚ (orthantToRat p '' (B : Set (Fin p →₀ ℕ)))).latticePoints
      (orthantToRat p) := by
  ext x
  simp only [PointedCone.mem_latticePoints]
  constructor
  · intro hxR
    by_contra hxQ
    have hFG : (PointedCone.hull ℚ (orthantToRat p '' (B : Set (Fin p →₀ ℕ)))).FG :=
      Submodule.fg_span (B.finite_toSet.image (orthantToRat p))
    obtain ⟨φ, hφ_nonneg, hφ_lt⟩ := hFG.exists_cone_dual_nonneg_and_lt_zero hxQ
    let φR : (Fin p → ℝ) →ₗ[ℝ] ℝ :=
      ∑ i : Fin p, (φ (Pi.single i 1) : ℝ) • LinearMap.proj i
    have hcompat : ∀ z : Fin p →₀ ℕ, φR (orthantToReal p z) = (φ (orthantToRat p z) : ℝ) := by
      intro z
      have hz_sum : orthantToRat p z = ∑ i : Fin p, (z i : ℚ) • Pi.single i 1 := by
        ext j; simp [Pi.single_apply]
      rw [hz_sum, map_sum]; simp [φR, mul_comm]
    have hR_nonneg : ∀ v ∈ PointedCone.hull ℝ (orthantToReal p '' (B : Set (Fin p →₀ ℕ))),
        0 ≤ φR v := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, rfl⟩ := hw
        rw [hcompat b]
        exact Rat.cast_nonneg.mpr (hφ_nonneg _ (PointedCone.subset_hull ⟨b, hb, rfl⟩))
      | zero => simp
      | add _ _ _ _ hu hw => rw [map_add]; exact add_nonneg hu hw
      | smul c u _ hu =>
        obtain ⟨c, hc⟩ := c
        change 0 ≤ φR (c • u); rw [map_smul, smul_eq_mul]; exact mul_nonneg hc hu
    exact (not_lt_of_ge (hcompat x ▸ hR_nonneg _ hxR)) (Rat.cast_lt_zero.mpr hφ_lt)
  · intro hxQ
    let castQR : (Fin p → ℚ) →+ (Fin p → ℝ) :=
      { toFun := fun v i ↦ (v i : ℝ)
        map_zero' := by ext i; simp
        map_add' := fun _ _ ↦ by ext i; simp }
    have hQ_to_R : ∀ v ∈ PointedCone.hull ℚ (orthantToRat p '' (B : Set (Fin p →₀ ℕ))),
        castQR v ∈ PointedCone.hull ℝ (orthantToReal p '' (B : Set (Fin p →₀ ℕ))) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, rfl⟩ := hw
        have hcast : castQR (orthantToRat p b) = orthantToReal p b := by ext i; simp [castQR]
        exact hcast ▸ PointedCone.subset_hull ⟨b, hb, rfl⟩
      | zero => simp
      | add _ _ _ _ hu hw => rw [map_add]; exact add_mem hu hw
      | smul q u _ hu =>
        obtain ⟨q, hq⟩ := q
        have hsmul : castQR (q • u) = (q : ℝ) • castQR u := by ext i; simp [castQR]
        change castQR (q • u) ∈ _; rw [hsmul]
        exact PointedCone.smul_mem _ (Rat.cast_nonneg.mpr hq) hu
    have hcast_x : castQR (orthantToRat p x) = orthantToReal p x := by ext i; simp [castQR]
    exact hcast_x ▸ hQ_to_R _ hxQ

/-- An additive submonoid `C ⊆ Fin p →₀ ℕ` is an *affine integer cone* if `C` is finitely
generated as an additive submonoid and arises as the nonnegative integer lattice points
`L_ℝ(A) ∩ ℕ^p` of the real pointed cone generated by a nonempty finite subset `A ⊆ C`. -/
class IsAffineIntegerCone (C : AddSubmonoid (Fin p →₀ ℕ)) : Prop where
  /-- Finite generation of `C` as an additive submonoid of `Fin p →₀ ℕ`. -/
  fg : C.FG
  /-- Real conic-hull presentation `C = L_ℝ(A) ∩ ℕ^p` for a nonempty finite subset `A ⊆ C`. -/
  exists_hull_latticePoints :
    ∃ A : Finset (Fin p →₀ ℕ), A.Nonempty ∧ (A : Set (Fin p →₀ ℕ)) ⊆ C ∧
      (PointedCone.hull ℝ (orthantToReal p '' (A : Set (Fin p →₀ ℕ)))).latticePoints
        (orthantToReal p) = C

/-- Characterization of `IsAffineIntegerCone C` via finite generation and conic lattice points. -/
theorem isAffineIntegerCone_iff (C : AddSubmonoid (Fin p →₀ ℕ)) :
    IsAffineIntegerCone C ↔
      C.FG ∧ ∃ A : Finset (Fin p →₀ ℕ), A.Nonempty ∧ (A : Set (Fin p →₀ ℕ)) ⊆ C ∧
        (PointedCone.hull ℝ (orthantToReal p '' (A : Set (Fin p →₀ ℕ)))).latticePoints
          (orthantToReal p) = C :=
  ⟨fun h ↦ ⟨h.fg, h.exists_hull_latticePoints⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

private lemma closure_insert_zero_single_eq_top (p : ℕ) :
    AddSubmonoid.closure
      ((insert 0 (Finset.univ.image fun i : Fin p ↦ Finsupp.single i 1) :
        Finset (Fin p →₀ ℕ)) : Set (Fin p →₀ ℕ)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin p, x i • Finsupp.single i 1 := by ext j; simp
  rw [hx]
  refine sum_mem fun i _ ↦ nsmul_mem (AddSubmonoid.subset_closure ?_) (x i)
  exact Finset.mem_coe.mpr
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- The full nonnegative integer orthant `⊤ : AddSubmonoid (Fin p →₀ ℕ)` is an affine integer cone
for every dimension `p : ℕ`. -/
instance instIsAffineIntegerConeTop :
    IsAffineIntegerCone (⊤ : AddSubmonoid (Fin p →₀ ℕ)) where
  fg := by
    classical
    exact AddSubmonoid.isAddFG_iff.mpr
      ⟨insert 0 (Finset.univ.image fun i : Fin p ↦ Finsupp.single i 1),
        closure_insert_zero_single_eq_top p⟩
  exists_hull_latticePoints := by
    classical
    refine ⟨insert 0 (Finset.univ.image fun i : Fin p ↦ Finsupp.single i 1),
      Finset.insert_nonempty 0 _, fun _ _ ↦ trivial, ?_⟩
    rw [eq_top_iff, ← closure_insert_zero_single_eq_top p, AddSubmonoid.closure_le]
    intro a ha
    rw [ SetLike.mem_coe, PointedCone.mem_latticePoints]
    exact PointedCone.subset_hull ⟨a, ha, rfl⟩

/-- The zero submonoid `⊥ : AddSubmonoid (Fin p →₀ ℕ)` is an affine integer cone. -/
instance instIsAffineIntegerConeBot :
    IsAffineIntegerCone (⊥ : AddSubmonoid (Fin p →₀ ℕ)) where
  fg := AddSubmonoid.FG.bot
  exists_hull_latticePoints := by
    refine ⟨{0}, Finset.singleton_nonempty 0, by simp, ?_⟩
    ext x
    rw [Finset.coe_singleton, Set.image_singleton, map_zero, PointedCone.mem_latticePoints,
      PointedCone.mem_hull_singleton, AddSubmonoid.mem_bot]
    exact ⟨fun ⟨_, _, h⟩ ↦ orthantToReal_injective p (by simpa using h.symm),
      fun h ↦ ⟨0, le_rfl, by simp [h]⟩⟩

/-- Every affine integer cone `C ⊆ Fin p →₀ ℕ` equals the lattice points of the rational pointed
cone generated by a nonempty finite subset `A ⊆ C`. -/
theorem IsAffineIntegerCone.exists_rat_hull_latticePoints
    (C : AddSubmonoid (Fin p →₀ ℕ)) [IsAffineIntegerCone C] :
    ∃ A : Finset (Fin p →₀ ℕ), A.Nonempty ∧ (A : Set (Fin p →₀ ℕ)) ⊆ C ∧
      (PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))).latticePoints
        (orthantToRat p) = C := by
  obtain ⟨A, hAne, hAC, hAhull⟩ := IsAffineIntegerCone.exists_hull_latticePoints (C := C)
  exact ⟨A, hAne, hAC, latticePointsReal_eq_latticePointsRat A ▸ hAhull⟩

/-- Any affine integer cone `C ⊆ Fin p →₀ ℕ` is saturated under positive natural scalar division:
if `k ≠ 0` and `k • x ∈ C`, then `x ∈ C`. -/
theorem IsAffineIntegerCone.mem_of_nsmul_mem {C : AddSubmonoid (Fin p →₀ ℕ)}
    [IsAffineIntegerCone C] {k : ℕ} (hk : k ≠ 0) {x : Fin p →₀ ℕ} (hx : k • x ∈ C) :
    x ∈ C := by
  obtain ⟨A, -, -, hA⟩ := IsAffineIntegerCone.exists_hull_latticePoints (C := C)
  rw [← hA] at hx ⊢
  exact (PointedCone.nsmul_mem_latticePoints_iff _ _ (Nat.pos_of_ne_zero hk) x).mp hx

/-- A nonzero element `r ∈ C` is *primitive* in `C` if no integer `k > 1` divides `r` inside `C`. -/
def IsPrimitiveInCone (C : AddSubmonoid (Fin p →₀ ℕ)) (r : Fin p →₀ ℕ) : Prop :=
  r ∈ C ∧ r ≠ 0 ∧ ∀ k : ℕ, ∀ x ∈ C, k ≠ 0 → r = k • x → k = 1

/-- Explicit unfolding of `IsPrimitiveInCone`. -/
theorem isPrimitiveInCone_def (C : AddSubmonoid (Fin p →₀ ℕ)) (r : Fin p →₀ ℕ) :
    IsPrimitiveInCone C r ↔ r ∈ C ∧ r ≠ 0 ∧ ∀ k : ℕ, ∀ x ∈ C, k ≠ 0 → r = k • x → k = 1 :=
  Iff.rfl

/-- A submonoid `τ ⊆ Fin p →₀ ℕ` is an *extremal ray* of `C` if `τ = ℕ r` for a primitive element
`r ∈ C`, `τ` is saturated in `C` under positive scalar multiples, and `τ` is a face of `C` under
addition (`x + y ∈ τ → x ∈ τ ∧ y ∈ τ` for `x, y ∈ C`). -/
def IsExtremalRay (C τ : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  (∃ r, IsPrimitiveInCone C r ∧ τ = AddSubmonoid.closure {r}) ∧
    (∀ k : ℕ, ∀ x ∈ C, k ≠ 0 → k • x ∈ τ → x ∈ τ) ∧
    (∀ x ∈ C, ∀ y ∈ C, x + y ∈ τ → x ∈ τ ∧ y ∈ τ)

/-- Explicit unfolding of `IsExtremalRay`. -/
theorem isExtremalRay_def (C τ : AddSubmonoid (Fin p →₀ ℕ)) :
    IsExtremalRay C τ ↔
      (∃ r, IsPrimitiveInCone C r ∧ τ = AddSubmonoid.closure {r}) ∧
        (∀ k : ℕ, ∀ x ∈ C, k ≠ 0 → k • x ∈ τ → x ∈ τ) ∧
        (∀ x ∈ C, ∀ y ∈ C, x + y ∈ τ → x ∈ τ ∧ y ∈ τ) :=
  Iff.rfl

/-- Every extremal ray `τ` of `C` is contained in `C`. -/
theorem IsExtremalRay.le {C τ : AddSubmonoid (Fin p →₀ ℕ)} (hτ : IsExtremalRay C τ) : τ ≤ C := by
  obtain ⟨⟨r, hr, rfl⟩, -, -⟩ := hτ
  exact AddSubmonoid.closure_le.mpr (Set.singleton_subset_iff.mpr hr.1)

/-- Every extremal ray `τ` of `C` admits a unique primitive generator `r ∈ C` with
`τ = AddSubmonoid.closure {r}`. -/
theorem IsExtremalRay.existsUnique_primitive {C τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) :
    ∃! r : Fin p →₀ ℕ, IsPrimitiveInCone C r ∧ τ = AddSubmonoid.closure {r} := by
  obtain ⟨⟨r, hr, hτ_eq⟩, -, -⟩ := hτ
  refine ⟨r, ⟨hr, hτ_eq⟩, fun r' ⟨hr', hτ_eq'⟩ ↦ ?_⟩
  have hr'_mem : r' ∈ AddSubmonoid.closure {r} :=
    hτ_eq ▸ hτ_eq'.symm ▸ AddSubmonoid.subset_closure rfl
  obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.mp hr'_mem
  have hn0 : n ≠ 0 := fun h0 ↦ hr'.2.1 (by simpa [h0] using hn.symm)
  simpa [hr'.2.2 n r hr.1 hn0 hn.symm] using hn.symm

/-- The unique primitive integral generator `r_τ ∈ C \ {0}` of an extremal ray `τ` of `C`. -/
noncomputable def rayGen {C τ : AddSubmonoid (Fin p →₀ ℕ)} (hτ : IsExtremalRay C τ) : Fin p →₀ ℕ :=
  hτ.existsUnique_primitive.choose

/-- Explicit unfolding of `rayGen` via `IsExtremalRay.existsUnique_primitive`. -/
theorem rayGen_def {C τ : AddSubmonoid (Fin p →₀ ℕ)} (hτ : IsExtremalRay C τ) :
    rayGen hτ = hτ.existsUnique_primitive.choose := rfl

/-- The canonical generator `rayGen hτ` of an extremal ray is primitive in `C`. -/
theorem isPrimitiveInCone_rayGen {C τ : AddSubmonoid (Fin p →₀ ℕ)} (hτ : IsExtremalRay C τ) :
    IsPrimitiveInCone C (rayGen hτ) :=
  hτ.existsUnique_primitive.choose_spec.1.1

/-- The canonical generator `rayGen hτ` belongs to the ambient cone `C`. -/
theorem rayGen_mem_cone {C τ : AddSubmonoid (Fin p →₀ ℕ)} (hτ : IsExtremalRay C τ) :
    rayGen hτ ∈ C :=
  (isPrimitiveInCone_rayGen hτ).1

/-- The canonical generator `rayGen hτ` of an extremal ray is nonzero. -/
theorem rayGen_ne_zero {C τ : AddSubmonoid (Fin p →₀ ℕ)} (hτ : IsExtremalRay C τ) :
    rayGen hτ ≠ 0 :=
  (isPrimitiveInCone_rayGen hτ).2.1

/-- The additive submonoid generated by `rayGen hτ` equals the extremal ray `τ`. -/
@[simp]
theorem closure_singleton_rayGen {C τ : AddSubmonoid (Fin p →₀ ℕ)} (hτ : IsExtremalRay C τ) :
    AddSubmonoid.closure {rayGen hτ} = τ :=
  hτ.existsUnique_primitive.choose_spec.1.2.symm

/-- The canonical generator `rayGen hτ` belongs to `τ`. -/
theorem rayGen_mem_ray {C τ : AddSubmonoid (Fin p →₀ ℕ)} (hτ : IsExtremalRay C τ) :
    rayGen hτ ∈ τ := by
  have hmem : rayGen hτ ∈ AddSubmonoid.closure {rayGen hτ} := AddSubmonoid.subset_closure rfl
  rwa [closure_singleton_rayGen hτ] at hmem

/-- An element belongs to an extremal ray `τ` if and only if it is a natural multiple of
`rayGen hτ`. -/
theorem mem_ray_iff_exists_nsmul {C τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) {x : Fin p →₀ ℕ} :
    x ∈ τ ↔ ∃ n : ℕ, x = n • rayGen hτ := by
  have h := AddSubmonoid.mem_closure_singleton (x := rayGen hτ) (y := x)
  rw [closure_singleton_rayGen hτ] at h
  exact h.trans (exists_congr fun _ ↦ eq_comm)

/-- The primitive generator `rayGen hτ` is the componentwise minimum of `τ \ {0}`. -/
theorem rayGen_le_of_mem {C τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) {x : Fin p →₀ ℕ} (hx : x ∈ τ) (hx0 : x ≠ 0) :
    rayGen hτ ≤ x := by
  obtain ⟨n, rfl⟩ := (mem_ray_iff_exists_nsmul hτ).mp hx
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hx0 (by simp [h0])
  exact fun i ↦ by simpa using Nat.mul_le_mul_right (rayGen hτ i) hn

private lemma exists_primitive_nsmul {C : AddSubmonoid (Fin p →₀ ℕ)} [IsAffineIntegerCone C]
    {m : Fin p →₀ ℕ} (hmC : m ∈ C) (hm0 : m ≠ 0) :
    ∃ (g : ℕ) (r : Fin p →₀ ℕ), g ≠ 0 ∧ IsPrimitiveInCone C r ∧ m = g • r := by
  let g : ℕ := (Finset.univ : Finset (Fin p)).gcd fun i ↦ m i
  have hg0 : g ≠ 0 := fun hg ↦
    hm0 (Finsupp.ext fun i ↦ (Finset.gcd_eq_zero_iff.mp hg) i (Finset.mem_univ i))
  let r : Fin p →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun i ↦ m i / g) (fun _ _ ↦ Finset.mem_univ _)
  have hgr : g • r = m :=
    Finsupp.ext fun i ↦ Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hrC : r ∈ C := IsAffineIntegerCone.mem_of_nsmul_mem hg0 (hgr.symm ▸ hmC)
  have hr0 : r ≠ 0 := fun h0 ↦ hm0 (by rw [← hgr, h0, smul_zero])
  refine ⟨g, r, hg0, ⟨hrC, hr0, fun k x _ _ hr_kx ↦ ?_⟩, hgr.symm⟩
  have hgk_dvd : ∀ i : Fin p, g * k ∣ m i := fun i ↦ by
    refine ⟨x i, ?_⟩
    have hi1 : g * r i = m i := congrArg (fun v : Fin p →₀ ℕ ↦ v i) hgr
    have hi2 : r i = k * x i := congrArg (fun v : Fin p →₀ ℕ ↦ v i) hr_kx
    rw [← hi1, hi2, mul_assoc]
  obtain ⟨u, hu⟩ := Finset.dvd_gcd fun i _ ↦ hgk_dvd i
  have h1 : k * u = 1 := Nat.mul_left_cancel (Nat.pos_of_ne_zero hg0) (by linarith)
  exact Nat.eq_one_of_mul_eq_one_right h1

private lemma ratCone_nonneg (A : Finset (Fin p →₀ ℕ))
    {v : Fin p → ℚ} (hv : v ∈ PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))) :
    0 ≤ v := by
  induction hv using Submodule.span_induction with
  | mem _ hw => obtain ⟨a, _, rfl⟩ := hw; exact orthantToRat_nonneg a
  | zero => exact le_rfl
  | add _ _ _ _ hu hw => exact add_nonneg hu hw
  | smul c _ _ hu => exact fun i ↦ mul_nonneg c.val_nonneg (hu i)

private lemma ratCone_salient (A : Finset (Fin p →₀ ℕ)) :
    ((PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))) :
      ConvexCone ℚ (Fin p → ℚ)).Salient :=
  fun _ hv hv0 hneg ↦ hv0 <| funext fun i ↦
    le_antisymm (neg_nonneg.mp (ratCone_nonneg A hneg i)) (ratCone_nonneg A hv i)

private lemma rat_den_mul_eq_natAbs {q : ℚ} (hq : 0 ≤ q) :
    (q.den : ℚ) * q = (q.num.natAbs : ℚ) := by
  have ha_cast : (q.num.natAbs : ℚ) = (q.num : ℚ) :=
    (Int.cast_natCast _).symm.trans
      (congrArg Int.cast (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)))
  calc (q.den : ℚ) * q
      = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
        congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
    _ = (q.num : ℚ) := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)
    _ = (q.num.natAbs : ℚ) := ha_cast.symm

private lemma exists_pos_nat_smul_eq_orthantToRat {v : Fin p → ℚ} (hv : 0 ≤ v) :
    ∃ (D : ℕ) (x : Fin p →₀ ℕ), 0 < D ∧ (D : ℚ) • v = orthantToRat p x := by
  let D : ℕ := ∏ i : Fin p, (v i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (v i).den_pos
  let x : Fin p →₀ ℕ := Finsupp.onFinset Finset.univ
    (fun i ↦ (v i).num.natAbs * (D / (v i).den)) (fun _ _ ↦ Finset.mem_univ _)
  refine ⟨D, x, hD, funext fun i ↦ ?_⟩
  change (D : ℚ) * v i = (((v i).num.natAbs * (D / (v i).den) : ℕ) : ℚ)
  have hdvd : (v i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hD_eq : (D : ℚ) = ((v i).den : ℚ) * ((D / (v i).den : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  calc (D : ℚ) * v i
      = ((D / (v i).den : ℕ) : ℚ) * (((v i).den : ℚ) * v i) := by rw [hD_eq]; ring
    _ = (((v i).num.natAbs * (D / (v i).den) : ℕ) : ℚ) := by
      rw [rat_den_mul_eq_natAbs (hv i), Nat.cast_mul]; ring

private lemma hull_primitive_latticePoints {C : AddSubmonoid (Fin p →₀ ℕ)} [IsAffineIntegerCone C]
    {r : Fin p →₀ ℕ} (hr : IsPrimitiveInCone C r) :
    (PointedCone.hull ℚ {orthantToRat p r}).latticePoints (orthantToRat p) =
      AddSubmonoid.closure {r} := by
  apply le_antisymm
  · intro x hx
    rw [PointedCone.mem_latticePoints, PointedCone.mem_hull_singleton] at hx
    obtain ⟨q, hq, hqx⟩ := hx
    let a : ℕ := q.num.natAbs
    let b : ℕ := q.den
    have hba : (b : ℚ) * q = (a : ℚ) := rat_den_mul_eq_natAbs hq
    have hbx : b • x = a • r := by
      apply orthantToRat_injective p
      simp only [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
      rw [← hqx, smul_smul, hba]
    have hb_dvd : ∀ i : Fin p, b ∣ r i := fun i ↦
      q.reduced.symm.dvd_of_dvd_mul_left
        ⟨x i, (by simpa using congrArg (fun w : Fin p →₀ ℕ ↦ w i) hbx : b * x i = a * r i).symm⟩
    let y : Fin p →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun i ↦ r i / b) (fun _ _ ↦ Finset.mem_univ _)
    have hby : b • y = r := Finsupp.ext fun i ↦ Nat.mul_div_cancel' (hb_dvd i)
    have hyC : y ∈ C := IsAffineIntegerCone.mem_of_nsmul_mem q.den_nz (hby.symm ▸ hr.1)
    have hb1 : b = 1 := hr.2.2 b y hyC q.den_nz hby.symm
    have hx_ar : x = a • r := by simpa [hb1] using hbx
    exact hx_ar ▸ nsmul_mem (AddSubmonoid.subset_closure rfl) a
  · rw [AddSubmonoid.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
      PointedCone.mem_latticePoints]
    exact PointedCone.subset_hull rfl

private lemma hull_rayGen_isFaceOf {A : Finset (Fin p →₀ ℕ)} {C τ : AddSubmonoid (Fin p →₀ ℕ)}
    [IsAffineIntegerCone C]
    (hK : (PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))).latticePoints
      (orthantToRat p) = C)
    (hτ : IsExtremalRay C τ) :
    (PointedCone.hull ℚ {orthantToRat p (rayGen hτ)}).IsFaceOf
      (PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))) := by
  set K := PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))
  set F := PointedCone.hull ℚ {orthantToRat p (rayGen hτ)}
  have hFlat : F.latticePoints (orthantToRat p) = τ :=
    (hull_primitive_latticePoints (isPrimitiveInCone_rayGen hτ)).trans (closure_singleton_rayGen hτ)
  have hrK : orthantToRat p (rayGen hτ) ∈ K := by
    rw [← PointedCone.mem_latticePoints, hK]; exact rayGen_mem_cone hτ
  refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hrK), fun {u v a} hu hv ha huv ↦ ?_⟩
  have hauK : a • u ∈ K := K.smul_mem ha.le hu
  obtain ⟨D₁, x₁, hD₁, hx₁_eq⟩ := exists_pos_nat_smul_eq_orthantToRat (ratCone_nonneg A hauK)
  obtain ⟨D₂, x₂, hD₂, hx₂_eq⟩ := exists_pos_nat_smul_eq_orthantToRat (ratCone_nonneg A hv)
  have hx₁C : x₁ ∈ C := by
    rw [← hK, PointedCone.mem_latticePoints, ← hx₁_eq]; exact K.smul_mem (Nat.cast_nonneg D₁) hauK
  have hx₂C : x₂ ∈ C := by
    rw [← hK, PointedCone.mem_latticePoints, ← hx₂_eq]; exact K.smul_mem (Nat.cast_nonneg D₂) hv
  have hsum_eq : orthantToRat p (D₂ • x₁ + D₁ • x₂) = ((D₁ * D₂ : ℕ) : ℚ) • (a • u + v) := by
    ext i
    have h1 := congrFun hx₁_eq i
    have h2 := congrFun hx₂_eq i
    simp only [Pi.smul_apply, smul_eq_mul, orthantToRat_apply] at h1 h2
    simp only [orthantToRat_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_mul]
    rw [← h1, ← h2]; ring
  have hsum_mem : D₂ • x₁ + D₁ • x₂ ∈ τ := by
    rw [← hFlat, PointedCone.mem_latticePoints, hsum_eq]
    exact F.smul_mem (Nat.cast_nonneg _) huv
  have hx₁_mem : D₂ • x₁ ∈ τ :=
    (hτ.2.2 _ (nsmul_mem hx₁C D₂) _ (nsmul_mem hx₂C D₁) hsum_mem).1
  have hmemF : (((D₂ * D₁ : ℕ) : ℚ) * a) • u ∈ F := by
    have hF₁ : orthantToRat p (D₂ • x₁) ∈ F := by
      rw [← PointedCone.mem_latticePoints, hFlat]; exact hx₁_mem
    have heq : orthantToRat p (D₂ • x₁) = (((D₂ * D₁ : ℕ) : ℚ) * a) • u := by
      ext i
      have h1 := congrFun hx₁_eq i
      simp only [Pi.smul_apply, smul_eq_mul, orthantToRat_apply] at h1
      simp only [orthantToRat_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      rw [← h1]; ring
    rwa [heq] at hF₁
  exact (F.smul_mem_iff (mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hD₂ hD₁)) ha)).mp hmemF

private lemma exists_extremalRay_of_face_ray {A : Finset (Fin p →₀ ℕ)}
    {C : AddSubmonoid (Fin p →₀ ℕ)} [IsAffineIntegerCone C]
    (hK : (PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))).latticePoints
      (orthantToRat p) = C)
    {v : Fin p → ℚ} (hv0 : v ≠ 0)
    (hv_face : (PointedCone.hull ℚ {v}).IsFaceOf
      (PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ))))) :
    ∃ (τ : AddSubmonoid (Fin p →₀ ℕ)) (hτ : IsExtremalRay C τ) (c : ℚ),
      0 ≤ c ∧ v = c • orthantToRat p (rayGen hτ) := by
  set K := PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))
  have hvK : v ∈ K := hv_face.le (PointedCone.subset_hull rfl)
  obtain ⟨D, m, hD, hm_eq⟩ := exists_pos_nat_smul_eq_orthantToRat (ratCone_nonneg A hvK)
  have hmC : m ∈ C := by
    rw [← hK, PointedCone.mem_latticePoints, ← hm_eq]; exact K.smul_mem (Nat.cast_nonneg D) hvK
  have hm0 : m ≠ 0 := fun h0 ↦ hv0 <|
    (smul_eq_zero.mp (by simpa [h0] using hm_eq : (D : ℚ) • v = 0)).resolve_left
      (Nat.cast_ne_zero.mpr hD.ne')
  obtain ⟨g, r, hg0, hr_prim, rfl⟩ := exists_primitive_nsmul hmC hm0
  have hv_eq : v = ((g : ℚ) / (D : ℚ)) • orthantToRat p r := by
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have h1 : (D : ℚ) • v = (g : ℚ) • orthantToRat p r := by
      simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using hm_eq
    calc v = (D : ℚ)⁻¹ • ((D : ℚ) • v) := by rw [inv_smul_smul₀ hD_ne]
      _ = ((g : ℚ) / (D : ℚ)) • orthantToRat p r := by rw [h1, smul_smul, div_eq_inv_mul]
  have hc_pos : 0 < (g : ℚ) / (D : ℚ) :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg0)) (Nat.cast_pos.mpr hD)
  have hhull_eq : PointedCone.hull ℚ {v} = PointedCone.hull ℚ {orthantToRat p r} := by
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff, hv_eq]
      exact PointedCone.smul_mem _ hc_pos.le (PointedCone.subset_hull rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have hr_eq : orthantToRat p r = ((D : ℚ) / (g : ℚ)) • v := by
        rw [hv_eq, smul_smul, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hg0),
          div_self (Nat.cast_ne_zero.mpr hD.ne'), one_smul]
      rw [hr_eq]
      exact PointedCone.smul_mem _ ((inv_pos.mpr hc_pos).le.trans_eq (inv_div _ _))
        (PointedCone.subset_hull rfl)
  let τ : AddSubmonoid (Fin p →₀ ℕ) := AddSubmonoid.closure {r}
  let F : PointedCone ℚ (Fin p → ℚ) := PointedCone.hull ℚ {orthantToRat p r}
  have hF_face : F.IsFaceOf K := by change (PointedCone.hull ℚ _) |>.IsFaceOf K; rwa [← hhull_eq]
  have hF_lat : F.latticePoints (orthantToRat p) = τ := hull_primitive_latticePoints hr_prim
  have hτ : IsExtremalRay C τ := by
    refine ⟨⟨r, hr_prim, rfl⟩, fun k x _ hk hkx ↦ ?_, fun x hxC y hyC hxy ↦ ?_⟩
    · rw [← hF_lat] at hkx ⊢
      exact (PointedCone.nsmul_mem_latticePoints_iff F _ (Nat.pos_of_ne_zero hk) x).mp hkx
    · rw [← hF_lat, PointedCone.mem_latticePoints, map_add] at hxy
      have hxK : orthantToRat p x ∈ K := by rwa [← PointedCone.mem_latticePoints, hK]
      have hyK : orthantToRat p y ∈ K := by rwa [← PointedCone.mem_latticePoints, hK]
      obtain ⟨hxF, hyF⟩ := (hF_face.add_mem_iff_mem hxK hyK).mp hxy
      exact ⟨hF_lat ▸ PointedCone.mem_latticePoints.mpr hxF,
        hF_lat ▸ PointedCone.mem_latticePoints.mpr hyF⟩
  have hr_eq : rayGen hτ = r :=
    hτ.existsUnique_primitive.unique hτ.existsUnique_primitive.choose_spec.1 ⟨hr_prim, rfl⟩
  exact ⟨τ, hτ, (g : ℚ) / (D : ℚ), hc_pos.le, hr_eq ▸ hv_eq⟩

/-- Every affine integer cone `C ⊆ Fin p →₀ ℕ` has only finitely many extremal rays. -/
theorem finite_isExtremalRay (C : AddSubmonoid (Fin p →₀ ℕ)) [IsAffineIntegerCone C] :
    {τ | IsExtremalRay C τ}.Finite := by
  obtain ⟨A, -, -, hK⟩ := IsAffineIntegerCone.exists_rat_hull_latticePoints C
  set K := PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))
  have hFG : K.FG := Submodule.fg_span (A.finite_toSet.image (orthantToRat p))
  let _ : Finite K.Face := PointedCone.FG.finite_face hFG
  let toFace : {τ // IsExtremalRay C τ} → K.Face := fun τ ↦
    ⟨PointedCone.hull ℚ {orthantToRat p (rayGen τ.property)}, hull_rayGen_isFaceOf hK τ.property⟩
  have hinj : Function.Injective toFace := by
    intro τ₁ τ₂ h
    have hhull : PointedCone.hull ℚ {orthantToRat p (rayGen τ₁.property)} =
        PointedCone.hull ℚ {orthantToRat p (rayGen τ₂.property)} :=
      congrArg PointedCone.Face.toPointedCone h
    apply Subtype.ext
    have h₁ := (hull_primitive_latticePoints (isPrimitiveInCone_rayGen τ₁.property)).trans
      (closure_singleton_rayGen τ₁.property)
    have h₂ := (hull_primitive_latticePoints (isPrimitiveInCone_rayGen τ₂.property)).trans
      (closure_singleton_rayGen τ₂.property)
    rw [← h₁, ← h₂, hhull]
  exact Set.finite_coe_iff.mp (Finite.of_injective toFace hinj)

/-- The `Finset` of all extremal rays of an affine integer cone `C ⊆ Fin p →₀ ℕ`. -/
noncomputable def extremalRays (C : AddSubmonoid (Fin p →₀ ℕ)) [IsAffineIntegerCone C] :
    Finset (AddSubmonoid (Fin p →₀ ℕ)) :=
  (finite_isExtremalRay C).toFinset

/-- Explicit unfolding of `extremalRays` as `(finite_isExtremalRay C).toFinset`. -/
theorem extremalRays_def (C : AddSubmonoid (Fin p →₀ ℕ)) [IsAffineIntegerCone C] :
    extremalRays C = (finite_isExtremalRay C).toFinset := rfl

@[simp]
theorem mem_extremalRays {C : AddSubmonoid (Fin p →₀ ℕ)} [IsAffineIntegerCone C]
    {τ : AddSubmonoid (Fin p →₀ ℕ)} :
    τ ∈ extremalRays C ↔ IsExtremalRay C τ :=
  (finite_isExtremalRay C).mem_toFinset

/-- Every element `x ∈ C` of an affine integer cone admits a nonnegative rational linear
representation in terms of the primitive generators of the extremal rays of `C`. -/
theorem exists_nonneg_rat_sum_rayGen {C : AddSubmonoid (Fin p →₀ ℕ)} [IsAffineIntegerCone C]
    {x : Fin p →₀ ℕ} (hx : x ∈ C) :
    ∃ q : {τ // τ ∈ extremalRays C} → ℚ, (∀ τ, 0 ≤ q τ) ∧
      orthantToRat p x =
        ∑ τ : {τ // τ ∈ extremalRays C},
          q τ • orthantToRat p (rayGen (mem_extremalRays.mp τ.property)) := by
  classical
  obtain ⟨A, -, -, hK⟩ := IsAffineIntegerCone.exists_rat_hull_latticePoints C
  set K := PointedCone.hull ℚ (orthantToRat p '' (A : Set (Fin p →₀ ℕ)))
  have hFG : K.FG := Submodule.fg_span (A.finite_toSet.image (orthantToRat p))
  obtain ⟨s, hs_hull, hs_face⟩ :=
    PointedCone.FG.exists_finset_hull_eq_isFaceOf hFG (ratCone_salient A)
  let g : {τ // τ ∈ extremalRays C} → Fin p → ℚ :=
    fun τ ↦ orthantToRat p (rayGen (mem_extremalRays.mp τ.property))
  have hs_span : ∀ v ∈ s, ∃ q : {τ // τ ∈ extremalRays C} → ℚ,
      (∀ τ, 0 ≤ q τ) ∧ v = ∑ τ, q τ • g τ := by
    intro v hv
    obtain ⟨hv0, hvF⟩ := hs_face v hv
    obtain ⟨τ, hτ, c, hc, hv_eq⟩ := exists_extremalRay_of_face_ray hK hv0 hvF
    let τ₀ : {τ // τ ∈ extremalRays C} := ⟨τ, mem_extremalRays.mpr hτ⟩
    refine ⟨Pi.single τ₀ c, fun u ↦ ?_, ?_⟩
    · by_cases hu : u = τ₀; · subst hu; simpa using hc
      · simp [hu]
    · rw [Fintype.sum_eq_single τ₀ (fun u hu ↦ by simp [hu]), Pi.single_eq_same]; exact hv_eq
  have hxK : orthantToRat p x ∈ PointedCone.hull ℚ (s : Set (Fin p → ℚ)) := by
    rw [hs_hull, ← PointedCone.mem_latticePoints, hK]; exact hx
  suffices ∀ w ∈ PointedCone.hull ℚ (s : Set (Fin p → ℚ)),
      ∃ q : {τ // τ ∈ extremalRays C} → ℚ, (∀ τ, 0 ≤ q τ) ∧ w = ∑ τ, q τ • g τ from
    this _ hxK
  intro w hw
  induction hw using Submodule.span_induction with
  | mem v hv => exact hs_span v hv
  | zero => exact ⟨0, fun _ ↦ le_rfl, by simp⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨q₁, hq₁, rfl⟩ := hu; obtain ⟨q₂, hq₂, rfl⟩ := hv
    exact ⟨q₁ + q₂, fun τ ↦ add_nonneg (hq₁ τ) (hq₂ τ),
      by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  | smul c u _ hu =>
    obtain ⟨c, hc⟩ := c; obtain ⟨q, hq, hu_eq⟩ := hu
    refine ⟨fun τ ↦ c * q τ, fun τ ↦ mul_nonneg hc (hq τ), ?_⟩
    change c • u = _; rw [hu_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ smul_smul c (q τ) (g τ)

/-- An affine integer cone `C ⊆ Fin p →₀ ℕ` has at least one extremal ray if and only if
`C ≠ ⊥`. -/
theorem extremalRays_nonempty_iff {C : AddSubmonoid (Fin p →₀ ℕ)} [IsAffineIntegerCone C] :
    (extremalRays C).Nonempty ↔ C ≠ ⊥ := by
  constructor
  · rintro ⟨τ, hτ⟩ hbot
    exact rayGen_ne_zero (mem_extremalRays.mp hτ)
      (AddSubmonoid.mem_bot.mp (hbot ▸ rayGen_mem_cone (mem_extremalRays.mp hτ)))
  · intro hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨q, -, hq⟩ := exists_nonneg_rat_sum_rayGen hx
    have hempty : IsEmpty {τ // τ ∈ extremalRays C} := ⟨fun ⟨_, h⟩ ↦ by simp [hemp] at h⟩
    have h0 : orthantToRat p x = 0 := by rw [hq, Fintype.sum_empty]
    exact AddSubmonoid.mem_bot.mpr (orthantToRat_injective p (by simpa using h0))

private lemma mem_closure_single_one_iff (i : Fin p) (x : Fin p →₀ ℕ) :
    x ∈ AddSubmonoid.closure ({Finsupp.single i 1} : Set (Fin p →₀ ℕ)) ↔
      ∀ j : Fin p, j ≠ i → x j = 0 := by
  rw [AddSubmonoid.mem_closure_singleton]
  refine ⟨?_, fun h ↦ ⟨x i, Finsupp.ext fun j ↦ ?_⟩⟩
  · rintro ⟨n, rfl⟩ j hji; simp [Ne.symm hji]
  · by_cases hji : j = i
    · subst hji; simp
    · simp [Ne.symm hji, h j hji]

private lemma isPrimitiveInCone_top_single_one (i : Fin p) :
    IsPrimitiveInCone (⊤ : AddSubmonoid (Fin p →₀ ℕ)) (Finsupp.single i 1) := by
  refine ⟨trivial, fun h0 ↦ ?_, fun k x _ _ hkx ↦ ?_⟩
  · simpa using congrArg (fun v : Fin p →₀ ℕ ↦ v i) h0
  · exact Nat.eq_one_of_mul_eq_one_right
      (by simpa using (congrArg (fun v : Fin p →₀ ℕ ↦ v i) hkx).symm)

/-- A submonoid `τ ⊆ Fin p →₀ ℕ` is an extremal ray of the full orthant `⊤` if and only if `τ` is
generated by a standard coordinate basis vector `Finsupp.single i 1`. -/
theorem isExtremalRay_top_iff {τ : AddSubmonoid (Fin p →₀ ℕ)} :
    IsExtremalRay ⊤ τ ↔ ∃ i : Fin p, τ = AddSubmonoid.closure {Finsupp.single i 1} := by
  constructor
  · intro hτ
    obtain ⟨i, hi⟩ : ∃ i : Fin p, rayGen hτ i ≠ 0 := by
      by_contra! hall; exact rayGen_ne_zero hτ (Finsupp.ext hall)
    have hdecomp : rayGen hτ = rayGen hτ i • Finsupp.single i 1 + (rayGen hτ).erase i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hsum_mem : rayGen hτ i • Finsupp.single i 1 + (rayGen hτ).erase i ∈ τ :=
      hdecomp ▸ rayGen_mem_ray hτ
    have hsingle_mem : Finsupp.single i 1 ∈ τ :=
      hτ.2.1 _ _ trivial hi (hτ.2.2 _ trivial _ trivial hsum_mem).1
    obtain ⟨n, hn⟩ := (mem_ray_iff_exists_nsmul hτ).mp hsingle_mem
    have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_right
      (by simpa using (congrArg (fun v : Fin p →₀ ℕ ↦ v i) hn).symm)
    have hr_eq : rayGen hτ = Finsupp.single i 1 := by simpa [hn1] using hn.symm
    exact ⟨i, by rw [← closure_singleton_rayGen hτ, hr_eq]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨Finsupp.single i 1, isPrimitiveInCone_top_single_one i, rfl⟩,
      fun k x _ hk hkx ↦ ?_, fun x _ y _ hxy ↦ ?_⟩
    · rw [mem_closure_single_one_iff] at hkx ⊢
      exact fun j hji ↦ (mul_eq_zero.mp (by simpa using hkx j hji)).resolve_left hk
    · rw [mem_closure_single_one_iff] at hxy
      rw [mem_closure_single_one_iff, mem_closure_single_one_iff]
      exact ⟨fun j hji ↦ Nat.eq_zero_of_add_eq_zero_right (hxy j hji),
        fun j hji ↦ Nat.eq_zero_of_add_eq_zero_left (hxy j hji)⟩

/-- Distinct coordinate axes `AddSubmonoid.closure {Finsupp.single i 1}` in `Fin p →₀ ℕ` are
distinct submonoids. -/
theorem closure_single_one_injective (p : ℕ) :
    Function.Injective (fun i : Fin p ↦ AddSubmonoid.closure ({Finsupp.single i 1} :
      Set (Fin p →₀ ℕ))) := by
  intro i j h
  by_contra hij
  have h' : AddSubmonoid.closure ({Finsupp.single i 1} : Set (Fin p →₀ ℕ)) =
      AddSubmonoid.closure {Finsupp.single j 1} := h
  have hmem : Finsupp.single i 1 ∈ AddSubmonoid.closure ({Finsupp.single j 1} :
      Set (Fin p →₀ ℕ)) := by rw [← h']; exact AddSubmonoid.subset_closure rfl
  have hzero := (mem_closure_single_one_iff j (Finsupp.single i 1)).mp hmem i hij
  simp at hzero

/-- The extremal rays of the full orthant `⊤ : AddSubmonoid (Fin p →₀ ℕ)` are the `p` coordinate
axes `AddSubmonoid.closure {Finsupp.single i 1}`. -/
theorem extremalRays_top (p : ℕ) :
    extremalRays (⊤ : AddSubmonoid (Fin p →₀ ℕ)) =
      Finset.univ.map ⟨fun i : Fin p ↦ AddSubmonoid.closure {Finsupp.single i 1},
        closure_single_one_injective p⟩ := by
  ext τ; simp [isExtremalRay_top_iff, eq_comm]

/-- The full orthant `⊤ : AddSubmonoid (Fin p →₀ ℕ)` has exactly `p` extremal rays. -/
@[simp]
theorem card_extremalRays_top (p : ℕ) :
    (extremalRays (⊤ : AddSubmonoid (Fin p →₀ ℕ))).card = p := by
  rw [extremalRays_top, Finset.card_map, Finset.card_fin]

/-- The `i`-th coordinate axis `ℕ e_i` inside `Fin 2 →₀ ℕ`. -/
noncomputable def coordRay2 (i : Fin 2) : AddSubmonoid (Fin 2 →₀ ℕ) :=
  AddSubmonoid.closure {Finsupp.single i 1}

/-- Explicit unfolding of `coordRay2`. -/
theorem coordRay2_def (i : Fin 2) : coordRay2 i = AddSubmonoid.closure {Finsupp.single i 1} := rfl

/-- Each coordinate axis `coordRay2 i` is an extremal ray of `⊤ : AddSubmonoid (Fin 2 →₀ ℕ)`. -/
theorem isExtremalRay_coordRay2 (i : Fin 2) :
    IsExtremalRay (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) (coordRay2 i) :=
  isExtremalRay_top_iff.mpr ⟨i, rfl⟩

/-- The two coordinate axes `coordRay2 0` and `coordRay2 1` of `Fin 2 →₀ ℕ` are distinct. -/
theorem coordRay2_zero_ne_one : coordRay2 0 ≠ coordRay2 1 := fun h ↦ by
  have h01 : (0 : Fin 2) = 1 := closure_single_one_injective 2 h
  omega

/-- The extremal rays of `⊤ : AddSubmonoid (Fin 2 →₀ ℕ)` are `{coordRay2 0, coordRay2 1}`. -/
theorem extremalRays_top_two :
    extremalRays (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) =
      Finset.cons (coordRay2 0) {coordRay2 1}
        (Finset.notMem_singleton.mpr coordRay2_zero_ne_one) := by
  rw [extremalRays_top]
  ext τ; simp [Fin.exists_fin_two, coordRay2_def, eq_comm]

/-- The primitive generator of `coordRay2 0` is `vec2 1 0`. -/
@[simp]
theorem rayGen_coordRay2_zero (h : IsExtremalRay ⊤ (coordRay2 0)) : rayGen h = vec2 1 0 := by
  have heq : vec2 1 0 = Finsupp.single 0 1 := by simp [vec2_def]
  rw [heq]
  exact h.existsUnique_primitive.unique h.existsUnique_primitive.choose_spec.1
    ⟨isPrimitiveInCone_top_single_one 0, rfl⟩

/-- The primitive generator of `coordRay2 1` is `vec2 0 1`. -/
@[simp]
theorem rayGen_coordRay2_one (h : IsExtremalRay ⊤ (coordRay2 1)) : rayGen h = vec2 0 1 := by
  have heq : vec2 0 1 = Finsupp.single 1 1 := by simp [vec2_def]
  rw [heq]
  exact h.existsUnique_primitive.unique h.existsUnique_primitive.choose_spec.1
    ⟨isPrimitiveInCone_top_single_one 1, rfl⟩

end AffineIntegerCones

/-! ### Cone semigroups, gaps, genus, minimal generating sets, and atom erasure -/

section ConeSemigroupsAndMsg

variable {p : ℕ}

/-- An additive submonoid `S ⊆ Fin p →₀ ℕ` is a *`C`-semigroup* relative to an additive submonoid
`C ⊆ Fin p →₀ ℕ` if `S ≤ C` and the complement `(C : Set (Fin p →₀ ℕ)) \ S` is finite. -/
def IsConeSemigroup (C S : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  S ≤ C ∧ ((C : Set (Fin p →₀ ℕ)) \ S).Finite

/-- Explicit unfolding of `IsConeSemigroup`. -/
theorem isConeSemigroup_def (C S : AddSubmonoid (Fin p →₀ ℕ)) :
    IsConeSemigroup C S ↔ S ≤ C ∧ ((C : Set (Fin p →₀ ℕ)) \ S).Finite := Iff.rfl

/-- Every `C`-semigroup `S` is contained in `C`. -/
theorem IsConeSemigroup.le {C S : AddSubmonoid (Fin p →₀ ℕ)} (hS : IsConeSemigroup C S) : S ≤ C :=
  hS.1

/-- Every additive submonoid `C ⊆ Fin p →₀ ℕ` is a `C`-semigroup relative to itself. -/
@[simp]
theorem isConeSemigroup_self (C : AddSubmonoid (Fin p →₀ ℕ)) : IsConeSemigroup C C :=
  ⟨le_rfl, by simp⟩

/-- The *gap set* `H_C(S) = C \ S` of `S` inside `C`. -/
noncomputable def gaps (C S : AddSubmonoid (Fin p →₀ ℕ)) : Set (Fin p →₀ ℕ) :=
  (C : Set (Fin p →₀ ℕ)) \ S

/-- Explicit unfolding of `gaps`. -/
theorem gaps_def (C S : AddSubmonoid (Fin p →₀ ℕ)) : gaps C S = (C : Set (Fin p →₀ ℕ)) \ S := rfl

@[simp]
theorem mem_gaps {C S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ} :
    x ∈ gaps C S ↔ x ∈ C ∧ x ∉ S := Iff.rfl

/-- Zero is never a gap of `S` in `C`. -/
theorem zero_notMem_gaps (C S : AddSubmonoid (Fin p →₀ ℕ)) : (0 : Fin p →₀ ℕ) ∉ gaps C S :=
  fun h ↦ h.2 S.zero_mem

@[simp]
theorem gaps_self (C : AddSubmonoid (Fin p →₀ ℕ)) : gaps C C = ∅ := by simp [gaps_def]

/-- The gap set `gaps C S` of any `C`-semigroup `S` is finite. -/
theorem IsConeSemigroup.finite_gaps {C S : AddSubmonoid (Fin p →₀ ℕ)} (hS : IsConeSemigroup C S) :
    (gaps C S).Finite := hS.2

/-- For a submonoid `S ≤ C`, the gap set `gaps C S` is empty if and only if `S = C`. -/
theorem gaps_eq_empty_iff {C S : AddSubmonoid (Fin p →₀ ℕ)} (hSC : S ≤ C) :
    gaps C S = ∅ ↔ S = C := by
  rw [gaps_def, Set.sdiff_eq_empty, SetLike.coe_subset_coe]
  exact ⟨fun h ↦ le_antisymm hSC h, fun h ↦ h.ge⟩

/-- The *genus* `g_C(S) = #(C \ S)` of `S` inside `C`. -/
noncomputable def genus (C S : AddSubmonoid (Fin p →₀ ℕ)) : ℕ :=
  (gaps C S).ncard

/-- Explicit unfolding of `genus` as `(gaps C S).ncard`. -/
theorem genus_def (C S : AddSubmonoid (Fin p →₀ ℕ)) : genus C S = (gaps C S).ncard := rfl

@[simp]
theorem genus_self (C : AddSubmonoid (Fin p →₀ ℕ)) : genus C C = 0 := by simp [genus_def]

/-- A `C`-semigroup `S` has genus `0` if and only if `S = C`. -/
theorem genus_eq_zero_iff {C S : AddSubmonoid (Fin p →₀ ℕ)} (hS : IsConeSemigroup C S) :
    genus C S = 0 ↔ S = C := by
  rw [genus_def, Set.ncard_eq_zero hS.finite_gaps, gaps_eq_empty_iff hS.le]

/-- The *minimal system of generators* `msg S` of an additive submonoid `S ⊆ Fin p →₀ ℕ`,
consisting of all nonzero elements of `S` admitting no nontrivial sum decomposition in `S`. -/
def msg (S : AddSubmonoid (Fin p →₀ ℕ)) : Set (Fin p →₀ ℕ) :=
  {x | x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ S, ∀ z ∈ S, x = y + z → y = 0 ∨ z = 0}

/-- Explicit unfolding of `msg`. -/
theorem msg_def (S : AddSubmonoid (Fin p →₀ ℕ)) :
    msg S = {x | x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ S, ∀ z ∈ S, x = y + z → y = 0 ∨ z = 0} := rfl

@[simp]
theorem mem_msg {S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ} :
    x ∈ msg S ↔ x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ S, ∀ z ∈ S, x = y + z → y = 0 ∨ z = 0 := Iff.rfl

/-- Every minimal generator of `S` belongs to `S`. -/
theorem msg_subset (S : AddSubmonoid (Fin p →₀ ℕ)) : msg S ⊆ S := fun _ hx ↦ hx.1

/-- Zero is never a minimal generator of `S`. -/
theorem zero_notMem_msg (S : AddSubmonoid (Fin p →₀ ℕ)) : (0 : Fin p →₀ ℕ) ∉ msg S :=
  fun h ↦ h.2.1 rfl

/-- The *embedding dimension* `e(S) = #msg(S)` of an additive submonoid `S ⊆ Fin p →₀ ℕ`. -/
noncomputable def embeddingDim (S : AddSubmonoid (Fin p →₀ ℕ)) : ℕ :=
  (msg S).ncard

/-- Explicit unfolding of `embeddingDim` as `(msg S).ncard`. -/
theorem embeddingDim_def (S : AddSubmonoid (Fin p →₀ ℕ)) : embeddingDim S = (msg S).ncard := rfl

/-- Every additive submonoid `S ⊆ Fin p →₀ ℕ` is generated by `msg S`. -/
@[simp]
theorem closure_msg (S : AddSubmonoid (Fin p →₀ ℕ)) : AddSubmonoid.closure (msg S) = S := by
  apply le_antisymm (AddSubmonoid.closure_le.mpr (msg_subset S))
  suffices ∀ n : ℕ, ∀ x : Fin p →₀ ℕ, x.degree = n → x ∈ S → x ∈ AddSubmonoid.closure (msg S) from
    fun x hx ↦ this x.degree x rfl hx
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hdeg hxS
    by_cases hx0 : x = 0
    · subst hx0; exact zero_mem _
    · by_cases hx_msg : x ∈ msg S
      · exact AddSubmonoid.subset_closure hx_msg
      · have hnot : ¬ ∀ y ∈ S, ∀ z ∈ S, x = y + z → y = 0 ∨ z = 0 :=
          fun h ↦ hx_msg ⟨hxS, hx0, h⟩
        push Not at hnot
        obtain ⟨y, hyS, z, hzS, rfl, hy0, hz0⟩ := hnot
        have hy_pos : 0 < y.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff y).mp hy0)
        have hz_pos : 0 < z.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff z).mp hz0)
        have hsum_deg : y.degree + z.degree = n := by simpa using hdeg
        exact add_mem (ih y.degree (by omega) y rfl hyS) (ih z.degree (by omega) z rfl hzS)

/-- Every generating subset `G` of `S ⊆ Fin p →₀ ℕ` contains `msg S`. -/
theorem msg_subset_of_closure_eq {S : AddSubmonoid (Fin p →₀ ℕ)} {G : Set (Fin p →₀ ℕ)}
    (hG : AddSubmonoid.closure G = S) : msg S ⊆ G := by
  intro x hx
  have hxG : x ∈ AddSubmonoid.closure G := hG.symm ▸ hx.1
  revert hx
  induction hxG using AddSubmonoid.closure_induction with
  | mem _ hg => exact fun _ ↦ hg
  | zero => exact fun h0 ↦ (zero_notMem_msg S h0).elim
  | add y z hy hz ihy ihz =>
    intro hsum
    rcases hsum.2.2 y (hG ▸ hy) z (hG ▸ hz) rfl with rfl | rfl
    · rw [zero_add] at hsum ⊢; exact ihz hsum
    · rw [add_zero] at hsum ⊢; exact ihy hsum

/-- An additive submonoid `S ⊆ Fin p →₀ ℕ` is finitely generated if and only if `msg S` is
finite. -/
theorem fg_iff_finite_msg {S : AddSubmonoid (Fin p →₀ ℕ)} : S.FG ↔ (msg S).Finite := by
  rw [AddSubmonoid.fg_iff]
  exact ⟨fun ⟨_, hG, hfin⟩ ↦ hfin.subset (msg_subset_of_closure_eq hG),
    fun hfin ↦ ⟨msg S, closure_msg S, hfin⟩⟩

/-- A finitely generated submonoid `S ⊆ Fin p →₀ ℕ` has positive embedding dimension if and only if
`S ≠ ⊥`. -/
theorem embeddingDim_pos_iff {S : AddSubmonoid (Fin p →₀ ℕ)} (hS : S.FG) :
    0 < embeddingDim S ↔ S ≠ ⊥ := by
  rw [embeddingDim_def, Set.ncard_pos (fg_iff_finite_msg.mp hS)]
  refine ⟨fun ⟨x, hx⟩ hbot ↦ hx.2.1 (AddSubmonoid.mem_bot.mp (hbot ▸ hx.1)), fun hne ↦ ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hne (by rw [← closure_msg S, hemp, AddSubmonoid.closure_empty])

/-- Every `C`-semigroup inside a finitely generated submonoid `C ⊆ Fin p →₀ ℕ` is itself finitely
generated. -/
theorem IsConeSemigroup.fg {C S : AddSubmonoid (Fin p →₀ ℕ)} (hC : C.FG)
    (hS : IsConeSemigroup C S) : S.FG := by
  classical
  rw [fg_iff_finite_msg]
  obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.mp hC
  let H : Finset (Fin p →₀ ℕ) := hS.finite_gaps.toFinset
  let D : ℕ := H.sup Finsupp.degree
  let M : ℕ := max 1 (G.sup Finsupp.degree)
  have hmemS_of_gt : ∀ c ∈ C, D < c.degree → c ∈ S := fun c hcC hdeg ↦ by
    by_contra hcS
    exact (not_le_of_gt hdeg)
      (Finset.le_sup (f := Finsupp.degree) (hS.finite_gaps.mem_toFinset.mpr ⟨hcC, hcS⟩))
  let P : (Fin p →₀ ℕ) → Prop := fun x ↦
    x ∈ C ∧ (D < x.degree → ∃ u ∈ C, ∃ v ∈ C, x = u + v ∧ D < u.degree ∧ u.degree ≤ D + M)
  have hstep : ∀ g ∈ G, ∀ x, P x → P (x + g) := by
    intro g hg x ⟨hxC, hxsplit⟩
    have hgC : g ∈ C := hG ▸ AddSubmonoid.subset_closure (Finset.mem_coe.mpr hg)
    have hg_deg : g.degree ≤ M :=
      le_trans (Finset.le_sup (f := Finsupp.degree) hg) (le_max_right _ _)
    refine ⟨C.add_mem hxC hgC, fun hdeg ↦ ?_⟩
    by_cases hxD : D < x.degree
    · obtain ⟨u, huC, v, hvC, rfl, hu1, hu2⟩ := hxsplit hxD
      exact ⟨u, huC, v + g, C.add_mem hvC hgC, add_assoc u v g, hu1, hu2⟩
    · refine ⟨x + g, C.add_mem hxC hgC, 0, C.zero_mem, (add_zero _).symm, hdeg, ?_⟩
      rw [map_add]; omega
  have hclosure : ∀ y ∈ AddSubmonoid.closure (G : Set (Fin p →₀ ℕ)), ∀ x, P x → P (x + y) := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem g hg => exact hstep g hg
    | zero => intro x hx; simpa using hx
    | add y₁ _ _ _ ih₁ ih₂ => intro x hx; rw [← add_assoc]; exact ih₂ (x + y₁) (ih₁ x hx)
  refine (Finsupp.finite_of_degree_le (σ := Fin p) (2 * D + M)).subset fun s hs ↦ ?_
  change s.degree ≤ 2 * D + M
  by_contra! hgt
  have hPs : P s := by
    simpa using hclosure s (hG.symm ▸ hS.le hs.1) 0 ⟨C.zero_mem, fun h ↦ by simp at h⟩
  have hsD : D < s.degree := by have : 1 ≤ M := le_max_left _ _; omega
  obtain ⟨u, huC, v, hvC, hsuv, hu_gt, hu_le⟩ := hPs.2 hsD
  have hv_gt : D < v.degree := by have : s.degree = u.degree + v.degree := by rw [hsuv, map_add]
                                  omega
  rcases hs.2.2 u (hmemS_of_gt u huC hu_gt) v (hmemS_of_gt v hvC hv_gt) hsuv with rfl | rfl
  · simp at hu_gt
  · simp at hv_gt

/-- Every `C`-semigroup inside a finitely generated submonoid `C ⊆ Fin p →₀ ℕ` is an affine
additive monoid. -/
theorem IsConeSemigroup.isAffineAddMonoid {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hC : C.FG) (hS : IsConeSemigroup C S) : IsAffineAddMonoid S := by
  let _ : AddMonoid.FG S := hS.fg hC
  let _ : HasUniqueDiv (Fin p →₀ ℕ) :=
    Function.Injective.hasUniqueDiv (orthantToInt p) (orthantToInt_injective p)
  let _ : HasUniqueDiv S := Function.Injective.hasUniqueDiv S.subtype S.subtype_injective
  infer_instance

/-- For any finitely generated additive submonoid `S ⊆ Fin p →₀ ℕ`, the minimal system of
generators `msg S` coincides with the ambient image of the Hilbert basis of `S`. -/
theorem msg_eq_image_hilbertBasis (S : AddSubmonoid (Fin p →₀ ℕ)) [AddMonoid.FG S] :
    msg S = Subtype.val '' (AffineAddMonoid.hilbertBasis S : Set S) := by
  ext x
  simp only [mem_msg, Set.mem_image, Finset.mem_coe, AffineAddMonoid.mem_hilbertBasis_iff,
    addIrreducible_iff, isAddUnit_iff_eq_zero, Subtype.exists, Subtype.forall, Subtype.ext_iff,
    AddSubmonoid.coe_add, AddSubmonoid.coe_zero]
  exact ⟨fun ⟨hxS, hx0, hsum⟩ ↦ ⟨x, hxS, ⟨hx0, fun y hy z hz h ↦ hsum y hy z hz h⟩, rfl⟩,
    fun ⟨_, hxS, ⟨hx0, hsum⟩, rfl⟩ ↦ ⟨hxS, hx0, fun y hy z hz h ↦ hsum y hy z hz h⟩⟩

/-- The *generator-erased submonoid* `S \ {x}` obtained by removing a minimal generator
`x ∈ msg S` from `S`. -/
noncomputable def eraseGenerator (S : AddSubmonoid (Fin p →₀ ℕ)) {x : Fin p →₀ ℕ}
    (hx : x ∈ msg S) : AddSubmonoid (Fin p →₀ ℕ) where
  carrier := (S : Set (Fin p →₀ ℕ)) \ {x}
  zero_mem' := ⟨S.zero_mem, fun h0 ↦ hx.2.1 (Set.mem_singleton_iff.mp h0).symm⟩
  add_mem' {y z} hy hz := ⟨S.add_mem hy.1 hz.1, fun hsum ↦ by
    rw [Set.mem_singleton_iff] at hsum
    rcases hx.2.2 y hy.1 z hz.1 hsum.symm with rfl | rfl
    · exact hz.2 (by simpa using hsum)
    · exact hy.2 (by simpa using hsum)⟩

/-- Explicit carrier description of `eraseGenerator`. -/
theorem eraseGenerator_def (S : AddSubmonoid (Fin p →₀ ℕ)) {x : Fin p →₀ ℕ} (hx : x ∈ msg S) :
    (eraseGenerator S hx : Set (Fin p →₀ ℕ)) = (S : Set (Fin p →₀ ℕ)) \ {x} := rfl

@[simp]
theorem mem_eraseGenerator {S : AddSubmonoid (Fin p →₀ ℕ)} {x y : Fin p →₀ ℕ} (hx : x ∈ msg S) :
    y ∈ eraseGenerator S hx ↔ y ∈ S ∧ y ≠ x := Iff.rfl

/-- Removing an atom `x ∈ msg S` produces a submonoid contained in `S`. -/
theorem eraseGenerator_le {S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ} (hx : x ∈ msg S) :
    eraseGenerator S hx ≤ S := fun _ hy ↦ hy.1

/-- For `S ≤ C` and `x ∈ msg S`, erasing `x` adjoins `x` to the gap set of `S` in `C`. -/
theorem gaps_eraseGenerator {C S : AddSubmonoid (Fin p →₀ ℕ)} (hSC : S ≤ C) {x : Fin p →₀ ℕ}
    (hx : x ∈ msg S) : gaps C (eraseGenerator S hx) = insert x (gaps C S) := by
  ext y
  simp only [mem_gaps, mem_eraseGenerator, Set.mem_insert_iff]
  by_cases hyx : y = x
  · subst hyx; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hSC hx.1, fun h ↦ h.2 rfl⟩⟩
  · simp [hyx]

/-- Erasing a minimal generator `x ∈ msg S` of a `C`-semigroup `S` yields another `C`-semigroup. -/
theorem IsConeSemigroup.eraseGenerator {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsConeSemigroup C S) {x : Fin p →₀ ℕ} (hx : x ∈ msg S) :
    IsConeSemigroup C (ConeSemigroup.eraseGenerator S hx) := by
  refine ⟨(eraseGenerator_le hx).trans hS.le, ?_⟩
  change (gaps C (ConeSemigroup.eraseGenerator S hx)).Finite
  rw [gaps_eraseGenerator hS.le hx]
  exact hS.finite_gaps.insert x

/-- Erasing a minimal generator `x ∈ msg S` increases the genus of a `C`-semigroup by `1`. -/
theorem genus_eraseGenerator {C S : AddSubmonoid (Fin p →₀ ℕ)} (hS : IsConeSemigroup C S)
    {x : Fin p →₀ ℕ} (hx : x ∈ msg S) : genus C (eraseGenerator S hx) = genus C S + 1 := by
  rw [genus_def, gaps_eraseGenerator hS.le hx,
    Set.ncard_insert_of_notMem (fun h : x ∈ gaps C S ↦ h.2 hx.1) hS.finite_gaps, ← genus_def]

/-- Every remaining minimal generator of `S` stays a minimal generator of `eraseGenerator S hx`. -/
theorem msg_diff_subset_msg_eraseGenerator {S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ}
    (hx : x ∈ msg S) : msg S \ {x} ⊆ msg (eraseGenerator S hx) :=
  fun _ ⟨hw, hwx⟩ ↦ ⟨⟨hw.1, hwx⟩, hw.2.1, fun y hy z hz hsum ↦ hw.2.2 y hy.1 z hz.1 hsum⟩

end ConeSemigroupsAndMsg

/-! ### Cone order, order-ideal boxes, special gaps, irreducibility, saturated and Arf semigroups -/

section BoxesSpecialGapsAndIrreducibility

variable {p : ℕ}

/-- The *cone-induced partial order* `x ≤_C y` on `Fin p →₀ ℕ`, defined by `∃ z ∈ C, x + z = y`. -/
def coneLe (C : AddSubmonoid (Fin p →₀ ℕ)) (x y : Fin p →₀ ℕ) : Prop :=
  ∃ z ∈ C, x + z = y

/-- Explicit unfolding of `coneLe`. -/
theorem coneLe_def (C : AddSubmonoid (Fin p →₀ ℕ)) (x y : Fin p →₀ ℕ) :
    coneLe C x y ↔ ∃ z ∈ C, x + z = y := Iff.rfl

@[simp]
theorem coneLe_refl (C : AddSubmonoid (Fin p →₀ ℕ)) (x : Fin p →₀ ℕ) : coneLe C x x :=
  ⟨0, C.zero_mem, add_zero x⟩

/-- Transitivity of the cone-induced relation `coneLe C`. -/
theorem coneLe_trans {C : AddSubmonoid (Fin p →₀ ℕ)} {x y z : Fin p →₀ ℕ}
    (hxy : coneLe C x y) (hyz : coneLe C y z) : coneLe C x z := by
  obtain ⟨u, hu, rfl⟩ := hxy; obtain ⟨v, hv, rfl⟩ := hyz
  exact ⟨u + v, C.add_mem hu hv, (add_assoc x u v).symm⟩

/-- The cone-induced relation `coneLe C` refines the componentwise order `≤` on `Fin p →₀ ℕ`. -/
theorem coneLe_imp_le {C : AddSubmonoid (Fin p →₀ ℕ)} {x y : Fin p →₀ ℕ} (h : coneLe C x y) :
    x ≤ y := by
  obtain ⟨z, -, rfl⟩ := h; exact fun i ↦ Nat.le_add_right (x i) (z i)

/-- Antisymmetry of the cone-induced partial order `coneLe C`. -/
theorem coneLe_antisymm {C : AddSubmonoid (Fin p →₀ ℕ)} {x y : Fin p →₀ ℕ}
    (hxy : coneLe C x y) (hyx : coneLe C y x) : x = y :=
  le_antisymm (coneLe_imp_le hxy) (coneLe_imp_le hyx)

/-- Every element of `C` is above `0` under `coneLe C`. -/
theorem zero_coneLe {C : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ} (hx : x ∈ C) :
    coneLe C 0 x := ⟨x, hx, zero_add x⟩

@[simp]
theorem zero_coneLe_iff {C : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ} :
    coneLe C 0 x ↔ x ∈ C :=
  ⟨fun ⟨_, hz, hzx⟩ ↦ by simpa [hzx.symm] using hz, zero_coneLe⟩

/-- On the full orthant `⊤`, `coneLe ⊤` coincides with the componentwise order `≤`. -/
@[simp]
theorem coneLe_top_iff {x y : Fin p →₀ ℕ} : coneLe ⊤ x y ↔ x ≤ y :=
  ⟨coneLe_imp_le, fun hxy ↦ ⟨y - x, trivial, Finsupp.ext fun i ↦ Nat.add_sub_of_le (hxy i)⟩⟩

/-- The *order-ideal box* `B_C(f) = {x ∈ C | x ≤_C f}` below `f` inside `C`. -/
def coneBox (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) : Set (Fin p →₀ ℕ) :=
  {x | x ∈ C ∧ coneLe C x f}

/-- Explicit unfolding of `coneBox`. -/
theorem coneBox_def (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) :
    coneBox C f = {x | x ∈ C ∧ coneLe C x f} := rfl

@[simp]
theorem mem_coneBox {C : AddSubmonoid (Fin p →₀ ℕ)} {f x : Fin p →₀ ℕ} :
    x ∈ coneBox C f ↔ x ∈ C ∧ coneLe C x f := Iff.rfl

/-- Zero belongs to `coneBox C f` for every `f ∈ C`. -/
theorem zero_mem_coneBox {C : AddSubmonoid (Fin p →₀ ℕ)} {f : Fin p →₀ ℕ} (hf : f ∈ C) :
    (0 : Fin p →₀ ℕ) ∈ coneBox C f := ⟨C.zero_mem, zero_coneLe hf⟩

/-- Every `f ∈ C` belongs to its own box `coneBox C f`. -/
theorem self_mem_coneBox {C : AddSubmonoid (Fin p →₀ ℕ)} {f : Fin p →₀ ℕ} (hf : f ∈ C) :
    f ∈ coneBox C f := ⟨hf, coneLe_refl C f⟩

/-- For `x ∈ coneBox C f`, componentwise subtraction `f - x` satisfies `x + (f - x) = f`. -/
theorem add_sub_of_mem_coneBox {C : AddSubmonoid (Fin p →₀ ℕ)} {f x : Fin p →₀ ℕ}
    (hx : x ∈ coneBox C f) : x + (f - x) = f :=
  Finsupp.ext fun i ↦ Nat.add_sub_of_le (coneLe_imp_le hx.2 i)

/-- The involution `x ↦ f - x` preserves `coneBox C f`. -/
theorem sub_mem_coneBox {C : AddSubmonoid (Fin p →₀ ℕ)} {f x : Fin p →₀ ℕ}
    (hx : x ∈ coneBox C f) : f - x ∈ coneBox C f := by
  obtain ⟨z, hzC, hxz⟩ := hx.2
  have hfx : f - x = z := Finsupp.ext fun i ↦ by
    have hi : x i + z i = f i := congrArg (fun v : Fin p →₀ ℕ ↦ v i) hxz
    simp only [Finsupp.tsub_apply]; omega
  exact hfx ▸ ⟨hzC, x, hx.1, by rw [add_comm, hxz]⟩

/-- Every order-ideal box `coneBox C f` is finite. -/
theorem finite_coneBox (C : AddSubmonoid (Fin p →₀ ℕ)) (f : Fin p →₀ ℕ) : (coneBox C f).Finite :=
  (Finsupp.finite_of_degree_le (σ := Fin p) f.degree).subset fun x hx ↦ by
    obtain ⟨z, -, rfl⟩ := hx.2
    change x.degree ≤ (x + z).degree; rw [map_add]; exact Nat.le_add_right _ _

/-- On the full orthant `⊤`, `coneBox ⊤ f` coincides with `Set.Iic f`. -/
theorem coneBox_top_eq_Iic (f : Fin p →₀ ℕ) : coneBox ⊤ f = Set.Iic f := by
  ext x; simp [Set.mem_Iic]

/-- The order-ideal box `coneBox ⊤ f` in `Fin p →₀ ℕ` has cardinality `∏ i : Fin p, (f i + 1)`. -/
theorem ncard_coneBox_top (f : Fin p →₀ ℕ) : (coneBox ⊤ f).ncard = ∏ i : Fin p, (f i + 1) := by
  classical
  let B : Finset (Fin p →₀ ℕ) :=
    (Fintype.piFinset fun i : Fin p ↦ Finset.range (f i + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding
  have hB : (B : Set (Fin p →₀ ℕ)) = coneBox ⊤ f := by
    ext x
    simp only [B, Finset.mem_coe, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
      Function.Embedding.coeFn_mk, coneBox_top_eq_Iic, Set.mem_Iic, Finsupp.le_def, Nat.lt_succ_iff]
    exact ⟨fun ⟨g, hg, hgx⟩ i ↦ hgx ▸ by simpa using hg i,
      fun hx ↦ ⟨Finsupp.equivFunOnFinite x, hx, by simp⟩⟩
  rw [← hB, Set.ncard_coe_finset, Finset.card_map, Fintype.card_piFinset]; simp

/-- For every `C`-semigroup `S` and every gap `f ∈ gaps C S`, the genus `genus C S` is bounded
below by `⌈#(coneBox C f) / 2⌉`, i.e., `((coneBox C f).ncard + 1) / 2 ≤ genus C S`. -/
theorem ceil_half_coneBox_le_genus {C S : AddSubmonoid (Fin p →₀ ℕ)} (hS : IsConeSemigroup C S)
    {f : Fin p →₀ ℕ} (hf : f ∈ gaps C S) : ((coneBox C f).ncard + 1) / 2 ≤ genus C S := by
  have hfin : (coneBox C f).Finite := finite_coneBox C f
  have hpart : (coneBox C f ∩ S).ncard + (coneBox C f \ S).ncard = (coneBox C f).ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard (coneBox C f) (S : Set (Fin p →₀ ℕ)) hfin
  have hmaps : Set.MapsTo (fun x ↦ f - x) (coneBox C f ∩ S) (coneBox C f \ S) :=
    fun _ ⟨hxB, hxS⟩ ↦ ⟨sub_mem_coneBox hxB, fun hsubS ↦
      hf.2 (add_sub_of_mem_coneBox hxB ▸ S.add_mem hxS hsubS)⟩
  have hinj : Set.InjOn (fun x ↦ f - x) (coneBox C f ∩ S) := fun x ⟨hxB, _⟩ y ⟨hyB, _⟩ hxy ↦
    Finsupp.ext fun i ↦ by
      have hi : f i - x i = f i - y i := by
        simpa [Finsupp.tsub_apply] using congrArg (fun v : Fin p →₀ ℕ ↦ v i) hxy
      have := coneLe_imp_le hxB.2 i; have := coneLe_imp_le hyB.2 i; omega
  have hle_diff : (coneBox C f ∩ S).ncard ≤ (coneBox C f \ S).ncard :=
    Set.ncard_le_ncard_of_injOn (fun x ↦ f - x) hmaps hinj hfin.sdiff
  have hle_genus : (coneBox C f \ S).ncard ≤ genus C S :=
    genus_def C S ▸ Set.ncard_le_ncard (fun _ ⟨hxB, hxS⟩ ↦ ⟨hxB.1, hxS⟩) hS.finite_gaps
  omega

/-- The set `SG_C(S)` of *special gaps* of `S` in `C`: gaps `x ∈ C \ S` satisfying `2 • x ∈ S` and
`x + s ∈ S` for every nonzero `s ∈ S`. -/
def specialGaps (C S : AddSubmonoid (Fin p →₀ ℕ)) : Set (Fin p →₀ ℕ) :=
  {x | x ∈ gaps C S ∧ 2 • x ∈ S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S}

/-- Explicit unfolding of `specialGaps`. -/
theorem specialGaps_def (C S : AddSubmonoid (Fin p →₀ ℕ)) :
    specialGaps C S = {x | x ∈ gaps C S ∧ 2 • x ∈ S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S} := rfl

@[simp]
theorem mem_specialGaps {C S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ} :
    x ∈ specialGaps C S ↔ x ∈ gaps C S ∧ 2 • x ∈ S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S := Iff.rfl

/-- Every special gap of `S` in `C` is a gap of `S` in `C`. -/
theorem specialGaps_subset_gaps (C S : AddSubmonoid (Fin p →₀ ℕ)) : specialGaps C S ⊆ gaps C S :=
  fun _ hx ↦ hx.1

/-- For any `C`-semigroup `S`, the set `specialGaps C S` of special gaps is finite. -/
theorem IsConeSemigroup.finite_specialGaps {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsConeSemigroup C S) : (specialGaps C S).Finite :=
  hS.finite_gaps.subset (specialGaps_subset_gaps C S)

/-- Adjoining a special gap `x ∈ specialGaps C S` to `S` yields an additive submonoid `S ∪ {x}`. -/
noncomputable def adjoinSpecialGap {C S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ}
    (hx : x ∈ specialGaps C S) : AddSubmonoid (Fin p →₀ ℕ) where
  carrier := insert x (S : Set (Fin p →₀ ℕ))
  zero_mem' := Or.inr S.zero_mem
  add_mem' {a b} ha hb := by
    rcases ha with hax | haS <;> rcases hb with hbx | hbS
    · exact Or.inr (by rw [hax, hbx, ← two_nsmul]; exact hx.2.1)
    · by_cases hb0 : b = 0; · subst hb0; simp [hax]
      · exact Or.inr (by rw [hax]; exact hx.2.2 b hbS hb0)
    · by_cases ha0 : a = 0; · subst ha0; simp [hbx]
      · exact Or.inr (by rw [hbx, add_comm]; exact hx.2.2 a haS ha0)
    · exact Or.inr (S.add_mem haS hbS)

/-- Explicit carrier description of `adjoinSpecialGap`. -/
theorem adjoinSpecialGap_def {C S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ}
    (hx : x ∈ specialGaps C S) :
    (adjoinSpecialGap hx : Set (Fin p →₀ ℕ)) = insert x (S : Set (Fin p →₀ ℕ)) := rfl

@[simp]
theorem mem_adjoinSpecialGap {C S : AddSubmonoid (Fin p →₀ ℕ)} {x y : Fin p →₀ ℕ}
    (hx : x ∈ specialGaps C S) : y ∈ adjoinSpecialGap hx ↔ y = x ∨ y ∈ S := Iff.rfl

/-- Adjoining a special gap `x ∈ specialGaps C S` strictly enlarges `S`. -/
theorem lt_adjoinSpecialGap {C S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ}
    (hx : x ∈ specialGaps C S) : S < adjoinSpecialGap hx :=
  lt_of_le_not_ge (fun _ hy ↦ Or.inr hy) fun h ↦ hx.1.2 (h (Or.inl rfl))

/-- For `S ≤ C` and `x ∈ specialGaps C S`, `adjoinSpecialGap hx ≤ C`. -/
theorem adjoinSpecialGap_le_cone {C S : AddSubmonoid (Fin p →₀ ℕ)} (hSC : S ≤ C)
    {x : Fin p →₀ ℕ} (hx : x ∈ specialGaps C S) : adjoinSpecialGap hx ≤ C := by
  rintro y (rfl | hy); · exact hx.1.1
  · exact hSC hy

/-- Adjoining a special gap `x` removes `x` from `gaps C S`. -/
theorem gaps_adjoinSpecialGap {C S : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ}
    (hx : x ∈ specialGaps C S) : gaps C (adjoinSpecialGap hx) = gaps C S \ {x} := by
  ext y; simp only [mem_gaps, mem_adjoinSpecialGap, Set.mem_sdiff, Set.mem_singleton_iff]; tauto

/-- Adjoining a special gap `x ∈ specialGaps C S` to a `C`-semigroup `S` produces a
`C`-semigroup. -/
theorem IsConeSemigroup.adjoinSpecialGap {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsConeSemigroup C S) {x : Fin p →₀ ℕ} (hx : x ∈ specialGaps C S) :
    IsConeSemigroup C (ConeSemigroup.adjoinSpecialGap hx) := by
  refine ⟨adjoinSpecialGap_le_cone hS.le hx, ?_⟩
  change (gaps C (ConeSemigroup.adjoinSpecialGap hx)).Finite
  rw [gaps_adjoinSpecialGap]; exact hS.finite_gaps.sdiff

/-- Adjoining a special gap `x ∈ specialGaps C S` reduces the genus of a `C`-semigroup by `1`. -/
theorem genus_adjoinSpecialGap {C S : AddSubmonoid (Fin p →₀ ℕ)} (hS : IsConeSemigroup C S)
    {x : Fin p →₀ ℕ} (hx : x ∈ specialGaps C S) :
    genus C (adjoinSpecialGap hx) = genus C S - 1 := by
  have hins : insert x (gaps C S \ {x}) = gaps C S := by
    ext y; by_cases hy : y = x <;> simp [hy, hx.1]
  have hadd : genus C (adjoinSpecialGap hx) + 1 = genus C S := by
    rw [genus_def, genus_def, gaps_adjoinSpecialGap,
      ← Set.ncard_insert_of_notMem (a := x) (s := gaps C S \ {x}) (by simp) hS.finite_gaps.sdiff,
      hins]
  omega

/-- Conversely, if `x ∈ gaps C S` is a gap whose union `insert x S` is the carrier of an additive
submonoid `T`, then `x` is a special gap of `S` in `C`. -/
theorem mem_specialGaps_of_insert_submonoid {C S T : AddSubmonoid (Fin p →₀ ℕ)} {x : Fin p →₀ ℕ}
    (hx : x ∈ gaps C S) (hT : (T : Set (Fin p →₀ ℕ)) = insert x (S : Set (Fin p →₀ ℕ))) :
    x ∈ specialGaps C S := by
  have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_gaps C S (h0 ▸ hx)
  have hxT : x ∈ T := SetLike.mem_coe.mp (hT ▸ Set.mem_insert x _)
  refine ⟨hx, ?_, fun s hs hs0 ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp (hT ▸ SetLike.mem_coe.mpr (nsmul_mem hxT 2)) with h_eq | h_mem
    · exact (hx0 (add_left_cancel (a := x) (by simpa [two_nsmul] using h_eq))).elim
    · exact h_mem
  · have hsT : s ∈ T := SetLike.mem_coe.mp (hT ▸ Set.mem_insert_of_mem x hs)
    rcases Set.mem_insert_iff.mp (hT ▸ SetLike.mem_coe.mpr (T.add_mem hxT hsT)) with h_eq | h_mem
    · exact (hs0 (add_left_cancel (a := x) (show x + s = x + 0 by rw [add_zero]; exact h_eq))).elim
    · exact h_mem

/-- A proper `C`-semigroup `S < C` is *irreducible* in `C` if it cannot be written as the
intersection `T₁ ⊓ T₂` of two `C`-semigroups strictly containing `S`. -/
def IsIrreducibleConeSemigroup (C S : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  IsConeSemigroup C S ∧ S < C ∧
    ¬ ∃ T₁ T₂, IsConeSemigroup C T₁ ∧ IsConeSemigroup C T₂ ∧ S < T₁ ∧ S < T₂ ∧ S = T₁ ⊓ T₂

/-- Explicit unfolding of `IsIrreducibleConeSemigroup`. -/
theorem isIrreducibleConeSemigroup_def (C S : AddSubmonoid (Fin p →₀ ℕ)) :
    IsIrreducibleConeSemigroup C S ↔
      IsConeSemigroup C S ∧ S < C ∧
        ¬ ∃ T₁ T₂, IsConeSemigroup C T₁ ∧ IsConeSemigroup C T₂ ∧ S < T₁ ∧ S < T₂ ∧ S = T₁ ⊓ T₂ :=
  Iff.rfl

/-- Every additive submonoid `T` strictly between a `C`-semigroup `S` and `C` contains at least one
special gap `x ∈ specialGaps C S`. -/
theorem IsConeSemigroup.exists_specialGap_mem_of_lt {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsConeSemigroup C S) {T : AddSubmonoid (Fin p →₀ ℕ)} (hST : S < T) (hTC : T ≤ C) :
    ∃ x ∈ specialGaps C S, x ∈ T := by
  classical
  have hfin : ((T : Set (Fin p →₀ ℕ)) \ S).Finite :=
    hS.finite_gaps.subset (Set.sdiff_subset_sdiff_left hTC)
  have hne : hfin.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty, SetLike.coe_subset_coe] at hemp
    exact hST.not_ge hemp
  obtain ⟨x, hxF, hmax⟩ := Finset.exists_max_image hfin.toFinset Finsupp.degree hne
  obtain ⟨hxT, hxS⟩ : x ∈ T ∧ x ∉ S := by simpa using hxF
  have hx0 : x ≠ 0 := fun h0 ↦ hxS (h0 ▸ S.zero_mem)
  have hx_pos : 0 < x.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff x).mp hx0)
  refine ⟨x, ⟨⟨hTC hxT, hxS⟩, ?_, fun s hs hs0 ↦ ?_⟩, hxT⟩
  · by_contra h2S
    have hle := hmax (2 • x) (hfin.mem_toFinset.mpr ⟨nsmul_mem hxT 2, h2S⟩)
    rw [two_nsmul, map_add] at hle; omega
  · by_contra hxsS
    have hs_pos : 0 < s.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff s).mp hs0)
    have hle := hmax (x + s) (hfin.mem_toFinset.mpr ⟨T.add_mem hxT (hST.le hs), hxsS⟩)
    rw [map_add] at hle; omega

/-- A proper `C`-semigroup `S < C` is irreducible in `C` if and only if `S` has a unique special
gap (`(specialGaps C S).ncard = 1`). -/
theorem isIrreducibleConeSemigroup_iff_ncard_specialGaps_eq_one {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsConeSemigroup C S) (hSC : S < C) :
    IsIrreducibleConeSemigroup C S ↔ (specialGaps C S).ncard = 1 := by
  obtain ⟨x₀, hx₀, -⟩ := hS.exists_specialGap_mem_of_lt hSC le_rfl
  constructor
  · intro hirr
    by_contra hne1
    obtain ⟨x₁, hx₁, hx10⟩ : ∃ x₁ ∈ specialGaps C S, x₁ ≠ x₀ := by
      by_contra! hall
      have hsing : specialGaps C S = {x₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, hall⟩
      exact hne1 (hsing ▸ Set.ncard_singleton x₀)
    apply hirr.2.2
    refine ⟨adjoinSpecialGap hx₀, adjoinSpecialGap hx₁,
      hS.adjoinSpecialGap hx₀, hS.adjoinSpecialGap hx₁,
      lt_adjoinSpecialGap hx₀, lt_adjoinSpecialGap hx₁, ?_⟩
    ext y
    simp only [AddSubmonoid.mem_inf, mem_adjoinSpecialGap]
    refine ⟨fun hy ↦ ⟨Or.inr hy, Or.inr hy⟩, ?_⟩
    rintro ⟨rfl | hy, h₂ | hy⟩
    · exact (hx10 h₂.symm).elim
    · exact hy
    · exact hy
    · exact hy
  · intro hcard
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨hS, hSC, ?_⟩
    rintro ⟨T₁, T₂, hT₁, hT₂, hST₁, hST₂, hinf⟩
    obtain ⟨x₁, hx₁SG, hx₁T₁⟩ := hS.exists_specialGap_mem_of_lt hST₁ hT₁.le
    obtain ⟨x₂, hx₂SG, hx₂T₂⟩ := hS.exists_specialGap_mem_of_lt hST₂ hT₂.le
    have hx₁w : x₁ = w := Set.mem_singleton_iff.mp (hw ▸ hx₁SG)
    have hx₂w : x₂ = w := Set.mem_singleton_iff.mp (hw ▸ hx₂SG)
    exact hx₁SG.1.2 (hinf ▸ ⟨hx₁T₁, hx₁w.symm ▸ hx₂w ▸ hx₂T₂⟩)

/-- An additive submonoid `S ⊆ Fin p →₀ ℕ` is *Arf* relative to `C` if `S ≤ C` and for all
`x, y, z ∈ S` with `coneLe C z y`, `coneLe C y x`, and `u ∈ C` satisfying `z + u = y`, one has
`x + u ∈ S`. -/
def IsArfConeSemigroup (C S : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  S ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, coneLe C z y → coneLe C y x →
    ∀ u ∈ C, z + u = y → x + u ∈ S

/-- Explicit unfolding of `IsArfConeSemigroup`. -/
theorem isArfConeSemigroup_def (C S : AddSubmonoid (Fin p →₀ ℕ)) :
    IsArfConeSemigroup C S ↔
      S ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, coneLe C z y → coneLe C y x →
        ∀ u ∈ C, z + u = y → x + u ∈ S := Iff.rfl

/-- An additive submonoid `S ⊆ Fin p →₀ ℕ` is *saturated* relative to `C` if `S ≤ C` and whenever
`s ∈ S`, `s_0, ..., s_{r-1} ∈ S` satisfy `coneLe C s_i s`, and `z_0, ..., z_{r-1} ∈ ℤ` are integers
whose `ℤ`-linear combination `∑ i, z_i s_i` equals `t ∈ C` inside `Fin p → ℤ`, one has
`s + t ∈ S`. -/
def IsSaturatedConeSemigroup (C S : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  S ≤ C ∧ ∀ (r : ℕ) (s : Fin p →₀ ℕ), s ∈ S →
    ∀ (sSeq : Fin r → Fin p →₀ ℕ), (∀ i, sSeq i ∈ S ∧ coneLe C (sSeq i) s) →
    ∀ (z : Fin r → ℤ) (t : Fin p →₀ ℕ), t ∈ C →
      orthantToInt p t = ∑ i : Fin r, z i • orthantToInt p (sSeq i) → s + t ∈ S

/-- Explicit unfolding of `IsSaturatedConeSemigroup`. -/
theorem isSaturatedConeSemigroup_def (C S : AddSubmonoid (Fin p →₀ ℕ)) :
    IsSaturatedConeSemigroup C S ↔
      S ≤ C ∧ ∀ (r : ℕ) (s : Fin p →₀ ℕ), s ∈ S →
        ∀ (sSeq : Fin r → Fin p →₀ ℕ), (∀ i, sSeq i ∈ S ∧ coneLe C (sSeq i) s) →
        ∀ (z : Fin r → ℤ) (t : Fin p →₀ ℕ), t ∈ C →
          orthantToInt p t = ∑ i : Fin r, z i • orthantToInt p (sSeq i) → s + t ∈ S := Iff.rfl

/-- Every additive submonoid `S ≤ C` that is saturated relative to `C` is Arf relative to `C`. -/
theorem IsSaturatedConeSemigroup.isArfConeSemigroup {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsSaturatedConeSemigroup C S) : IsArfConeSemigroup C S := by
  refine ⟨hS.1, fun x hx y hy z hz hzy hyx u hu hzu ↦ ?_⟩
  refine hS.2 2 x hx ![y, z] (fun i ↦ ?_) ![1, -1] u hu ?_
  · fin_cases i
    · exact ⟨hy, hyx⟩
    · exact ⟨hz, coneLe_trans hzy hyx⟩
  · rw [Fin.sum_univ_two]
    have hmap : orthantToInt p z + orthantToInt p u = orthantToInt p y := by rw [← map_add, hzu]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
      neg_smul]
    ext i
    have hi := congrFun hmap i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
    omega

end BoxesSpecialGapsAndIrreducibility

end ConeSemigroup
