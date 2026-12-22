module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic

/-!
# Section Polyhedra, Upper Convexity, and Support-Function Witnesses

For a finite fan `Φ` of toric cones in an integral lattice `i : N →+ V`, every torus-invariant
Weil divisor `D : Φ.Ray →₀ ℤ` determines the convex section polyhedron
`Φ.sectionPolytope D = { φ ∈ V∨ : ∀ ρ, -D(ρ) ≤ φ(i(u_ρ)) }`. For a Cartier divisor coming from an
integral support function `ψ : SupportFunction Φ`,
`Φ.sectionPolytope (Φ.divisorOfSupportFunction ψ)` coincides with the set of linear functionals
bounding `ψ` from above on `Φ.support`.

We define upper convexity (`SupportFunction.IsUpperConvex`), strict upper convexity across all cones
(`SupportFunction.IsStrictlyUpperConvex`), and strict upper convexity across maximal cones
(`SupportFunction.IsStrictlyUpperConvexOnMaximal`), establish closure under addition and nonnegative
multiples, superadditivity, cone-wise infimum and section-polytope characterizations, and strict
cone recovery. Finally, we prove exact degree characterizations of all convexity regimes on `ℙ¹`
and exhibit an order-`2` non-Cartier ray divisor on `divisorSingularFan`.

## Main declarations

- `TauCeti.Toric.Fan.sectionPolytope`, `TauCeti.Toric.Fan.convex_sectionPolytope`,
  `TauCeti.Toric.Fan.sectionPolytope_divisorOfSupportFunction_eq`: section polyhedra of invariant
  Weil divisors and upper-bounding characterization for Cartier divisors.
- `TauCeti.Toric.Fan.SupportFunction.IsUpperConvex`,
  `TauCeti.Toric.Fan.SupportFunction.IsStrictlyUpperConvex`,
  `TauCeti.Toric.Fan.SupportFunction.IsStrictlyUpperConvexOnMaximal`,
  `TauCeti.Toric.Fan.SupportFunction.isUpperConvex_iff_exists_eq_sInf`,
  `TauCeti.Toric.Fan.SupportFunction.isUpperConvex_iff_forall_cone_exists_mem_sectionPolytope`,
  `TauCeti.Toric.Fan.SupportFunction.IsStrictlyUpperConvex.exists_character_setOf_eq`: upper and
  strict upper convexity, cone-wise infima, section-polytope characterization, and cone recovery.
- `TauCeti.Toric.projectiveLineToricPicardEquivInt`,
  `TauCeti.Toric.isUpperConvex_projectiveLineFan_iff`,
  `TauCeti.Toric.isStrictlyUpperConvexOnMaximal_projectiveLineFan_iff`,
  `TauCeti.Toric.isStrictlyUpperConvex_projectiveLineFan_iff`,
  `TauCeti.Toric.exists_projectiveLine_convexity_separation`,
  `TauCeti.Toric.divisorSingularPrimeDivisor_notMem_range`,
  `TauCeti.Toric.two_smul_divisorSingularPrimeDivisor_mem_range`,
  `TauCeti.Toric.divisorSingularClassQuotientPicardEquivZMod2`: degree criteria on `ℙ¹` and
  order-`2` Cartier-to-Weil cokernel `Cl(Φ_{σ₂}) ⧸ Pic(Φ_{σ₂}) ≃+ ZMod 2` on `σ₂`.

## References

* Miguel Rodríguez Peña, *The Poincar\'e Problem for foliations on Compact Toric Orbifolds*,
  arXiv:1904.12229 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.Toric.Fan

section SectionPolytopeAndConvexity

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The global-section polyhedron `P_D = { φ ∈ V∨ : ∀ ρ, -D(ρ) ≤ φ(i(u_ρ)) }`. -/
def sectionPolytope (Φ : Fan i) (D : Φ.Ray →₀ ℤ) : Set (Module.Dual ℝ V) :=
  {φ | ∀ ρ : Φ.Ray, -(D ρ : ℝ) ≤ φ (i (Φ.rayGenerator ρ))}

/-- Definitional unfolding of `Φ.sectionPolytope D`. -/
theorem sectionPolytope_def (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    Φ.sectionPolytope D = {φ | ∀ ρ : Φ.Ray, -(D ρ : ℝ) ≤ φ (i (Φ.rayGenerator ρ))} := (rfl)

/-- Membership in `Φ.sectionPolytope D` holds iff `-(D ρ : ℝ) ≤ φ (i (Φ.rayGenerator ρ))` on all
rays `ρ`. -/
@[grind =]
theorem mem_sectionPolytope_iff (Φ : Fan i) (D : Φ.Ray →₀ ℤ) {φ : Module.Dual ℝ V} :
    φ ∈ Φ.sectionPolytope D ↔ ∀ ρ : Φ.Ray, -(D ρ : ℝ) ≤ φ (i (Φ.rayGenerator ρ)) := Iff.rfl

/-- Every section polyhedron `Φ.sectionPolytope D` is convex in `Module.Dual ℝ V`. -/
theorem convex_sectionPolytope (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    Convex ℝ (Φ.sectionPolytope D) := fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ρ ↦ by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  calc
    -(D ρ : ℝ) = a * (-(D ρ : ℝ)) + b * (-(D ρ : ℝ)) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * φ₁ (i (Φ.rayGenerator ρ)) + b * φ₂ (i (Φ.rayGenerator ρ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hφ₁ ρ) ha) (mul_le_mul_of_nonneg_left (hφ₂ ρ) hb)

/-- `Φ.sectionPolytope (Φ.divisorOfSupportFunction ψ)` consists of all `φ ∈ V∨` bounding `ψ` from
above on `Φ.support`. -/
theorem sectionPolytope_divisorOfSupportFunction_eq (Φ : Fan i) (ψ : SupportFunction Φ) :
    Φ.sectionPolytope (Φ.divisorOfSupportFunction ψ) =
      {φ : Module.Dual ℝ V | ∀ x : Φ.support, ψ x ≤ φ x.val} := by
  ext φ
  simp only [mem_sectionPolytope_iff, cast_divisorOfSupportFunction_apply, neg_neg,
    Set.mem_ofPred_eq]
  refine ⟨fun hφ x ↦ ?_, fun hφ ρ ↦ hφ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩⟩
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 x.property
  obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
  have hx' : ψ x = Φ.lattice.realCharacter m x.val := hm x.val hxσ
  rw [hx', ← sub_nonneg, ← LinearMap.sub_apply]
  have hdual : φ - Φ.lattice.realCharacter m ∈
      PointedCone.dual (Module.Dual.eval ℝ V)
        (PointedCone.hull ℝ ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩})) := by
    rw [PointedCone.dual_hull]; rintro _ ⟨ρ, hρ, rfl⟩
    simp only [Module.Dual.eval_apply, LinearMap.sub_apply, sub_nonneg, Function.comp_apply]
    exact (hm (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le hρ)).symm.trans_le (hφ ρ)
  rw [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩] at hdual
  exact hdual hxσ

namespace SupportFunction

variable {Φ : Fan i}

/-- An integral support function `ψ` on `Φ` is *upper convex* when on every cone `σ ∈ Φ.cones` it
admits an integral character representative `m` bounding `ψ` from above on all of `Φ.support`. -/
def IsUpperConvex (ψ : SupportFunction Φ) : Prop :=
  ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
    (∀ (x : V) (hx : x ∈ σ), ψ ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x) ∧
      ∀ y : Φ.support, ψ y ≤ Φ.lattice.realCharacter m y.val

/-- Definitional characterization of `ψ.IsUpperConvex`. -/
@[grind =]
theorem isUpperConvex_iff {ψ : SupportFunction Φ} :
    ψ.IsUpperConvex ↔ ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
      (∀ (x : V) (hx : x ∈ σ), ψ ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x) ∧
        ∀ y : Φ.support, ψ y ≤ Φ.lattice.realCharacter m y.val := Iff.rfl

/-- An integral support function `ψ` on `Φ` is *strictly upper convex* when for every cone
`σ ∈ Φ.cones` there exists an integral character `m` agreeing with `ψ` on `σ` and strictly greater
than `ψ` on `Φ.support \ σ`. -/
def IsStrictlyUpperConvex (ψ : SupportFunction Φ) : Prop :=
  ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
    (∀ (x : V) (hx : x ∈ σ), ψ ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x) ∧
      ∀ y : Φ.support, y.val ∉ σ → ψ y < Φ.lattice.realCharacter m y.val

/-- Definitional characterization of `ψ.IsStrictlyUpperConvex`. -/
@[grind =]
theorem isStrictlyUpperConvex_iff {ψ : SupportFunction Φ} :
    ψ.IsStrictlyUpperConvex ↔ ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
      (∀ (x : V) (hx : x ∈ σ), ψ ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x) ∧
        ∀ y : Φ.support, y.val ∉ σ → ψ y < Φ.lattice.realCharacter m y.val := Iff.rfl

/-- Strict upper convexity across all maximal cones of `Φ`. -/
def IsStrictlyUpperConvexOnMaximal (ψ : SupportFunction Φ) : Prop :=
  ψ.IsUpperConvex ∧ ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ), ∃ m : N →+ ℤ,
    (∀ (x : V) (hx : x ∈ σ), ψ ⟨x, Φ.subset_support hσ.prop hx⟩ = Φ.lattice.realCharacter m x) ∧
      ∀ y : Φ.support, y.val ∉ σ → ψ y < Φ.lattice.realCharacter m y.val

/-- Definitional characterization of `ψ.IsStrictlyUpperConvexOnMaximal`. -/
@[grind =]
theorem isStrictlyUpperConvexOnMaximal_iff {ψ : SupportFunction Φ} :
    ψ.IsStrictlyUpperConvexOnMaximal ↔
      ψ.IsUpperConvex ∧ ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ), ∃ m : N →+ ℤ,
        (∀ (x : V) (hx : x ∈ σ),
          ψ ⟨x, Φ.subset_support hσ.prop hx⟩ = Φ.lattice.realCharacter m x) ∧
          ∀ y : Φ.support, y.val ∉ σ → ψ y < Φ.lattice.realCharacter m y.val := Iff.rfl

/-- Every strictly upper convex support function is upper convex. -/
theorem IsStrictlyUpperConvex.isUpperConvex {ψ : SupportFunction Φ}
    (hψ : ψ.IsStrictlyUpperConvex) : ψ.IsUpperConvex := fun σ hσ ↦ by
  obtain ⟨m, hm_eq, hm_lt⟩ := hψ σ hσ
  refine ⟨m, hm_eq, fun y ↦ ?_⟩
  by_cases hy : y.val ∈ σ
  · exact (hm_eq y.val hy).le
  · exact (hm_lt y hy).le

/-- Every strictly upper convex support function is strictly upper convex on maximal cones. -/
theorem IsStrictlyUpperConvex.isStrictlyUpperConvexOnMaximal {ψ : SupportFunction Φ}
    (hψ : ψ.IsStrictlyUpperConvex) : ψ.IsStrictlyUpperConvexOnMaximal :=
  ⟨hψ.isUpperConvex, fun σ hσ ↦ hψ σ hσ.prop⟩

/-- The zero support function is upper convex. -/
@[simp] theorem isUpperConvex_zero (Φ : Fan i) : (0 : SupportFunction Φ).IsUpperConvex :=
  fun _ _ ↦ ⟨0, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Every global linear character support function `Φ.ofCharacter m` is upper convex. -/
@[simp]
theorem isUpperConvex_ofCharacter (Φ : Fan i) (m : N →+ ℤ) : (Φ.ofCharacter m).IsUpperConvex :=
  fun _ _ ↦ ⟨-m, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Pointwise sums of upper convex support functions are upper convex. -/
theorem IsUpperConvex.add {ψ₁ ψ₂ : SupportFunction Φ} (h₁ : ψ₁.IsUpperConvex)
    (h₂ : ψ₂.IsUpperConvex) : (ψ₁ + ψ₂).IsUpperConvex := fun σ hσ ↦ by
  obtain ⟨m₁, h₁eq, h₁le⟩ := h₁ σ hσ
  obtain ⟨m₂, h₂eq, h₂le⟩ := h₂ σ hσ
  exact ⟨m₁ + m₂, fun x hx ↦ by simp [h₁eq x hx, h₂eq x hx], fun y ↦ by
    simp only [add_apply, map_add, LinearMap.add_apply]; exact add_le_add (h₁le y) (h₂le y)⟩

/-- Nonnegative natural multiples of upper convex support functions are upper convex. -/
theorem IsUpperConvex.nsmul {ψ : SupportFunction Φ} (hψ : ψ.IsUpperConvex) (k : ℕ) :
    (k • ψ).IsUpperConvex := fun σ hσ ↦ by
  obtain ⟨m, hmeq, hmle⟩ := hψ σ hσ
  exact ⟨k • m, fun x hx ↦ by simp [hmeq x hx], fun y ↦ by
    simp only [nsmul_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmle y) (Nat.cast_nonneg k)⟩

/-- Pointwise sums of strictly upper convex support functions are strictly upper convex. -/
theorem IsStrictlyUpperConvex.add {ψ₁ ψ₂ : SupportFunction Φ}
    (h₁ : ψ₁.IsStrictlyUpperConvex) (h₂ : ψ₂.IsStrictlyUpperConvex) :
    (ψ₁ + ψ₂).IsStrictlyUpperConvex := fun σ hσ ↦ by
  obtain ⟨m₁, h₁eq, h₁lt⟩ := h₁ σ hσ
  obtain ⟨m₂, h₂eq, h₂lt⟩ := h₂ σ hσ
  exact ⟨m₁ + m₂, fun x hx ↦ by simp [h₁eq x hx, h₂eq x hx], fun y hy ↦ by
    simp only [add_apply, map_add, LinearMap.add_apply]; exact add_lt_add (h₁lt y hy) (h₂lt y hy)⟩

/-- Superadditivity `ψ(x) + ψ(y) ≤ ψ(x + y)` when `ψ` is upper convex and `x + y ∈ Φ.support`. -/
theorem IsUpperConvex.add_le {ψ : SupportFunction Φ} (hψ : ψ.IsUpperConvex) {x y : V}
    (hx : x ∈ Φ.support) (hy : y ∈ Φ.support) (hxy : x + y ∈ Φ.support) :
    ψ ⟨x, hx⟩ + ψ ⟨y, hy⟩ ≤ ψ ⟨x + y, hxy⟩ := by
  obtain ⟨σ, hσ, hxyσ⟩ := Φ.mem_support.1 hxy
  obtain ⟨m, hmeq, hmle⟩ := hψ σ hσ
  have hval : ψ ⟨x + y, hxy⟩ = Φ.lattice.realCharacter m (x + y) := hmeq (x + y) hxyσ
  rw [hval, map_add]; exact add_le_add (hmle ⟨x, hx⟩) (hmle ⟨y, hy⟩)

/-- Equivalence between `IsUpperConvex` and upper-bounding representatives on all maximal cones. -/
theorem isUpperConvex_iff_forall_maximal (ψ : SupportFunction Φ) :
    ψ.IsUpperConvex ↔ ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ), ∃ m : N →+ ℤ,
      (∀ (x : V) (hx : x ∈ σ),
        ψ ⟨x, Φ.subset_support hσ.prop hx⟩ = Φ.lattice.realCharacter m x) ∧
        ∀ y : Φ.support, ψ y ≤ Φ.lattice.realCharacter m y.val := by
  refine ⟨fun hψ σ hσ ↦ hψ σ hσ.prop, fun hmax τ hτ ↦ ?_⟩
  obtain ⟨σ, hτσ, hσmax⟩ := Φ.finite_cones.exists_le_maximal hτ
  obtain ⟨m, hmeq, hmle⟩ := hmax σ hσmax
  exact ⟨m, fun x hx ↦ hmeq x (hτσ hx), hmle⟩

/-- `ψ` is upper convex iff `ψ y` is the least value of `m_σ(y)` across cone representatives. -/
theorem isUpperConvex_iff_exists_isLeast (ψ : SupportFunction Φ) :
    ψ.IsUpperConvex ↔ ∃ m : Φ.cones → (N →+ ℤ),
      (∀ (σ : Φ.cones) (x : V) (hx : x ∈ σ.val),
        ψ ⟨x, Φ.subset_support σ.property hx⟩ = Φ.lattice.realCharacter (m σ) x) ∧
        ∀ y : Φ.support,
          IsLeast (Set.range fun σ : Φ.cones ↦ Φ.lattice.realCharacter (m σ) y.val) (ψ y) := by
  constructor
  · intro hψ
    choose m hm using fun σ : Φ.cones ↦ hψ σ.val σ.property
    refine ⟨m, fun σ x hx ↦ (hm σ).1 x hx, fun y ↦ ⟨?_, fun _ ⟨σ, h⟩ ↦ h ▸ (hm σ).2 y⟩⟩
    obtain ⟨σ, hσ, hyσ⟩ := Φ.mem_support.1 y.property
    exact ⟨⟨σ, hσ⟩, ((hm ⟨σ, hσ⟩).1 y.val hyσ).symm⟩
  · rintro ⟨m, hmeq, hleast⟩ σ hσ
    exact ⟨m ⟨σ, hσ⟩, hmeq ⟨σ, hσ⟩, fun y ↦ (hleast y).2 ⟨⟨σ, hσ⟩, rfl⟩⟩

/-- Pointwise infimum formula `ψ y = sInf { m_σ(y) : σ ∈ Φ.cones }` characterizing upper
convexity. -/
theorem isUpperConvex_iff_exists_eq_sInf (ψ : SupportFunction Φ) :
    ψ.IsUpperConvex ↔ ∃ m : Φ.cones → (N →+ ℤ),
      (∀ (σ : Φ.cones) (x : V) (hx : x ∈ σ.val),
        ψ ⟨x, Φ.subset_support σ.property hx⟩ = Φ.lattice.realCharacter (m σ) x) ∧
        ∀ y : Φ.support,
          ψ y = sInf (Set.range fun σ : Φ.cones ↦ Φ.lattice.realCharacter (m σ) y.val) := by
  rw [isUpperConvex_iff_exists_isLeast]
  refine exists_congr fun m ↦ and_congr_right fun hmeq ↦ forall_congr' fun y ↦ ?_
  refine ⟨fun hleast ↦ hleast.csInf_eq.symm, fun hinf ↦ ⟨?_, fun _ ⟨σ, h⟩ ↦ ?_⟩⟩
  · obtain ⟨σ, hσ, hyσ⟩ := Φ.mem_support.1 y.property
    exact ⟨⟨σ, hσ⟩, (hmeq ⟨σ, hσ⟩ y.val hyσ).symm⟩
  · rw [← h, hinf]; exact csInf_le (Set.finite_range _).bddBelow ⟨σ, rfl⟩

/-- Section-polytope characterization of upper convexity. -/
theorem isUpperConvex_iff_forall_cone_exists_mem_sectionPolytope (ψ : SupportFunction Φ) :
    ψ.IsUpperConvex ↔ ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
      (∀ (x : V) (hx : x ∈ σ), ψ ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x) ∧
        Φ.lattice.realCharacter m ∈ Φ.sectionPolytope (Φ.divisorOfSupportFunction ψ) := by
  simp only [isUpperConvex_iff, sectionPolytope_divisorOfSupportFunction_eq, Set.mem_ofPred_eq]

/-- When `ψ` is upper convex, `ψ x` is the minimum value of `φ x.1` over `φ ∈ P_D`. -/
theorem IsUpperConvex.isLeast_eval_sectionPolytope {ψ : SupportFunction Φ} (hψ : ψ.IsUpperConvex)
    (x : Φ.support) :
    IsLeast ((fun φ : Module.Dual ℝ V ↦ φ x.val) '' Φ.sectionPolytope
        (Φ.divisorOfSupportFunction ψ))
      (ψ x) := by
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 x.property
  obtain ⟨m, hmeq, hmP⟩ :=
    (isUpperConvex_iff_forall_cone_exists_mem_sectionPolytope ψ).1 hψ σ hσ
  refine ⟨⟨Φ.lattice.realCharacter m, hmP, (hmeq x.val hxσ).symm⟩, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  rw [sectionPolytope_divisorOfSupportFunction_eq] at hφ; exact hφ x

/-- Cone recovery `{y : Φ.support | ψ y = m_ℝ(y)} = {y | y.1 ∈ σ}` from a strict character
representative. -/
theorem setOf_eq_realCharacter_eq_of_strict {ψ : SupportFunction Φ} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) {m : N →+ ℤ}
    (hmeq : ∀ (x : V) (hx : x ∈ σ), ψ ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x)
    (hmlt : ∀ y : Φ.support, y.val ∉ σ → ψ y < Φ.lattice.realCharacter m y.val) :
    {y : Φ.support | ψ y = Φ.lattice.realCharacter m y.val} = {y : Φ.support | y.val ∈ σ} := by
  ext y; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by_contra fun hy ↦ (hmlt y hy).ne h, fun hy ↦ hmeq y.val hy⟩

/-- Under `IsStrictlyUpperConvex`, every cone `σ ∈ Φ.cones` is cut out as `{y | ψ y = m_ℝ(y)}`. -/
theorem IsStrictlyUpperConvex.exists_character_setOf_eq {ψ : SupportFunction Φ}
    (hψ : ψ.IsStrictlyUpperConvex) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) :
    ∃ m : N →+ ℤ,
      {y : Φ.support | ψ y = Φ.lattice.realCharacter m y.val} = {y : Φ.support | y.val ∈ σ} :=
  let ⟨m, hmeq, hmlt⟩ := hψ σ hσ
  ⟨m, setOf_eq_realCharacter_eq_of_strict hσ hmeq hmlt⟩

end SupportFunction

end SectionPolytopeAndConvexity

end TauCeti.Toric.Fan

namespace TauCeti.Toric

section ProjectiveLineSupport

/-- Isomorphism `Pic(ℙ¹) ≃+ ℤ` obtained by composing `Pic(ℙ¹) ≃+ Cl(ℙ¹)` with degree. -/
noncomputable def projectiveLineToricPicardEquivInt : projectiveLineFan.ToricPicardGroup ≃+ ℤ :=
  (projectiveLineFan.toricPicardEquivClassGroup isRegular_projectiveLineFan).trans
    projectiveLineToricClassGroupEquivInt

/-- Evaluation of `projectiveLineToricPicardEquivInt` on a Picard class is the total degree of its
associated Cartier divisor. -/
@[simp, grind =]
theorem projectiveLineToricPicardEquivInt_toToricPicardGroup
    (ψ : projectiveLineFan.SupportFunction) :
    projectiveLineToricPicardEquivInt (projectiveLineFan.toToricPicardGroup ψ) =
      projectiveLineDegreeHom (projectiveLineFan.divisorOfSupportFunction ψ) := by
  simp [projectiveLineToricPicardEquivInt]

/-- The toric Picard group of `ℙ¹` is nontrivial (`Pic(ℙ¹) ≃+ ℤ`). -/
theorem nontrivial_projectiveLineToricPicardGroup :
    Nontrivial projectiveLineFan.ToricPicardGroup :=
  projectiveLineToricPicardEquivInt.symm.injective.nontrivial

/-- The group of integral support functions on `ℙ¹` is nontrivial. -/
theorem nontrivial_projectiveLineSupportFunction :
    Nontrivial projectiveLineFan.SupportFunction :=
  have _ : Nontrivial projectiveLineFan.ToricPicardGroup :=
    nontrivial_projectiveLineToricPicardGroup
  projectiveLineFan.toToricPicardGroup_surjective.nontrivial

private lemma realCharacter_finOne_apply (m : (Fin 1 → ℤ) →+ ℤ) (x : Fin 1 → ℝ) :
    (isIntegralLattice_intCast 1).realCharacter m x = (m 1 : ℝ) * x 0 := by
  have hx : x = x 0 • ((Int.castAddHom ℝ).compLeft (Fin 1) 1) := by
    ext j; simp [Subsingleton.elim j 0]
  conv_lhs => rw [hx]
  rw [map_smul, (isIntegralLattice_intCast 1).realCharacter_apply, smul_eq_mul, mul_comm]

private noncomputable def projLineOnePt : projectiveLineFan.support :=
  ⟨1, projectiveLineFan.subset_support affineRayCone_mem_projectiveLineFan
    ((mem_affineRayCone_iff 1).2 (by norm_num))⟩

private lemma projLineOnePt_coe : projLineOnePt.val = 1 := rfl

private noncomputable def projLineNegOnePt : projectiveLineFan.support :=
  ⟨-1, projectiveLineFan.subset_support negativeRayCone_mem_projectiveLineFan
    ((mem_negativeRayCone_iff (-1)).2 (by norm_num))⟩

private lemma projLineNegOnePt_coe : projLineNegOnePt.val = -1 := rfl

private lemma supportFunction_projectiveLineFan_pos (ψ : projectiveLineFan.SupportFunction)
    (y : projectiveLineFan.support) (hy : 0 ≤ y.val 0) :
    ψ y = -((projectiveLineFan.divisorOfSupportFunction ψ projectiveLinePosRay : ℤ) : ℝ) *
      y.val 0 := by
  obtain ⟨m, hm⟩ := ψ.exists_character affineRayCone affineRayCone_mem_projectiveLineFan
  have hm1 : (m 1 : ℝ) =
      -((projectiveLineFan.divisorOfSupportFunction ψ projectiveLinePosRay : ℤ) : ℝ) := by
    have h1 := hm 1 ((mem_affineRayCone_iff 1).2 (by norm_num))
    simp only [Fan.SupportFunction.toFun_eq_coe, realCharacter_finOne_apply, Pi.one_apply,
      mul_one] at h1
    rw [projectiveLineFan.cast_divisorOfSupportFunction_apply, neg_neg, ← h1]
    congr 1; apply Subtype.ext
    change (1 : Fin 1 → ℝ) =
      ((Int.castAddHom ℝ).compLeft (Fin 1)) (projectiveLineFan.rayGenerator projectiveLinePosRay)
    rw [rayGenerator_projectiveLinePosRay, intCast_finOne_one]
  have hy' := hm y.val ((mem_affineRayCone_iff y.val).2 hy)
  simp only [Fan.SupportFunction.toFun_eq_coe, realCharacter_finOne_apply, hm1] at hy'
  exact hy'

private lemma supportFunction_projectiveLineFan_neg (ψ : projectiveLineFan.SupportFunction)
    (y : projectiveLineFan.support) (hy : y.val 0 ≤ 0) :
    ψ y = ((projectiveLineFan.divisorOfSupportFunction ψ projectiveLineNegRay : ℤ) : ℝ) *
      y.val 0 := by
  obtain ⟨m, hm⟩ := ψ.exists_character negativeRayCone negativeRayCone_mem_projectiveLineFan
  have hm1 : (m 1 : ℝ) =
      ((projectiveLineFan.divisorOfSupportFunction ψ projectiveLineNegRay : ℤ) : ℝ) := by
    have h1 := hm (-1) ((mem_negativeRayCone_iff (-1)).2 (by norm_num))
    simp only [Fan.SupportFunction.toFun_eq_coe, realCharacter_finOne_apply, Pi.neg_apply,
      Pi.one_apply, mul_neg_one] at h1
    have h2 : -ψ projLineNegOnePt = (m 1 : ℝ) := by change -ψ ⟨-1, _⟩ = _; linarith
    rw [projectiveLineFan.cast_divisorOfSupportFunction_apply, ← h2]
    congr 2; apply Subtype.ext
    change (-1 : Fin 1 → ℝ) =
      ((Int.castAddHom ℝ).compLeft (Fin 1)) (projectiveLineFan.rayGenerator projectiveLineNegRay)
    rw [rayGenerator_projectiveLineNegRay, map_neg, intCast_finOne_one]
  have hy' := hm y.val ((mem_negativeRayCone_iff y.val).2 hy)
  simp only [Fan.SupportFunction.toFun_eq_coe, realCharacter_finOne_apply, hm1] at hy'
  exact hy'

private lemma supportFunction_projLineOnePt (ψ : projectiveLineFan.SupportFunction) :
    ψ projLineOnePt =
      -((projectiveLineFan.divisorOfSupportFunction ψ projectiveLinePosRay : ℤ) : ℝ) := by
  have h := supportFunction_projectiveLineFan_pos ψ projLineOnePt
    (by rw [projLineOnePt_coe]; norm_num)
  simpa [projLineOnePt_coe] using h

private lemma supportFunction_projLineNegOnePt (ψ : projectiveLineFan.SupportFunction) :
    ψ projLineNegOnePt =
      -((projectiveLineFan.divisorOfSupportFunction ψ projectiveLineNegRay : ℤ) : ℝ) := by
  have h := supportFunction_projectiveLineFan_neg ψ projLineNegOnePt
    (by rw [projLineNegOnePt_coe]; norm_num)
  simpa [projLineNegOnePt_coe] using h

/-- An integral support function on `ℙ¹` is upper convex iff `0 ≤ deg(D_ψ)`. -/
theorem isUpperConvex_projectiveLineFan_iff (ψ : projectiveLineFan.SupportFunction) :
    ψ.IsUpperConvex ↔
      0 ≤ projectiveLineDegreeHom (projectiveLineFan.divisorOfSupportFunction ψ) := by
  rw [projectiveLineDegreeHom_apply]
  set aPos := projectiveLineFan.divisorOfSupportFunction ψ projectiveLinePosRay
  set aNeg := projectiveLineFan.divisorOfSupportFunction ψ projectiveLineNegRay
  constructor
  · intro hψ
    obtain ⟨m, hmeq, hmle⟩ := hψ affineRayCone affineRayCone_mem_projectiveLineFan
    have hm_val : (m 1 : ℝ) = -(aPos : ℝ) := by
      have h : ψ projLineOnePt = (isIntegralLattice_intCast 1).realCharacter m 1 :=
        hmeq 1 ((mem_affineRayCone_iff 1).2 (by norm_num))
      rw [supportFunction_projLineOnePt, realCharacter_finOne_apply, Pi.one_apply, mul_one] at h
      exact h.symm
    have hneg := hmle projLineNegOnePt
    rw [supportFunction_projLineNegOnePt, realCharacter_finOne_apply, hm_val,
      projLineNegOnePt_coe] at hneg
    simp only [Pi.neg_apply, Pi.one_apply] at hneg
    have hreal : (0 : ℝ) ≤ (aPos : ℝ) + (aNeg : ℝ) := by linarith
    exact_mod_cast hreal
  · intro hdeg σ hσ
    have hdegR : -(aPos : ℝ) ≤ (aNeg : ℝ) := by
      have hR : (0 : ℝ) ≤ (aPos + aNeg : ℤ) := by exact_mod_cast hdeg
      push_cast at hR; linarith
    let cPos : (Fin 1 → ℤ) →+ ℤ := (-aPos) • ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom
    let cNeg : (Fin 1 → ℤ) →+ ℤ := aNeg • ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom
    have hcPos1 : cPos 1 = -aPos := by simp [cPos, Module.Basis.coord_apply]
    have hcNeg1 : cNeg 1 = aNeg := by simp [cNeg, Module.Basis.coord_apply]
    have hpos_bound : ∀ y : projectiveLineFan.support,
        ψ y ≤ (isIntegralLattice_intCast 1).realCharacter cPos y.val := fun y ↦ by
      rw [realCharacter_finOne_apply, hcPos1, Int.cast_neg]
      rcases le_total 0 (y.val 0) with hy | hy
      · rw [supportFunction_projectiveLineFan_pos ψ y hy]
      · rw [supportFunction_projectiveLineFan_neg ψ y hy]
        exact mul_le_mul_of_nonpos_right hdegR hy
    rcases (mem_projectiveLineFan_cones σ).1 hσ with hbot | hpos | hneg
    · subst hbot
      refine ⟨cPos, fun x hx ↦ ?_, hpos_bound⟩
      obtain rfl : x = 0 := hx
      simp [ψ.map_zero (projectiveLineFan.subset_support hσ (zero_mem _))]
    · subst hpos
      exact ⟨cPos, fun x hx ↦ by
        rw [supportFunction_projectiveLineFan_pos ψ ⟨x, _⟩ ((mem_affineRayCone_iff x).1 hx),
          realCharacter_finOne_apply, hcPos1, Int.cast_neg], hpos_bound⟩
    · subst hneg
      refine ⟨cNeg, fun x hx ↦ ?_, fun y ↦ ?_⟩
      · rw [supportFunction_projectiveLineFan_neg ψ ⟨x, _⟩ ((mem_negativeRayCone_iff x).1 hx),
          realCharacter_finOne_apply, hcNeg1]
      · rw [realCharacter_finOne_apply, hcNeg1]
        rcases le_total 0 (y.val 0) with hy | hy
        · rw [supportFunction_projectiveLineFan_pos ψ y hy]
          exact mul_le_mul_of_nonneg_right hdegR hy
        · rw [supportFunction_projectiveLineFan_neg ψ y hy]

private lemma maximal_affineRayCone_projectiveLineFan :
    Maximal (· ∈ projectiveLineFan.cones) affineRayCone := by
  refine ⟨affineRayCone_mem_projectiveLineFan, fun τ hτ hle ↦ ?_⟩
  rcases (mem_projectiveLineFan_cones τ).1 hτ with rfl | rfl | rfl
  · exact bot_le
  · exact le_rfl
  · exfalso
    have hmem := (mem_negativeRayCone_iff 1).1 (hle ((mem_affineRayCone_iff 1).2 (by norm_num)))
    norm_num at hmem

/-- An integral support function on `ℙ¹` is strictly upper convex on maximal cones iff
`0 < deg(D_ψ)`. -/
theorem isStrictlyUpperConvexOnMaximal_projectiveLineFan_iff
    (ψ : projectiveLineFan.SupportFunction) :
    ψ.IsStrictlyUpperConvexOnMaximal ↔
      0 < projectiveLineDegreeHom (projectiveLineFan.divisorOfSupportFunction ψ) := by
  rw [projectiveLineDegreeHom_apply]
  set aPos := projectiveLineFan.divisorOfSupportFunction ψ projectiveLinePosRay
  set aNeg := projectiveLineFan.divisorOfSupportFunction ψ projectiveLineNegRay
  constructor
  · rintro ⟨_, hmax⟩
    obtain ⟨m, hmeq, hmlt⟩ := hmax affineRayCone maximal_affineRayCone_projectiveLineFan
    have hm_val : (m 1 : ℝ) = -(aPos : ℝ) := by
      have h : ψ projLineOnePt = (isIntegralLattice_intCast 1).realCharacter m 1 :=
        hmeq 1 ((mem_affineRayCone_iff 1).2 (by norm_num))
      rw [supportFunction_projLineOnePt, realCharacter_finOne_apply, Pi.one_apply, mul_one] at h
      exact h.symm
    have hnot : projLineNegOnePt.val ∉ affineRayCone := by
      rw [projLineNegOnePt_coe, mem_affineRayCone_iff]; norm_num
    have hlt := hmlt projLineNegOnePt hnot
    rw [supportFunction_projLineNegOnePt, realCharacter_finOne_apply, hm_val,
      projLineNegOnePt_coe] at hlt
    simp only [Pi.neg_apply, Pi.one_apply] at hlt
    have hreal : (0 : ℝ) < (aPos : ℝ) + (aNeg : ℝ) := by linarith
    exact_mod_cast hreal
  · intro hdeg
    refine ⟨(isUpperConvex_projectiveLineFan_iff ψ).2
      (by rw [projectiveLineDegreeHom_apply]; exact hdeg.le), fun σ hσ ↦ ?_⟩
    have hdegR : -(aPos : ℝ) < (aNeg : ℝ) := by
      have hR : (0 : ℝ) < (aPos + aNeg : ℤ) := by exact_mod_cast hdeg
      push_cast at hR; linarith
    rcases (mem_projectiveLineFan_cones σ).1 hσ.prop with rfl | rfl | rfl
    · exact (one_ne_zero (hσ.2 affineRayCone_mem_projectiveLineFan bot_le
        ((mem_affineRayCone_iff 1).2 (by norm_num)))).elim
    · let cPos : (Fin 1 → ℤ) →+ ℤ := (-aPos) • ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom
      have hcPos1 : cPos 1 = -aPos := by simp [cPos, Module.Basis.coord_apply]
      refine ⟨cPos, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [supportFunction_projectiveLineFan_pos ψ ⟨x, _⟩ ((mem_affineRayCone_iff x).1 hx),
          realCharacter_finOne_apply, hcPos1, Int.cast_neg]
      · have hy0 : y.val 0 < 0 := not_le.1 ((mem_affineRayCone_iff y.val).not.1 hy)
        rw [supportFunction_projectiveLineFan_neg ψ y hy0.le, realCharacter_finOne_apply,
          hcPos1, Int.cast_neg]
        exact mul_lt_mul_of_neg_right hdegR hy0
    · let cNeg : (Fin 1 → ℤ) →+ ℤ := aNeg • ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom
      have hcNeg1 : cNeg 1 = aNeg := by simp [cNeg, Module.Basis.coord_apply]
      refine ⟨cNeg, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [supportFunction_projectiveLineFan_neg ψ ⟨x, _⟩ ((mem_negativeRayCone_iff x).1 hx),
          realCharacter_finOne_apply, hcNeg1]
      · have hy0 : 0 < y.val 0 := not_le.1 ((mem_negativeRayCone_iff y.val).not.1 hy)
        rw [supportFunction_projectiveLineFan_pos ψ y hy0.le, realCharacter_finOne_apply, hcNeg1]
        exact mul_lt_mul_of_pos_right hdegR hy0

/-- Strict upper convexity across *every* cone of `projectiveLineFan` (including `{0}`) holds iff
`2 ≤ deg(D_ψ)`. -/
theorem isStrictlyUpperConvex_projectiveLineFan_iff (ψ : projectiveLineFan.SupportFunction) :
    ψ.IsStrictlyUpperConvex ↔
      2 ≤ projectiveLineDegreeHom (projectiveLineFan.divisorOfSupportFunction ψ) := by
  rw [projectiveLineDegreeHom_apply]
  set aPos := projectiveLineFan.divisorOfSupportFunction ψ projectiveLinePosRay
  set aNeg := projectiveLineFan.divisorOfSupportFunction ψ projectiveLineNegRay
  have hbot : (⊥ : PointedCone ℝ (Fin 1 → ℝ)) ∈ projectiveLineFan.cones :=
    (mem_projectiveLineFan_cones ⊥).2 (Or.inl rfl)
  constructor
  · intro hψ
    obtain ⟨m, -, hmlt⟩ := hψ ⊥ hbot
    have h1not : projLineOnePt.val ∉ (⊥ : PointedCone ℝ (Fin 1 → ℝ)) := by
      rw [projLineOnePt_coe]; exact one_ne_zero
    have hm1not : projLineNegOnePt.val ∉ (⊥ : PointedCone ℝ (Fin 1 → ℝ)) := by
      rw [projLineNegOnePt_coe]; exact neg_ne_zero.2 one_ne_zero
    have hlt1 := hmlt projLineOnePt h1not
    have hltm1 := hmlt projLineNegOnePt hm1not
    rw [supportFunction_projLineOnePt, realCharacter_finOne_apply, projLineOnePt_coe] at hlt1
    rw [supportFunction_projLineNegOnePt, realCharacter_finOne_apply, projLineNegOnePt_coe] at hltm1
    simp only [Pi.one_apply, Pi.neg_apply, mul_one, mul_neg_one] at hlt1 hltm1
    have hk1 : -aPos < m 1 := by exact_mod_cast hlt1
    have hk2 : m 1 < aNeg := by
      have h' : (m 1 : ℝ) < (aNeg : ℝ) := by linarith
      exact_mod_cast h'
    omega
  · intro hdeg
    have hmax := (isStrictlyUpperConvexOnMaximal_projectiveLineFan_iff ψ).2
      (by rw [projectiveLineDegreeHom_apply]; omega)
    intro σ hσ
    rcases (mem_projectiveLineFan_cones σ).1 hσ with hbot' | hpos' | hneg'
    · subst hbot'
      let cMid : (Fin 1 → ℤ) →+ ℤ :=
        (-aPos + 1) • ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom
      have hcMid1 : cMid 1 = -aPos + 1 := by simp [cMid, Module.Basis.coord_apply]
      have hlt_pos : -(aPos : ℝ) < (cMid 1 : ℝ) := by rw [hcMid1]; push_cast; linarith
      have hlt_neg : (cMid 1 : ℝ) < (aNeg : ℝ) := by
        have hZ : -aPos + 1 < aNeg := by omega
        rw [hcMid1]; exact_mod_cast hZ
      refine ⟨cMid, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · obtain rfl : x = 0 := hx
        simp [ψ.map_zero (projectiveLineFan.subset_support hσ (zero_mem _))]
      · have hy0 : y.val 0 ≠ 0 := fun h0 ↦ hy (by ext j; simpa [Subsingleton.elim j 0] using h0)
        rcases lt_or_gt_of_ne hy0 with hneg | hpos
        · rw [supportFunction_projectiveLineFan_neg ψ y hneg.le, realCharacter_finOne_apply]
          exact mul_lt_mul_of_neg_right hlt_neg hneg
        · rw [supportFunction_projectiveLineFan_pos ψ y hpos.le, realCharacter_finOne_apply]
          exact mul_lt_mul_of_pos_right hlt_pos hpos
    · subst hpos'; exact hmax.2 affineRayCone maximal_affineRayCone_projectiveLineFan
    · subst hneg'
      exact hmax.2 negativeRayCone ⟨negativeRayCone_mem_projectiveLineFan, fun τ hτ hle ↦ by
        rcases (mem_projectiveLineFan_cones τ).1 hτ with rfl | rfl | rfl
        · exact bot_le
        · exfalso
          have hmem := (mem_affineRayCone_iff (-1)).1
            (hle ((mem_negativeRayCone_iff (-1)).2 (by norm_num)))
          norm_num at hmem
        · exact le_rfl⟩

/-- A support function on `ℙ¹` has a positive natural multiple strictly upper convex across all
cones iff `0 < deg(D_ψ)`. -/
theorem exists_pos_nsmul_isStrictlyUpperConvex_projectiveLineFan_iff
    (ψ : projectiveLineFan.SupportFunction) :
    (∃ k : ℕ, 0 < k ∧ (k • ψ).IsStrictlyUpperConvex) ↔
      0 < projectiveLineDegreeHom (projectiveLineFan.divisorOfSupportFunction ψ) := by
  refine ⟨fun ⟨k, hk, hkψ⟩ ↦ ?_, fun hdeg ↦ ⟨2, by omega, ?_⟩⟩
  · have h2 := (isStrictlyUpperConvex_projectiveLineFan_iff (k • ψ)).1 hkψ
    rw [map_nsmul, map_nsmul, nsmul_eq_mul] at h2
    have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
    nlinarith
  · rw [isStrictlyUpperConvex_projectiveLineFan_iff, map_nsmul, map_nsmul, nsmul_eq_mul]; omega

/-- Separation witnesses on `ℙ¹` for all convexity regimes (`deg = 2, 1, 0, -1`). -/
theorem exists_projectiveLine_convexity_separation :
    (∃ ψ : projectiveLineFan.SupportFunction, ψ.IsStrictlyUpperConvex) ∧
      (∃ ψ : projectiveLineFan.SupportFunction,
        ψ.IsStrictlyUpperConvexOnMaximal ∧ ¬ ψ.IsStrictlyUpperConvex) ∧
      (∃ ψ : projectiveLineFan.SupportFunction,
        ψ.IsUpperConvex ∧ ¬ ψ.IsStrictlyUpperConvexOnMaximal) ∧
      (∃ ψ : projectiveLineFan.SupportFunction, ¬ ψ.IsUpperConvex) := by
  let e := projectiveLineFan.supportFunctionEquivDivisor isRegular_projectiveLineFan
  let D₁ := projectiveLineFan.primeDivisor projectiveLinePosRay
  have hdeg₁ : projectiveLineDegreeHom D₁ = 1 := by
    simp [D₁, projectiveLineFan.primeDivisor_apply_of_ne projectiveLinePosRay_ne_negRay.symm]
  refine ⟨⟨e.symm (2 • D₁), ?_⟩, ⟨e.symm D₁, ?_, ?_⟩, ⟨0, ?_, ?_⟩, ⟨e.symm (-D₁), ?_⟩⟩
  · rw [isStrictlyUpperConvex_projectiveLineFan_iff,
      projectiveLineFan.divisorOfSupportFunction_supportFunctionEquivDivisor_symm, map_nsmul,
      hdeg₁, nsmul_eq_mul]; omega
  · rw [isStrictlyUpperConvexOnMaximal_projectiveLineFan_iff,
      projectiveLineFan.divisorOfSupportFunction_supportFunctionEquivDivisor_symm, hdeg₁]; omega
  · rw [isStrictlyUpperConvex_projectiveLineFan_iff,
      projectiveLineFan.divisorOfSupportFunction_supportFunctionEquivDivisor_symm, hdeg₁]; omega
  · exact Fan.SupportFunction.isUpperConvex_zero projectiveLineFan
  · rw [isStrictlyUpperConvexOnMaximal_projectiveLineFan_iff, map_zero, map_zero]; omega
  · rw [isUpperConvex_projectiveLineFan_iff,
      projectiveLineFan.divisorOfSupportFunction_supportFunctionEquivDivisor_symm, map_neg, hdeg₁]
    omega

end ProjectiveLineSupport

section SingularConeSupport

/-- The ray divisor `D_{v₁}` on the singular cone `σ₂ = cone{(2, -1), (0, 1)}` is *not* Cartier. -/
theorem divisorSingularPrimeDivisor_notMem_range :
    divisorSingularPrimeDivisor ∉ divisorSingularFan.divisorOfSupportFunction.range := by
  rw [divisorSingularFan.mem_range_divisorOfSupportFunction_iff]; intro h
  obtain ⟨m, hm⟩ := h divisorSingularCone divisorSingularTopCone.property
  have h1 := hm divisorSingularFstRay divisorSingularFstRay_le_topCone
  have h2 := hm divisorSingularSndRay divisorSingularSndRay_le_topCone
  rw [rayGenerator_divisorSingularFstRay, divisorSingularPrimeDivisor_def,
    Fan.primeDivisor_apply_self] at h1
  rw [rayGenerator_divisorSingularSndRay, divisorSingularPrimeDivisor_def,
    divisorSingularFan.primeDivisor_apply_of_ne divisorSingularFstRay_ne_sndRay.symm, neg_zero]
    at h2
  let e₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
  have hrel : divisorSingularVec 0 = 2 • e₀ - divisorSingularVec 1 := by
    ext j; fin_cases j <;> simp [e₀]
  rw [hrel, map_sub, map_nsmul, h2, sub_zero, nsmul_eq_mul] at h1; omega

/-- Twice the prime ray divisor `2 • D_{v₁}` on `σ₂` *is* Cartier (represented by `(1, 0)`). -/
theorem two_smul_divisorSingularPrimeDivisor_mem_range :
    (2 : ℕ) • divisorSingularPrimeDivisor ∈ divisorSingularFan.divisorOfSupportFunction.range := by
  let m₀ : (Fin 2 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) (0 : Fin 2)).toAddMonoidHom
  refine ⟨divisorSingularFan.ofCharacter m₀, ?_⟩
  rw [Fan.divisorOfSupportFunction_ofCharacter]; ext ρ
  rcases eq_divisorSingularFstRay_or_sndRay ρ with rfl | rfl
  · rw [divisorSingularPrimeDivisor_def]
    simp [m₀]
  · rw [divisorSingularPrimeDivisor_def]
    simp [m₀, divisorSingularFan.primeDivisor_apply_of_ne divisorSingularFstRay_ne_sndRay.symm]

/-- Explicit isomorphism `Cl(Φ_{σ₂}) ⧸ im(Pic(Φ_{σ₂}) → Cl(Φ_{σ₂})) ≃+ ZMod 2` witnessing the
order-`2` Cartier-to-Weil cokernel on `divisorSingularFan`. -/
noncomputable def divisorSingularClassQuotientPicardEquivZMod2 :
    (divisorSingularFan.ToricClassGroup ⧸ divisorSingularFan.picardToClassGroupHom.range) ≃+
      ZMod 2 :=
  (AddEquiv.ofBijective
      (QuotientAddGroup.lift divisorSingularFan.picardToClassGroupHom.range
        divisorSingularClassGroupEquivZMod2.toAddMonoidHom (by
          rintro _ ⟨p, rfl⟩
          rw [Subsingleton.elim p 0, map_zero]; exact zero_mem _))
      ⟨by
        rw [injective_iff_map_eq_zero]; intro q hq
        obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        change divisorSingularClassGroupEquivZMod2 c = 0 at hq
        rw [divisorSingularClassGroupEquivZMod2.map_eq_zero_iff.1 hq, map_zero],
       fun z ↦ ⟨QuotientAddGroup.mk' _ (divisorSingularClassGroupEquivZMod2.symm z), by
        change divisorSingularClassGroupEquivZMod2 (divisorSingularClassGroupEquivZMod2.symm z) = z
        exact divisorSingularClassGroupEquivZMod2.apply_symm_apply z⟩⟩)

end SingularConeSupport

end TauCeti.Toric
