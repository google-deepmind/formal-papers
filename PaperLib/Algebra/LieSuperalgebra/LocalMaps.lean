module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.LieSuperalgebra.Homological

/-!
# Inner Superderivations, Graded Quotients, Equivalences, and Local Maps on Lie Superalgebras

Inner and total Lie superderivations, graded ideals and quotient Lie superalgebras, bundled Lie
superalgebra equivalences (`SuperEquiv`) with automorphism group and parity automorphism, and
local superderivations, local superautomorphisms, and `2`-local superautomorphisms over
commutative rings, with sharpness witnesses on `superHeisenbergLieSuperalgebra`. All declarations
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `LieSuperalgebra.innerSuperderivation`, `LieSuperalgebra.innerSuperderivationSubmodule`,
  `LieSuperalgebra.innerSuperderivation_mem_totalLieSuperderivationSubmodule`,
  `LieSuperalgebra.innerSuperderivationSubmodule_le_total`,
  `LieSuperalgebra.mem_totalLieSuperderivationSubmodule_iff`.
- `LieSuperalgebra.IsGradedIdeal`, `LieSuperalgebra.isGradedIdeal_centerSubmodule`,
  `LieSuperalgebra.quotientGrading`, `LieSuperalgebra.decompositionQuotientGrading`,
  `LieSuperalgebra.coe_proj_quotientGrading`, `LieSuperalgebra.quotientLieSuperalgebra`,
  `LieSuperalgebra.quotientLieSuperalgebra_bracket_mk`, `LieSuperalgebra.SuperEquiv`,
  `LieSuperalgebra.SuperEquiv.refl`, `LieSuperalgebra.SuperEquiv.symm`,
  `LieSuperalgebra.SuperEquiv.trans`, `LieSuperalgebra.SuperEquiv.instGroup`,
  `LieSuperalgebra.SuperEquiv.parityAut`, `LieSuperalgebra.IsLocalSuperderivation`,
  `LieSuperalgebra.IsLocalSuperautomorphism`, `LieSuperalgebra.IsTwoLocalSuperautomorphism`.

## References

* Qingyan Wu, Shoulan Gao, Dong Liu, Chang Ye, *Local derivations and local automorphisms on the
  super Virasoro algebras*, arXiv:2302.05837 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra

private lemma map_units_smul {M N F : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma proj_add_proj_add_one {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] (i : ZMod 2) (x : M) :
    proj ℳ i x + proj ℳ (i + 1) x = x := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, add_comm, proj_zero_add_proj_one]

/-! ### 1. Inner and Total Superderivations -/

section InnerAndTotalSuperderivations
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The inner Lie superderivation `ad x = bracket ℒ x : L →ₗ[R] L` determined by `x : L`. -/
def innerSuperderivation (x : L) : L →ₗ[R] L := bracket ℒ x

/-- Definitional unfolding of `innerSuperderivation ℒ x`. -/
theorem innerSuperderivation_def (x : L) : innerSuperderivation ℒ x = bracket ℒ x := by rfl

/-- Pointwise evaluation of `innerSuperderivation ℒ x` as `bracket ℒ x y`. -/
@[simp, grind =] theorem innerSuperderivation_apply (x y : L) :
    innerSuperderivation ℒ x y = bracket ℒ x y := by rfl

/-- Any homogeneous Lie superderivation belongs to `totalLieSuperderivationSubmodule ℒ`. -/
theorem isLieSuperderivation_mem_total {d : ZMod 2} {D : L →ₗ[R] L}
    (hD : IsLieSuperderivation ℒ d D) : D ∈ totalLieSuperderivationSubmodule ℒ := by
  rw [totalLieSuperderivationSubmodule_def]; rcases eq_zero_or_eq_one d with rfl | rfl
  · exact Submodule.mem_sup_left ((mem_lieSuperderivationSubmodule_iff ℒ).mpr hD)
  · exact Submodule.mem_sup_right ((mem_lieSuperderivationSubmodule_iff ℒ).mpr hD)

/-- Every inner superderivation belongs to `totalLieSuperderivationSubmodule ℒ`. -/
theorem innerSuperderivation_mem_totalLieSuperderivationSubmodule (x : L) :
    innerSuperderivation ℒ x ∈ totalLieSuperderivationSubmodule ℒ := by
  rw [innerSuperderivation_def, ← proj_zero_add_proj_one ℒ x, map_add]
  exact add_mem
    (isLieSuperderivation_mem_total ℒ (isLieSuperderivation_bracket ℒ (proj_mem ℒ 0 x)))
    (isLieSuperderivation_mem_total ℒ (isLieSuperderivation_bracket ℒ (proj_mem ℒ 1 x)))

/-- The `R`-submodule of inner Lie superderivations of `(L, ℒ)`. -/
def innerSuperderivationSubmodule : Submodule R (L →ₗ[R] L) := LinearMap.range (bracket ℒ)

/-- Definitional unfolding of `innerSuperderivationSubmodule ℒ`. -/
theorem innerSuperderivationSubmodule_def :
    innerSuperderivationSubmodule ℒ = LinearMap.range (bracket ℒ) := by rfl

/-- Membership in `innerSuperderivationSubmodule ℒ` characterizes inner superderivations. -/
@[simp, grind =] theorem mem_innerSuperderivationSubmodule_iff {D : L →ₗ[R] L} :
    D ∈ innerSuperderivationSubmodule ℒ ↔ ∃ x : L, innerSuperderivation ℒ x = D := by
  rw [innerSuperderivationSubmodule_def, LinearMap.mem_range]; rfl

/-- Every inner superderivation belongs to `totalLieSuperderivationSubmodule ℒ`. -/
theorem innerSuperderivationSubmodule_le_total :
    innerSuperderivationSubmodule ℒ ≤ totalLieSuperderivationSubmodule ℒ := fun _ hD ↦ by
  obtain ⟨x, rfl⟩ := (mem_innerSuperderivationSubmodule_iff ℒ).mp hD
  exact innerSuperderivation_mem_totalLieSuperderivationSubmodule ℒ x

/-- An endomorphism `D` lies in `totalLieSuperderivationSubmodule ℒ` iff `D = D₀ + D₁` with
`D₀` even and `D₁` odd Lie superderivations. -/
@[simp, grind =] theorem mem_totalLieSuperderivationSubmodule_iff {D : L →ₗ[R] L} :
    D ∈ totalLieSuperderivationSubmodule ℒ ↔
      ∃ D₀ D₁, IsLieSuperderivation ℒ 0 D₀ ∧ IsLieSuperderivation ℒ 1 D₁ ∧ D = D₀ + D₁ := by
  rw [totalLieSuperderivationSubmodule_def, Submodule.mem_sup]
  exact ⟨fun ⟨D₀, h₀, D₁, h₁, h⟩ ↦ ⟨D₀, D₁, (mem_lieSuperderivationSubmodule_iff ℒ).mp h₀,
      (mem_lieSuperderivationSubmodule_iff ℒ).mp h₁, h.symm⟩,
    fun ⟨D₀, D₁, h₀, h₁, h⟩ ↦ ⟨D₀, (mem_lieSuperderivationSubmodule_iff ℒ).mpr h₀, D₁,
      (mem_lieSuperderivationSubmodule_iff ℒ).mpr h₁, h.symm⟩⟩

end InnerAndTotalSuperderivations

/-! ### 2. Graded Ideals and Quotient Lie Superalgebras -/

section GradedIdeals
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A submodule `I ≤ L` is a graded ideal of `(L, ℒ)` if it is a graded submodule closed under
left superbrackets `[x, y]` for `x ∈ I`, `y : L`. -/
def IsGradedIdeal (I : Submodule R L) : Prop :=
  IsGradedSubmodule ℒ I ∧ ∀ x ∈ I, ∀ y : L, bracket ℒ x y ∈ I

/-- Definitional unfolding of `IsGradedIdeal ℒ I`. -/
theorem isGradedIdeal_def (I : Submodule R L) :
    IsGradedIdeal ℒ I = (IsGradedSubmodule ℒ I ∧ ∀ x ∈ I, ∀ y : L, bracket ℒ x y ∈ I) := by rfl

/-- Characterization of `IsGradedIdeal ℒ I`. -/
@[simp, grind =] theorem isGradedIdeal_iff {I : Submodule R L} :
    IsGradedIdeal ℒ I ↔ IsGradedSubmodule ℒ I ∧ ∀ x ∈ I, ∀ y : L, bracket ℒ x y ∈ I := by rfl

section IdealDot
variable {ℒ}
/-- Every graded ideal is a graded submodule. -/
theorem IsGradedIdeal.isGradedSubmodule {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    IsGradedSubmodule ℒ I := ((isGradedIdeal_iff ℒ).mp hI).1

/-- Left ideal closure of a graded ideal under the superbracket. -/
theorem IsGradedIdeal.bracket_mem_left {I : Submodule R L} (hI : IsGradedIdeal ℒ I)
    {x : L} (hx : x ∈ I) (y : L) : bracket ℒ x y ∈ I := ((isGradedIdeal_iff ℒ).mp hI).2 x hx y

/-- Right ideal closure of a graded ideal under the superbracket, via graded skew-symmetry. -/
theorem IsGradedIdeal.bracket_mem_right {I : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (x : L) {y : L} (hy : y ∈ I) : bracket ℒ x y ∈ I := by
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j → b ∈ I → bracket ℒ a b ∈ I :=
    fun {i j _ _} ha hb hbI ↦ by
      rw [bracket_skew ha hb]
      rcases Int.units_eq_one_or (koszulSign i j) with h | h <;>
        simp [h, hI.bracket_mem_left hbI _]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]; refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (proj_mem ℒ _ x) (proj_mem ℒ _ y) (hI.isGradedSubmodule _ y hy)
end IdealDot

/-- The trivial submodule `⊥` is a graded ideal. -/
theorem isGradedIdeal_bot : IsGradedIdeal ℒ ⊥ :=
  (isGradedIdeal_iff ℒ).mpr ⟨fun _ _ hx ↦ by simp_all, fun _ hx _ ↦ by simp_all⟩

/-- The full ambient module `⊤` is a graded ideal. -/
theorem isGradedIdeal_top : IsGradedIdeal ℒ ⊤ :=
  (isGradedIdeal_iff ℒ).mpr ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The center submodule `centerSubmodule ℒ` is a graded ideal. -/
theorem isGradedIdeal_centerSubmodule : IsGradedIdeal ℒ (centerSubmodule ℒ) :=
  (isGradedIdeal_iff ℒ).mpr ⟨isGradedSubmodule_centerSubmodule ℒ, fun _ hx y ↦ by
    rw [(mem_centerSubmodule_iff ℒ).mp hx y]; exact zero_mem _⟩

/-- The derived submodule `derivedSubmodule ℒ` is a graded ideal. -/
theorem isGradedIdeal_derivedSubmodule : IsGradedIdeal ℒ (derivedSubmodule ℒ) :=
  ⟨isGradedSubmodule_derivedSubmodule ℒ, fun x _ y ↦ bracket_mem_derivedSubmodule ℒ x y⟩

end GradedIdeals

section QuotientGrading
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The induced `ZMod 2`-grading on `L ⧸ I` given by mapping `ℒ i` along `I.mkQ`. -/
def quotientGrading (ℒ : ZMod 2 → Submodule R L) (I : Submodule R L) (i : ZMod 2) :
    Submodule R (L ⧸ I) := (ℒ i).map I.mkQ

/-- Definitional unfolding of `quotientGrading ℒ I i`. -/
theorem quotientGrading_def (ℒ : ZMod 2 → Submodule R L) (I : Submodule R L) (i : ZMod 2) :
    quotientGrading ℒ I i = (ℒ i).map I.mkQ := by rfl

/-- Membership in `quotientGrading ℒ I i` characterizes images of `ℒ i` in `L ⧸ I`. -/
@[simp, grind =] theorem mem_quotientGrading_iff {ℒ : ZMod 2 → Submodule R L}
    {I : Submodule R L} {i : ZMod 2} {z : L ⧸ I} :
    z ∈ quotientGrading ℒ I i ↔ ∃ x ∈ ℒ i, Submodule.Quotient.mk x = z := by
  rw [quotientGrading_def, Submodule.mem_map]; simp only [Submodule.mkQ_apply]

/-- The quotient class of any element `x ∈ ℒ i` lies in `quotientGrading ℒ I i`. -/
theorem mem_quotientGrading_mk (ℒ : ZMod 2 → Submodule R L) {I : Submodule R L}
    {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    Submodule.Quotient.mk (p := I) x ∈ quotientGrading ℒ I i :=
  (mem_quotientGrading_iff).mpr ⟨x, hx, rfl⟩

/-- Every graded submodule `I` of `(L, ℒ)` induces a computable internal `ZMod 2`-decomposition
on `L ⧸ I` via `quotientGrading ℒ I`, descending `proj ℒ i` through `I.mapQ I`. -/
@[instance_reducible] def decompositionQuotientGrading (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] {I : Submodule R L} (hI : IsGradedSubmodule ℒ I) :
    DirectSum.Decomposition (quotientGrading ℒ I) :=
  let p (i : ZMod 2) : (L ⧸ I) →ₗ[R] ↥(quotientGrading ℒ I i) :=
    (I.mapQ I (proj ℒ i) fun _ hx ↦ hI i _ hx).codRestrict (quotientGrading ℒ I i) fun z ↦
      Submodule.Quotient.induction_on I z fun x ↦ by
        rw [Submodule.mapQ_apply]; exact mem_quotientGrading_mk ℒ (proj_mem ℒ i x)
  DirectSum.Decomposition.ofLinearMap (quotientGrading ℒ I)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotientGrading ℒ I i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotientGrading ℒ I i)) 1).comp (p 1))
    (LinearMap.ext fun z ↦ Submodule.Quotient.induction_on I z fun x ↦ by
      simp [p, ← Submodule.Quotient.mk_add, proj_zero_add_proj_one])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      obtain ⟨x, hx, hxy⟩ := (mem_quotientGrading_iff).mp y.property
      have hk : ∀ {k : ZMod 2}, k ≠ i → p k (y : L ⧸ I) = 0 := fun hki ↦ Subtype.ext <| by
        change I.mapQ I (proj ℒ _) _ (y : L ⧸ I) = 0
        rw [← hxy, Submodule.mapQ_apply, proj_of_mem_ne ℒ hx hki.symm, Submodule.Quotient.mk_zero]
      have hii : p i (y : L ⧸ I) = y := Subtype.ext <| by
        change I.mapQ I (proj ℒ i) _ (y : L ⧸ I) = (y : L ⧸ I)
        rw [← hxy, Submodule.mapQ_apply, proj_of_mem_same ℒ hx]
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        [simp [hii, hk (by decide : (1 : ZMod 2) ≠ 0)];
         simp [hii, hk (by decide : (0 : ZMod 2) ≠ 1)]])

/-- Homogeneous projections on `quotientGrading ℒ I` commute with the quotient map. -/
@[simp, grind =] theorem coe_proj_quotientGrading (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] {I : Submodule R L}
    [DirectSum.Decomposition (quotientGrading ℒ I)] (i : ZMod 2) (x : L) :
    proj (quotientGrading ℒ I) i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (proj ℒ i x) := by
  have hx : Submodule.Quotient.mk (p := I) (proj ℒ 0 x) +
      Submodule.Quotient.mk (p := I) (proj ℒ 1 x) = Submodule.Quotient.mk x := by
    rw [← Submodule.Quotient.mk_add, proj_zero_add_proj_one]
  have h0 := mem_quotientGrading_mk (I := I) ℒ (proj_mem ℒ 0 x)
  have h1 := mem_quotientGrading_mk (I := I) ℒ (proj_mem ℒ 1 x)
  conv_lhs => rw [← hx, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    simp [proj_of_mem_same _ h0, proj_of_mem_same _ h1,
      proj_of_mem_ne _ h0 (by decide : (0 : ZMod 2) ≠ 1),
      proj_of_mem_ne _ h1 (by decide : (1 : ZMod 2) ≠ 0)]

end QuotientGrading

section QuotientLieSuperalgebra
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

private def quotientBracket (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    (L ⧸ I) →ₗ[R] (L ⧸ I) →ₗ[R] (L ⧸ I) :=
  let leftMap : L →ₗ[R] (L ⧸ I) →ₗ[R] (L ⧸ I) :=
    { toFun := fun x ↦ I.liftQ (I.mkQ.comp (bracket ℒ x)) fun y hy ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]; exact hI.bracket_mem_right x hy
      map_add' := fun _ _ ↦ Submodule.quot_hom_ext I _ _ fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Submodule.quot_hom_ext I _ _ fun _ ↦ by simp }
  I.liftQ leftMap fun x hx ↦ by
    rw [LinearMap.mem_ker]
    exact Submodule.quot_hom_ext I _ _ fun y ↦ by simp [leftMap, hI.bracket_mem_left hx y]

private lemma quotientBracket_mk (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (x y : L) :
    quotientBracket ℒ hI (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (bracket ℒ x y) := rfl

/-- The quotient of `(L, ℒ)` by a graded ideal `I` inherits a computable Lie superalgebra
structure on `quotientGrading ℒ I`. -/
@[instance_reducible] def quotientLieSuperalgebra (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {I : Submodule R L}
    (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    LieSuperalgebra R (quotientGrading ℒ I) :=
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  { bracket := quotientBracket ℒ hI
    bracket_mem_grading := fun {i j q₁ q₂} h₁ h₂ ↦
      let ⟨_, hx, hx'⟩ := (mem_quotientGrading_iff).mp h₁
      let ⟨_, hy, hy'⟩ := (mem_quotientGrading_iff).mp h₂
      hx' ▸ hy' ▸ mem_quotientGrading_mk ℒ (bracket_mem_grading hx hy)
    bracket_skew := fun {i j q₁ q₂} h₁ h₂ ↦ by
      obtain ⟨_, hx, rfl⟩ := (mem_quotientGrading_iff).mp h₁
      obtain ⟨_, hy, rfl⟩ := (mem_quotientGrading_iff).mp h₂
      rw [quotientBracket_mk, quotientBracket_mk, bracket_skew hx hy,
        ← Submodule.mkQ_apply, map_neg, map_units_smul, Submodule.mkQ_apply]
    bracket_jacobi := fun {i j q₁ q₂} q₃ h₁ h₂ ↦ by
      obtain ⟨_, hx, rfl⟩ := (mem_quotientGrading_iff).mp h₁
      obtain ⟨_, hy, rfl⟩ := (mem_quotientGrading_iff).mp h₂
      refine Submodule.Quotient.induction_on I q₃ fun z ↦ by
        simp_rw [quotientBracket_mk]; rw [bracket_jacobi z hx hy]
        simp_rw [← Submodule.mkQ_apply]; rw [map_add, map_units_smul] }

/-- Evaluation of the quotient Lie superbracket on coset representatives. -/
@[simp, grind =] theorem quotientLieSuperalgebra_bracket_mk (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {I : Submodule R L}
    (hI : IsGradedIdeal ℒ I) (x y : L) :
    (quotientLieSuperalgebra ℒ hI).bracket
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (bracket ℒ x y) := by rfl

end QuotientLieSuperalgebra

/-! ### 3. Lie Superalgebra Equivalences and the Parity Automorphism -/

/-- A bundled isomorphism of Lie superalgebras over `R` from `(L, ℒ)` to `(L', ℒ')`, consisting
of an `R`-linear equivalence preserving the `ZMod 2`-grading and the superbracket. -/
structure SuperEquiv (R : Type*) {L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup L'] [Module R L'] (ℒ : ZMod 2 → Submodule R L)
    (ℒ' : ZMod 2 → Submodule R L') [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℒ'] [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ']
    extends L ≃ₗ[R] L' where
  /-- The linear equivalence preserves homogeneous submodules. -/
  map_mem' : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → toLinearEquiv x ∈ ℒ' i
  /-- The linear equivalence preserves the superbracket. -/
  map_bracket' :
    ∀ x y : L, toLinearEquiv (bracket ℒ x y) = bracket ℒ' (toLinearEquiv x) (toLinearEquiv y)

namespace SuperEquiv

section Basic
variable {R L L' L'' : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup L']
variable [Module R L'] [AddCommGroup L''] [Module R L''] {ℒ : ZMod 2 → Submodule R L}
variable {ℒ' : ZMod 2 → Submodule R L'} {ℒ'' : ZMod 2 → Submodule R L''}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ'] [DirectSum.Decomposition ℒ'']
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ'] [LieSuperalgebra R ℒ'']

/-- Injectivity of the forgetful projection `SuperEquiv.toLinearEquiv`. -/
theorem toLinearEquiv_inj {φ ψ : SuperEquiv R ℒ ℒ'}
    (h : φ.toLinearEquiv = ψ.toLinearEquiv) : φ = ψ := by cases φ; cases ψ; congr

/-- `EquivLike` instance for `SuperEquiv R ℒ ℒ'`. -/
instance instEquivLike : EquivLike (SuperEquiv R ℒ ℒ') L L' where
  coe φ := φ.toLinearEquiv; inv φ := φ.toLinearEquiv.symm
  left_inv φ := φ.toLinearEquiv.left_inv; right_inv φ := φ.toLinearEquiv.right_inv
  coe_injective' _ _ h _ := toLinearEquiv_inj (DFunLike.coe_injective h)

/-- `LinearEquivClass` instance witnessing `R`-linearity of `SuperEquiv R ℒ ℒ'`. -/
instance instLinearEquivClass : LinearEquivClass (SuperEquiv R ℒ ℒ') R L L' where
  map_add φ := map_add φ.toLinearEquiv; map_smulₛₗ φ := map_smulₛₗ φ.toLinearEquiv

/-- Extensionality for `SuperEquiv`: two equivalences agreeing pointwise are equal. -/
@[ext] theorem ext {φ ψ : SuperEquiv R ℒ ℒ'} (h : ∀ x : L, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Coercion of `φ.toLinearEquiv` to a function coincides with `φ`. -/
@[simp] theorem coe_toLinearEquiv (φ : SuperEquiv R ℒ ℒ') : ⇑φ.toLinearEquiv = φ := by rfl

/-- Coercion of `⟨e, h₁, h₂⟩ : SuperEquiv R ℒ ℒ'` to a function coincides with `e`. -/
@[simp] theorem coe_mk (e : L ≃ₗ[R] L') (h₁) (h₂) :
    ⇑(⟨e, h₁, h₂⟩ : SuperEquiv R ℒ ℒ') = e := by rfl

/-- A Lie superalgebra equivalence maps `ℒ i` into `ℒ' i`. -/
theorem map_mem (φ : SuperEquiv R ℒ ℒ') {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    φ x ∈ ℒ' i := by rw [← coe_toLinearEquiv]; exact φ.map_mem' hx

/-- A Lie superalgebra equivalence preserves the superbracket. -/
@[simp, grind =] theorem map_bracket (φ : SuperEquiv R ℒ ℒ') (x y : L) :
    φ (bracket ℒ x y) = bracket ℒ' (φ x) (φ y) := by
  simp only [← coe_toLinearEquiv, φ.map_bracket']

variable (R ℒ) in
/-- The identity Lie superalgebra automorphism on `(L, ℒ)`. -/
@[refl] def refl : SuperEquiv R ℒ ℒ where
  toLinearEquiv := LinearEquiv.refl R L; map_mem' _ _ hx := hx; map_bracket' _ _ := rfl

/-- Evaluation of `SuperEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (x : L) : refl R ℒ x = x := by rfl

/-- The inverse of a Lie superalgebra equivalence `φ : SuperEquiv R ℒ ℒ'`. -/
@[symm] def symm (φ : SuperEquiv R ℒ ℒ') : SuperEquiv R ℒ' ℒ where
  toLinearEquiv := φ.toLinearEquiv.symm
  map_mem' {i y} hy := by
    let x := φ.toLinearEquiv.symm y
    have hsum : φ (proj ℒ i x) + φ (proj ℒ (i + 1) x) = y := by
      rw [← map_add, proj_add_proj_add_one ℒ i x, ← coe_toLinearEquiv]
      exact φ.toLinearEquiv.apply_symm_apply y
    have hmem1 : φ (proj ℒ (i + 1) x) ∈ ℒ' i := by
      rw [eq_sub_of_add_eq' hsum]; exact sub_mem hy (φ.map_mem (proj_mem ℒ i x))
    have hzero : proj ℒ (i + 1) x = 0 := EquivLike.injective φ <| by
      rw [map_zero]
      exact eq_zero_of_mem_of_mem_add_one ℒ' hmem1 (φ.map_mem (proj_mem ℒ (i + 1) x))
    change x ∈ ℒ i; rw [← proj_add_proj_add_one ℒ i x, hzero, add_zero]; exact proj_mem ℒ i x
  map_bracket' _ _ := φ.toLinearEquiv.injective <| by
    simp [φ.map_bracket']

/-- The underlying linear equivalence of `φ.symm` is `φ.toLinearEquiv.symm`. -/
@[simp] theorem toLinearEquiv_symm (φ : SuperEquiv R ℒ ℒ') :
    φ.symm.toLinearEquiv = φ.toLinearEquiv.symm := by rfl

/-- Involution law `φ.symm.symm = φ`. -/
@[simp, grind =] theorem symm_symm (φ : SuperEquiv R ℒ ℒ') : φ.symm.symm = φ := by rfl

/-- Right-inverse cancellation `φ (φ.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (φ : SuperEquiv R ℒ ℒ') (y : L') :
    φ (φ.symm y) = y := by
  simp only [← coe_toLinearEquiv, toLinearEquiv_symm]; exact φ.toLinearEquiv.apply_symm_apply y

/-- Left-inverse cancellation `φ.symm (φ x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (φ : SuperEquiv R ℒ ℒ') (x : L) :
    φ.symm (φ x) = x := by
  simp only [← coe_toLinearEquiv, toLinearEquiv_symm]; exact φ.toLinearEquiv.symm_apply_apply x

/-- Composition of Lie superalgebra equivalences `φ` and `ψ`. -/
@[trans] def trans (φ : SuperEquiv R ℒ ℒ') (ψ : SuperEquiv R ℒ' ℒ'') : SuperEquiv R ℒ ℒ'' where
  toLinearEquiv := φ.toLinearEquiv.trans ψ.toLinearEquiv
  map_mem' _ _ hx := by simpa using ψ.map_mem (φ.map_mem hx)
  map_bracket' x y := by simp

/-- Evaluation of `φ.trans ψ`. -/
@[simp, grind =] theorem trans_apply (φ : SuperEquiv R ℒ ℒ') (ψ : SuperEquiv R ℒ' ℒ'')
    (x : L) : (φ.trans ψ) x = ψ (φ x) := by rfl

/-- Group structure on the Lie superalgebra automorphisms `SuperEquiv R ℒ ℒ`. -/
instance instGroup : Group (SuperEquiv R ℒ ℒ) where
  mul φ ψ := ψ.trans φ; one := refl R ℒ; inv φ := φ.symm
  mul_assoc _ _ _ := by rfl
  mul_one _ := by ext _; rfl
  one_mul _ := by ext _; rfl
  inv_mul_cancel φ := by ext x; exact φ.symm_apply_apply x

/-- Evaluation of multiplication `φ * ψ` in `SuperEquiv R ℒ ℒ` as composition `φ (ψ x)`. -/
@[simp, grind =] theorem mul_apply (φ ψ : SuperEquiv R ℒ ℒ) (x : L) :
    (φ * ψ) x = φ (ψ x) := by rfl

/-- Evaluation of the identity automorphism `1 : SuperEquiv R ℒ ℒ`. -/
@[simp, grind =] theorem one_apply (x : L) : (1 : SuperEquiv R ℒ ℒ) x = x := by rfl

/-- Evaluation of the inverse automorphism `φ⁻¹ : SuperEquiv R ℒ ℒ` as `φ.symm x`. -/
@[simp, grind =] theorem inv_apply (φ : SuperEquiv R ℒ ℒ) (x : L) : φ⁻¹ x = φ.symm x := by rfl

end Basic

section ParityAut
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The canonical parity automorphism `σ = π₀ - π₁` of `(L, ℒ)` as a `SuperEquiv R ℒ ℒ`. -/
def parityAut : SuperEquiv R ℒ ℒ where
  toLinearEquiv := Superalgebra.parityInvolutionLinearEquiv ℒ
  map_mem' {i _} hx := by
    rw [parityInvolutionLinearEquiv_apply, ← parityTwist_one ℒ]; exact parityTwist_mem ℒ 1 hx
  map_bracket' x y := by
    have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j →
        parityInvolution ℒ (bracket ℒ a b) =
          bracket ℒ (parityInvolution ℒ a) (parityInvolution ℒ b) := fun {i j _ _} ha hb ↦ by
      rw [← parityTwist_one ℒ, parityTwist_apply_of_mem ℒ 1 (bracket_mem_grading ha hb),
        parityTwist_apply_of_mem ℒ 1 ha, parityTwist_apply_of_mem ℒ 1 hb]
      rcases Int.units_eq_one_or (koszulSign i 1) with h1 | h1 <;>
        rcases Int.units_eq_one_or (koszulSign j 1) with h2 | h2 <;>
        simp [koszulSign_add_left, h1, h2]
    simp only [parityInvolutionLinearEquiv_apply]; rw [← proj_zero_add_proj_one ℒ x,
      ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply, hhom (proj_mem ℒ _ x) (proj_mem ℒ _ y)]

/-- Evaluation of `SuperEquiv.parityAut ℒ` as `parityInvolution ℒ`. -/
@[simp, grind =] theorem parityAut_apply (x : L) :
    parityAut ℒ x = parityInvolution ℒ x := by rfl

/-- `SuperEquiv.parityAut ℒ` fixes every even element `x ∈ ℒ 0`. -/
theorem parityAut_of_mem_zero {x : L} (hx : x ∈ ℒ 0) : parityAut ℒ x = x := by
  rw [parityAut_apply, parityInvolution_of_mem_zero ℒ hx]

/-- `SuperEquiv.parityAut ℒ` negates every odd element `x ∈ ℒ 1`. -/
theorem parityAut_of_mem_one {x : L} (hx : x ∈ ℒ 1) : parityAut ℒ x = -x := by
  rw [parityAut_apply, parityInvolution_of_mem_one ℒ hx]

end ParityAut

end SuperEquiv

/-! ### 4. Local Superderivations, Local Superautomorphisms, and 2-Local Superautomorphisms -/

section LocalSuperderivations
variable {R L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup L']
variable [Module R L'] (ℒ : ZMod 2 → Submodule R L) {ℒ' : ZMod 2 → Submodule R L'}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ']
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℒ']

/-- An endomorphism `Δ : L →ₗ[R] L` is a local superderivation of `(L, ℒ)` if for every
`x : L` there exists `D ∈ totalLieSuperderivationSubmodule ℒ` with `Δ x = D x`. -/
def IsLocalSuperderivation (Δ : L →ₗ[R] L) : Prop :=
  ∀ x : L, ∃ D ∈ totalLieSuperderivationSubmodule ℒ, Δ x = D x

/-- Definitional unfolding of `IsLocalSuperderivation ℒ Δ`. -/
theorem isLocalSuperderivation_def (Δ : L →ₗ[R] L) : IsLocalSuperderivation ℒ Δ =
    (∀ x : L, ∃ D ∈ totalLieSuperderivationSubmodule ℒ, Δ x = D x) := by rfl

/-- Characterization of `IsLocalSuperderivation ℒ Δ`. -/
@[simp, grind =] theorem isLocalSuperderivation_iff {Δ : L →ₗ[R] L} : IsLocalSuperderivation ℒ Δ ↔
    ∀ x : L, ∃ D ∈ totalLieSuperderivationSubmodule ℒ, Δ x = D x := by rfl

/-- Every global superderivation is a local superderivation. -/
theorem isLocalSuperderivation_of_mem_total {D : L →ₗ[R] L}
    (hD : D ∈ totalLieSuperderivationSubmodule ℒ) : IsLocalSuperderivation ℒ D :=
  fun _ ↦ ⟨D, hD, rfl⟩

/-- The zero endomorphism is a local superderivation. -/
theorem isLocalSuperderivation_zero : IsLocalSuperderivation ℒ (0 : L →ₗ[R] L) :=
  isLocalSuperderivation_of_mem_total ℒ (zero_mem _)

section Dot
variable {ℒ} {Δ Δ₁ Δ₂ : L →ₗ[R] L}

/-- Sum of two local superderivations. -/
theorem IsLocalSuperderivation.add (h₁ : IsLocalSuperderivation ℒ Δ₁)
    (h₂ : IsLocalSuperderivation ℒ Δ₂) : IsLocalSuperderivation ℒ (Δ₁ + Δ₂) := fun x ↦
  let ⟨D₁, hD₁, hx₁⟩ := h₁ x; let ⟨D₂, hD₂, hx₂⟩ := h₂ x
  ⟨D₁ + D₂, add_mem hD₁ hD₂, by simp only [LinearMap.add_apply, hx₁, hx₂]⟩

/-- Negation of a local superderivation. -/
theorem IsLocalSuperderivation.neg (h : IsLocalSuperderivation ℒ Δ) :
    IsLocalSuperderivation ℒ (-Δ) := fun x ↦
  let ⟨D, hD, hx⟩ := h x; ⟨-D, neg_mem hD, by simp only [LinearMap.neg_apply, hx]⟩

/-- Difference of two local superderivations. -/
theorem IsLocalSuperderivation.sub (h₁ : IsLocalSuperderivation ℒ Δ₁)
    (h₂ : IsLocalSuperderivation ℒ Δ₂) : IsLocalSuperderivation ℒ (Δ₁ - Δ₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiple of a local superderivation. -/
theorem IsLocalSuperderivation.smul (h : IsLocalSuperderivation ℒ Δ) (r : R) :
    IsLocalSuperderivation ℒ (r • Δ) := fun x ↦
  let ⟨D, hD, hx⟩ := h x; ⟨r • D, Submodule.smul_mem _ r hD, by simp [hx]⟩

/-- Subtracting a global superderivation from a local superderivation preserves locality. -/
theorem IsLocalSuperderivation.sub_derivation (hΔ : IsLocalSuperderivation ℒ Δ)
    {D : L →ₗ[R] L} (hD : D ∈ totalLieSuperderivationSubmodule ℒ) :
    IsLocalSuperderivation ℒ (Δ - D) := hΔ.sub (isLocalSuperderivation_of_mem_total ℒ hD)

/-- Subtracting an inner superderivation from a local superderivation preserves locality. -/
theorem IsLocalSuperderivation.sub_inner (hΔ : IsLocalSuperderivation ℒ Δ) (x : L) :
    IsLocalSuperderivation ℒ (Δ - innerSuperderivation ℒ x) :=
  hΔ.sub_derivation (innerSuperderivation_mem_totalLieSuperderivationSubmodule ℒ x)

end Dot

private lemma isLieSuperderivation_conj {ℒ₁ : ZMod 2 → Submodule R L}
    {ℒ₂ : ZMod 2 → Submodule R L'} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (φ : SuperEquiv R ℒ₁ ℒ₂) {d : ZMod 2}
    {D : L →ₗ[R] L} (hD : IsLieSuperderivation ℒ₁ d D) :
    IsLieSuperderivation ℒ₂ d (φ.toLinearEquiv.conj D) := by
  rw [isLieSuperderivation_iff]
  refine ⟨LinearMap.isHomogeneous_def.mpr fun i y hy ↦ ?_, fun i y hy z ↦ ?_⟩
  · change φ (D (φ.symm y)) ∈ ℒ₂ _; exact φ.map_mem (hD.map_mem (φ.symm.map_mem hy))
  · change φ (D (φ.symm (bracket ℒ₂ y z))) =
      bracket ℒ₂ (φ (D (φ.symm y))) z + koszulSign d i • bracket ℒ₂ y (φ (D (φ.symm z)))
    rw [φ.symm.map_bracket, hD.leibniz (φ.symm.map_mem hy) (φ.symm z), map_add,
      map_units_smul φ, φ.map_bracket, φ.map_bracket, φ.apply_symm_apply, φ.apply_symm_apply]

private lemma conj_mem_total {ℒ₁ : ZMod 2 → Submodule R L}
    {ℒ₂ : ZMod 2 → Submodule R L'} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (φ : SuperEquiv R ℒ₁ ℒ₂) {D : L →ₗ[R] L}
    (hD : D ∈ totalLieSuperderivationSubmodule ℒ₁) :
    φ.toLinearEquiv.conj D ∈ totalLieSuperderivationSubmodule ℒ₂ := by
  obtain ⟨D₀, D₁, h₀, h₁, rfl⟩ := (mem_totalLieSuperderivationSubmodule_iff ℒ₁).mp hD
  rw [map_add]; exact (mem_totalLieSuperderivationSubmodule_iff ℒ₂).mpr
    ⟨_, _, isLieSuperderivation_conj φ h₀, isLieSuperderivation_conj φ h₁, rfl⟩

/-- Conjugation by `φ : SuperEquiv R ℒ ℒ'` preserves and reflects local superderivations. -/
theorem isLocalSuperderivation_conj_iff (φ : SuperEquiv R ℒ ℒ') (Δ : L →ₗ[R] L) :
    IsLocalSuperderivation ℒ' (φ.toLinearEquiv.conj Δ) ↔ IsLocalSuperderivation ℒ Δ := by
  refine ⟨fun h y ↦ ?_, fun h z ↦ let ⟨D, hD, hz⟩ := h (φ.symm z)
    ⟨φ.toLinearEquiv.conj D, conj_mem_total φ hD, congrArg φ hz⟩⟩
  obtain ⟨D, hD, hy⟩ := h (φ y)
  refine ⟨φ.symm.toLinearEquiv.conj D, conj_mem_total φ.symm hD, ?_⟩
  change φ (Δ (φ.symm (φ y))) = D (φ y) at hy
  rw [SuperEquiv.symm_apply_apply] at hy
  change Δ y = φ.symm (D (φ y)); rw [← hy, SuperEquiv.symm_apply_apply]

/-- On an abelian Lie superalgebra (`IsAbelianSubalgebra ℒ ⊤`), every `R`-linear endomorphism
is a local superderivation. -/
theorem isLocalSuperderivation_of_isAbelian (hab : IsAbelianSubalgebra ℒ ⊤)
    (Δ : L →ₗ[R] L) : IsLocalSuperderivation ℒ Δ := by
  have hpart : ∀ (d : ZMod 2), IsLieSuperderivation ℒ d (homogeneousPart ℒ ℒ d Δ) := fun d ↦
    (isLieSuperderivation_iff ℒ).mpr ⟨isHomogeneous_homogeneousPart ℒ ℒ d Δ, fun i x _ y ↦ by
      have h0 : ∀ a b : L, bracket ℒ a b = 0 := fun a b ↦ hab a trivial b trivial
      simp only [h0, map_zero, smul_zero, add_zero]⟩
  exact isLocalSuperderivation_of_mem_total ℒ ((mem_totalLieSuperderivationSubmodule_iff ℒ).mpr
    ⟨_, _, hpart 0, hpart 1, (homogeneousPart_zero_add_homogeneousPart_one ℒ ℒ Δ).symm⟩)

/-- An endomorphism `Φ : L →ₗ[R] L` is a local superautomorphism of `(L, ℒ)` if for every
`x : L` there exists `φ : SuperEquiv R ℒ ℒ` with `Φ x = φ x`. -/
def IsLocalSuperautomorphism (Φ : L →ₗ[R] L) : Prop :=
  ∀ x : L, ∃ φ : SuperEquiv R ℒ ℒ, Φ x = φ x

/-- Definitional unfolding of `IsLocalSuperautomorphism ℒ Φ`. -/
theorem isLocalSuperautomorphism_def (Φ : L →ₗ[R] L) :
    IsLocalSuperautomorphism ℒ Φ = (∀ x : L, ∃ φ : SuperEquiv R ℒ ℒ, Φ x = φ x) := by rfl

/-- Characterization of `IsLocalSuperautomorphism ℒ Φ`. -/
@[simp, grind =] theorem isLocalSuperautomorphism_iff {Φ : L →ₗ[R] L} :
    IsLocalSuperautomorphism ℒ Φ ↔ ∀ x : L, ∃ φ : SuperEquiv R ℒ ℒ, Φ x = φ x := by rfl

/-- Every Lie superalgebra automorphism defines a local superautomorphism. -/
theorem isLocalSuperautomorphism_of_superEquiv (φ : SuperEquiv R ℒ ℒ) :
    IsLocalSuperautomorphism ℒ φ.toLinearEquiv.toLinearMap := fun _ ↦ ⟨φ, rfl⟩

/-- The identity linear map is a local superautomorphism. -/
theorem isLocalSuperautomorphism_id : IsLocalSuperautomorphism ℒ LinearMap.id :=
  fun _ ↦ ⟨SuperEquiv.refl R ℒ, rfl⟩

section LocalAutoDot
variable {ℒ} {Φ : L →ₗ[R] L}

/-- Precomposing a local superautomorphism with a `SuperEquiv` preserves locality. -/
theorem IsLocalSuperautomorphism.comp_superEquiv (hΦ : IsLocalSuperautomorphism ℒ Φ)
    (ψ : SuperEquiv R ℒ ℒ) : IsLocalSuperautomorphism ℒ (Φ.comp ψ.toLinearEquiv.toLinearMap) :=
  fun x ↦ let ⟨φ, hx⟩ := hΦ (ψ x); ⟨φ * ψ, by simpa using hx⟩

/-- Postcomposing a local superautomorphism with a `SuperEquiv` preserves locality. -/
theorem IsLocalSuperautomorphism.superEquiv_comp (hΦ : IsLocalSuperautomorphism ℒ Φ)
    (ψ : SuperEquiv R ℒ ℒ) : IsLocalSuperautomorphism ℒ (ψ.toLinearEquiv.toLinearMap.comp Φ) :=
  fun x ↦ let ⟨φ, hx⟩ := hΦ x; ⟨ψ * φ, by simp [hx]⟩

/-- Every local superautomorphism is injective. -/
theorem IsLocalSuperautomorphism.injective (hΦ : IsLocalSuperautomorphism ℒ Φ) :
    Function.Injective Φ := fun x y hxy ↦ by
  obtain ⟨φ, hx⟩ := hΦ (x - y)
  exact sub_eq_zero.mp (EquivLike.injective φ (by rw [← hx, map_sub, hxy, sub_self, map_zero]))

end LocalAutoDot

/-- Conjugation by `ψ : SuperEquiv R ℒ ℒ'` preserves and reflects local superautomorphisms. -/
theorem isLocalSuperautomorphism_conj_iff (ψ : SuperEquiv R ℒ ℒ') (Φ : L →ₗ[R] L) :
    IsLocalSuperautomorphism ℒ' (ψ.toLinearEquiv.conj Φ) ↔ IsLocalSuperautomorphism ℒ Φ := by
  refine ⟨fun h x ↦ ?_, fun h y ↦ let ⟨θ, hy⟩ := h (ψ.symm y)
    ⟨(ψ.symm.trans θ).trans ψ, congrArg ψ hy⟩⟩
  obtain ⟨θ, hx⟩ := h (ψ x)
  refine ⟨(ψ.trans θ).trans ψ.symm, ?_⟩
  change ψ (Φ (ψ.symm (ψ x))) = θ (ψ x) at hx
  rw [SuperEquiv.symm_apply_apply] at hx
  change Φ x = ψ.symm (θ (ψ x)); rw [← hx, SuperEquiv.symm_apply_apply]

/-- A map `φ : L → L` is a `2`-local superautomorphism of `(L, ℒ)` if every pair `x, y : L`
is matched by some `θ : SuperEquiv R ℒ ℒ`. -/
def IsTwoLocalSuperautomorphism (φ : L → L) : Prop :=
  ∀ x y : L, ∃ θ : SuperEquiv R ℒ ℒ, φ x = θ x ∧ φ y = θ y

/-- Definitional unfolding of `IsTwoLocalSuperautomorphism ℒ φ`. -/
theorem isTwoLocalSuperautomorphism_def (φ : L → L) :
    IsTwoLocalSuperautomorphism ℒ φ =
      (∀ x y : L, ∃ θ : SuperEquiv R ℒ ℒ, φ x = θ x ∧ φ y = θ y) := by rfl

/-- Characterization of `IsTwoLocalSuperautomorphism ℒ φ`. -/
@[simp, grind =] theorem isTwoLocalSuperautomorphism_iff {φ : L → L} :
    IsTwoLocalSuperautomorphism ℒ φ ↔
      ∀ x y : L, ∃ θ : SuperEquiv R ℒ ℒ, φ x = θ x ∧ φ y = θ y := by rfl

/-- Every Lie superalgebra automorphism is a `2`-local superautomorphism. -/
theorem isTwoLocalSuperautomorphism_of_superEquiv (θ : SuperEquiv R ℒ ℒ) :
    IsTwoLocalSuperautomorphism ℒ θ := fun _ _ ↦ ⟨θ, rfl, rfl⟩

/-- The identity function is a `2`-local superautomorphism. -/
theorem isTwoLocalSuperautomorphism_id : IsTwoLocalSuperautomorphism ℒ id :=
  fun _ _ ↦ ⟨SuperEquiv.refl R ℒ, rfl, rfl⟩

section TwoLocalAutoDot
variable {ℒ} {φ : L → L}

/-- Precomposing a `2`-local superautomorphism with a `SuperEquiv` preserves `2`-locality. -/
theorem IsTwoLocalSuperautomorphism.comp_superEquiv (hφ : IsTwoLocalSuperautomorphism ℒ φ)
    (ψ : SuperEquiv R ℒ ℒ) : IsTwoLocalSuperautomorphism ℒ (φ ∘ ψ) := fun x y ↦ by
  obtain ⟨θ, hx, hy⟩ := hφ (ψ x) (ψ y); exact ⟨θ * ψ, by simp [hx], by simp [hy]⟩

/-- Postcomposing a `2`-local superautomorphism with a `SuperEquiv` preserves `2`-locality. -/
theorem IsTwoLocalSuperautomorphism.superEquiv_comp (hφ : IsTwoLocalSuperautomorphism ℒ φ)
    (ψ : SuperEquiv R ℒ ℒ) : IsTwoLocalSuperautomorphism ℒ (ψ ∘ φ) := fun x y ↦ by
  obtain ⟨θ, hx, hy⟩ := hφ x y; exact ⟨ψ * θ, by simp [hx], by simp [hy]⟩

/-- Every `2`-local superautomorphism is injective. -/
theorem IsTwoLocalSuperautomorphism.injective (hφ : IsTwoLocalSuperautomorphism ℒ φ) :
    Function.Injective φ := fun x y hxy ↦ by
  obtain ⟨θ, hx, hy⟩ := hφ x y; exact EquivLike.injective θ (hx.symm.trans (hxy.trans hy))

/-- Every `2`-local superautomorphism preserves `0`. -/
theorem IsTwoLocalSuperautomorphism.map_zero (hφ : IsTwoLocalSuperautomorphism ℒ φ) :
    φ 0 = 0 := by obtain ⟨θ, h0, _⟩ := hφ 0 0; exact h0.trans (_root_.map_zero θ)

/-- Every `2`-local superautomorphism is `R`-homogeneous. -/
theorem IsTwoLocalSuperautomorphism.map_smul (hφ : IsTwoLocalSuperautomorphism ℒ φ)
    (r : R) (x : L) : φ (r • x) = r • φ x := by
  obtain ⟨θ, hrx, hx⟩ := hφ (r • x) x
  exact hrx.trans ((_root_.map_smul θ r x).trans (congrArg (r • ·) hx.symm))

/-- Every `2`-local superautomorphism commutes with negation. -/
theorem IsTwoLocalSuperautomorphism.map_neg (hφ : IsTwoLocalSuperautomorphism ℒ φ)
    (x : L) : φ (-x) = -φ x := by
  obtain ⟨θ, hnx, hx⟩ := hφ (-x) x
  exact hnx.trans ((_root_.map_neg θ x).trans (congrArg Neg.neg hx.symm))

/-- Any `R`-linear `2`-local superautomorphism is a local superautomorphism. -/
theorem IsTwoLocalSuperautomorphism.isLocalSuperautomorphism_of_linear {Φ : L →ₗ[R] L}
    (hΦ : IsTwoLocalSuperautomorphism ℒ Φ) : IsLocalSuperautomorphism ℒ Φ := fun x ↦ by
  obtain ⟨θ, hx, _⟩ := hΦ x x; exact ⟨θ, hx⟩

end TwoLocalAutoDot

end LocalSuperderivations

/-! ### 5. Non-Vacuity and Sharpness Witnesses on the Super-Heisenberg Lie Superalgebra -/

section Witnesses

private def heisenbergHalfDeriv : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun u := (u.1, (1 / 2 : ℚ) * u.2)
  map_add' _ _ := Prod.ext rfl (mul_add _ _ _)
  map_smul' r u := Prod.ext rfl (by simp only [RingHom.id_apply, Prod.smul_snd]; ring)

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, the parity automorphism of
`superHeisenbergLieSuperalgebra R` is nontrivial (`parityAut ≠ 1`). -/
theorem superHeisenberg_parityAut_ne_one {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    let _ := superHeisenbergLieSuperalgebra R
    SuperEquiv.parityAut (prodGrading R R R) ≠ 1 := by
  intro _ h
  have h01 : ((0 : R), (1 : R)) ∈ prodGrading R R R 1 := by simp
  have heval := congrArg Prod.snd (DFunLike.congr_fun h ((0 : R), (1 : R)))
  rw [SuperEquiv.parityAut_of_mem_one (prodGrading R R R) h01, SuperEquiv.one_apply] at heval
  simp only [Prod.snd_neg] at heval
  exact h2 (by rw [← one_add_one_eq_two, add_eq_zero_iff_eq_neg]; exact heval.symm)

/-- Over any nontrivial commutative ring `R`, `innerSuperderivation` at `(0, 1)` on
`superHeisenbergLieSuperalgebra R` is a nonzero local superderivation. -/
theorem superHeisenberg_isLocalSuperderivation_inner (R : Type*) [CommRing R] [Nontrivial R] :
    let _ := superHeisenbergLieSuperalgebra R
    IsLocalSuperderivation (prodGrading R R R)
        (innerSuperderivation (prodGrading R R R) ((0 : R), (1 : R))) ∧
      innerSuperderivation (prodGrading R R R) ((0 : R), (1 : R)) ≠ 0 := by
  let _ := superHeisenbergLieSuperalgebra R
  refine ⟨isLocalSuperderivation_of_mem_total (prodGrading R R R)
    (innerSuperderivation_mem_totalLieSuperderivationSubmodule (prodGrading R R R) (0, 1)),
    fun h ↦ ?_⟩
  have hval := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
  change ((superHeisenbergLieSuperalgebra R).bracket (0, 1) (0, 1)).1 = 0 at hval
  rw [superHeisenberg_bracket_apply] at hval; simp only [mul_one] at hval
  exact one_ne_zero hval

/-- On `superHeisenbergLieSuperalgebra ℚ`, the even projection `proj (prodGrading ℚ ℚ ℚ) 0` is
a strict local superderivation that is not a global superderivation. -/
theorem superHeisenberg_strict_localSuperderivation_rat :
    let _ := superHeisenbergLieSuperalgebra ℚ
    IsLocalSuperderivation (prodGrading ℚ ℚ ℚ) (proj (prodGrading ℚ ℚ ℚ) 0) ∧
      proj (prodGrading ℚ ℚ ℚ) 0 ∉ totalLieSuperderivationSubmodule (prodGrading ℚ ℚ ℚ) := by
  let _ := superHeisenbergLieSuperalgebra ℚ
  have hbr : ∀ a b : ℚ × ℚ, bracket (prodGrading ℚ ℚ ℚ) a b = (a.2 * b.2, 0) := fun _ _ ↦ rfl
  have heven : IsLieSuperderivation (prodGrading ℚ ℚ ℚ) 0 heisenbergHalfDeriv :=
    (isLieSuperderivation_iff (prodGrading ℚ ℚ ℚ)).mpr
      ⟨LinearMap.isHomogeneous_def.mpr fun i u hu ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          simp [heisenbergHalfDeriv, (mem_prodGrading_zero_iff ℚ ℚ ℚ).mp,
            (mem_prodGrading_one_iff ℚ ℚ ℚ).mp, hu],
      fun i x _ y ↦ by rw [hbr, hbr, hbr, koszulSign_zero_left, one_smul]; ext <;>
        simp [heisenbergHalfDeriv]; ring⟩
  refine ⟨(isLocalSuperderivation_iff (prodGrading ℚ ℚ ℚ)).mpr fun x ↦ ?_, fun htot ↦ ?_⟩
  · by_cases hx1 : x.2 = 0
    · refine ⟨heisenbergHalfDeriv, isLieSuperderivation_mem_total _ heven, ?_⟩
      ext <;> simp [heisenbergHalfDeriv, hx1]
    · refine ⟨innerSuperderivation (prodGrading ℚ ℚ ℚ) (0, x.1 / x.2),
        innerSuperderivation_mem_totalLieSuperderivationSubmodule _ _, ?_⟩
      ext <;> simp [div_mul_cancel₀ _ hx1]
  · obtain ⟨D₀, D₁, h₀, h₁, heq⟩ :=
      (mem_totalLieSuperderivationSubmodule_iff (prodGrading ℚ ℚ ℚ)).mp htot
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ prodGrading ℚ ℚ ℚ 1 := (mem_prodGrading_one_iff ℚ ℚ ℚ).mpr rfl
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ prodGrading ℚ ℚ ℚ 0 :=
      (mem_prodGrading_zero_iff ℚ ℚ ℚ).mpr rfl
    have hs0 : D₀ (0, 1) + D₁ (0, 1) = 0 := by
      rw [← LinearMap.add_apply, ← heq, proj_prodGrading_zero]; rfl
    have hD0_01 : D₀ (0, 1) = 0 := eq_zero_of_mem_of_mem_add_one (prodGrading ℚ ℚ ℚ)
      (by rw [eq_neg_of_add_eq_zero_left hs0]; exact neg_mem (by
        simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using h₁.map_mem h01))
      (by simpa only [add_zero, zero_add] using h₀.map_mem h01)
    have hD0_10 : D₀ (1, 0) = (1, 0) := by
      have hp := congrArg (proj (prodGrading ℚ ℚ ℚ) 0) (by
        rw [← LinearMap.add_apply, ← heq, proj_prodGrading_zero] :
          D₀ (1, 0) + D₁ (1, 0) = (1, 0))
      rwa [map_add, proj_of_mem_same _ (by simpa only [zero_add] using h₀.map_mem h10),
        proj_of_mem_ne _ (by simpa only [zero_add] using h₁.map_mem h10)
          (by decide : (1 : ZMod 2) ≠ 0), add_zero, proj_prodGrading_zero] at hp
    have hleib := h₀.leibniz h01 (0, 1)
    rw [hbr, hD0_01, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero] at hleib
    simp only [mul_one] at hleib; rw [hD0_10] at hleib
    exact one_ne_zero (congrArg Prod.fst hleib)

/-- Over any nontrivial Lie superalgebra, the zero endomorphism is not a local
superautomorphism. -/
theorem not_isLocalSuperautomorphism_zero {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] [Nontrivial L] :
    ¬ IsLocalSuperautomorphism ℒ (0 : L →ₗ[R] L) := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L; exact hxy (h.injective rfl)

/-- Over any nontrivial commutative ring `R`, the zero endomorphism on
`superHeisenbergLieSuperalgebra R` is not a local superautomorphism. -/
theorem superHeisenberg_not_isLocalSuperautomorphism_zero (R : Type*) [CommRing R]
    [Nontrivial R] :
    let _ := superHeisenbergLieSuperalgebra R
    ¬ IsLocalSuperautomorphism (prodGrading R R R) (0 : (R × R) →ₗ[R] (R × R)) := by
  let _ := superHeisenbergLieSuperalgebra R
  exact not_isLocalSuperautomorphism_zero (prodGrading R R R)

end Witnesses

end LieSuperalgebra
