module

public import PaperLib.Geometry.Building.WeylDistance
public import TauCeti.GroupTheory.Coxeter.LongestElement

/-!
# Gate Projections, Apartments, Half-Apartments, and Spherical Opposition in Buildings

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`, and let `δ : C → C → W` be a Weyl-distance building of type `(W, S)` on a chamber set `C`
(`cs.IsWeylBuilding δ`). Building on `PaperLib.Geometry.Building.WeylDistance` and
`TauCeti.GroupTheory.Coxeter.LongestElement`, this module develops gate projections onto parabolic
`J`-residues and Weyl-isometric apartments, centered retractions, half-apartments, and spherical
opposition without finiteness assumptions on `B`, `W`, or `C` (specializing to longest elements
`cs.IsLongest w₀` for spherical opposition).

## Main declarations

* `CoxeterSystem.IsGate`, `CoxeterSystem.IsGatedSet`, `CoxeterSystem.IsWeylIsometryOn`,
  `CoxeterSystem.IsWeylIsometry`, `CoxeterSystem.IsApartment`, `CoxeterSystem.apartmentRetract`,
  `CoxeterSystem.IsGeodesicallyConvex`, `CoxeterSystem.posHalfApartment`,
  `CoxeterSystem.negHalfApartment`, `CoxeterSystem.AreOpposite`.
* `CoxeterSystem.isGate_buildingResidue_iff_isMinimalCosetRep`,
  `CoxeterSystem.isGatedSet_buildingResidue`, `CoxeterSystem.residueGateProj`,
  `CoxeterSystem.dist_residueGateProj_eq_minimalCosetRep`,
  `CoxeterSystem.bruhatLE_dist_residueGateProj`,
  `CoxeterSystem.chamberDist_residueGateProj_le_chamberDist`.
* `CoxeterSystem.IsWeylIsometry.isGeodesicallyConvex_range`,
  `CoxeterSystem.IsApartment.isGeodesicallyConvex`,
  `CoxeterSystem.apartmentRetract_eq_of_range_eq`,
  `CoxeterSystem.bruhatLE_dist_apartmentRetract`,
  `CoxeterSystem.chamberDist_apartmentRetract_le`.
* `CoxeterSystem.posHalfApartment_union_negHalfApartment`,
  `CoxeterSystem.disjoint_posHalfApartment_negHalfApartment`,
  `CoxeterSystem.isGeodesicallyConvex_posHalfApartment`,
  `CoxeterSystem.isGeodesicallyConvex_negHalfApartment`,
  `CoxeterSystem.existsUnique_mem_apartment_areOpposite`,
  `CoxeterSystem.eq_of_isApartment_of_areOpposite`.
-/

public section

namespace CoxeterSystem

/-! ### 1. Gates, Weyl-isometric apartments, retractions, half-apartments, and opposition -/

section Definitions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- A chamber `g : C` is a **gate** for `x : C` in `R : Set C` if `g ∈ R` and every `y ∈ R`
satisfies `δ x y = δ x g * δ g y` and `d(x, y) = d(x, g) + d(g, y)`. -/
def IsGate (δ : C → C → W) (R : Set C) (x g : C) : Prop :=
  g ∈ R ∧ ∀ y ∈ R, δ x y = δ x g * δ g y ∧
    cs.chamberDist δ x y = cs.chamberDist δ x g + cs.chamberDist δ g y

/-- Definitional unfolding of `cs.IsGate δ R x g`. -/
theorem isGate_def (δ : C → C → W) (R : Set C) (x g : C) :
    cs.IsGate δ R x g = (g ∈ R ∧ ∀ y ∈ R,
      δ x y = δ x g * δ g y ∧
        cs.chamberDist δ x y = cs.chamberDist δ x g + cs.chamberDist δ g y) := (rfl)

/-- Characterization of a gate `g` for `x` in `R`. -/
@[simp, grind =] theorem isGate_iff {δ : C → C → W} {R : Set C} {x g : C} :
    cs.IsGate δ R x g ↔ g ∈ R ∧ ∀ y ∈ R,
      δ x y = δ x g * δ g y ∧
        cs.chamberDist δ x y = cs.chamberDist δ x g + cs.chamberDist δ g y := Iff.rfl

/-- Every gate `g` for `x` in `R` belongs to `R`. -/
theorem IsGate.mem {cs : CoxeterSystem M W} {δ : C → C → W} {R : Set C} {x g : C}
    (hg : cs.IsGate δ R x g) : g ∈ R := hg.1

/-- Multiplicative Weyl-distance factorization through a gate `g` for `x` in `R`. -/
theorem IsGate.dist_eq {cs : CoxeterSystem M W} {δ : C → C → W} {R : Set C} {x g y : C}
    (hg : cs.IsGate δ R x g) (hy : y ∈ R) : δ x y = δ x g * δ g y := (hg.2 y hy).1

/-- Additive chamber-distance factorization through a gate `g` for `x` in `R`. -/
theorem IsGate.chamberDist_eq {cs : CoxeterSystem M W} {δ : C → C → W} {R : Set C} {x g y : C}
    (hg : cs.IsGate δ R x g) (hy : y ∈ R) :
    cs.chamberDist δ x y = cs.chamberDist δ x g + cs.chamberDist δ g y := (hg.2 y hy).2

/-- A subset `R : Set C` is **gated** if every chamber `x : C` admits a unique gate in `R`. -/
def IsGatedSet (δ : C → C → W) (R : Set C) : Prop := ∀ x : C, ∃! g : C, cs.IsGate δ R x g

/-- Definitional unfolding of `cs.IsGatedSet δ R`. -/
theorem isGatedSet_def (δ : C → C → W) (R : Set C) :
    cs.IsGatedSet δ R = ∀ x : C, ∃! g : C, cs.IsGate δ R x g := (rfl)

/-- Characterization of gated subsets: every chamber admits a unique gate in `R`. -/
@[simp, grind =] theorem isGatedSet_iff {δ : C → C → W} {R : Set C} :
    cs.IsGatedSet δ R ↔ ∀ x : C, ∃! g : C, cs.IsGate δ R x g := Iff.rfl

/-- A map `α : A₀ → C` on `A₀ : Set W` is a **Weyl isometry** when
`δ (α u) (α v) = u.1⁻¹ * v.1` for all `u, v : A₀`. -/
def IsWeylIsometryOn (_cs : CoxeterSystem M W) (δ : C → C → W) {A₀ : Set W}
    (α : A₀ → C) : Prop := ∀ u v : A₀, δ (α u) (α v) = u.val⁻¹ * v.val

/-- Definitional unfolding of `cs.IsWeylIsometryOn δ α`. -/
theorem isWeylIsometryOn_def (δ : C → C → W) {A₀ : Set W} (α : A₀ → C) :
    cs.IsWeylIsometryOn δ α = ∀ u v : A₀, δ (α u) (α v) = u.val⁻¹ * v.val := (rfl)

/-- Characterization of a Weyl isometry on a subset `A₀ : Set W`. -/
@[simp, grind =] theorem isWeylIsometryOn_iff {δ : C → C → W} {A₀ : Set W} {α : A₀ → C} :
    cs.IsWeylIsometryOn δ α ↔ ∀ u v : A₀, δ (α u) (α v) = u.val⁻¹ * v.val := Iff.rfl

/-- A map `α : W → C` is a **global Weyl isometry** when `δ (α u) (α v) = u⁻¹ * v` for all
`u, v : W`. -/
def IsWeylIsometry (_cs : CoxeterSystem M W) (δ : C → C → W) (α : W → C) : Prop :=
  ∀ u v : W, δ (α u) (α v) = u⁻¹ * v

/-- Definitional unfolding of `cs.IsWeylIsometry δ α`. -/
theorem isWeylIsometry_def (δ : C → C → W) (α : W → C) :
    cs.IsWeylIsometry δ α = ∀ u v : W, δ (α u) (α v) = u⁻¹ * v := (rfl)

/-- Characterization of a global Weyl isometry `α : W → C`. -/
@[simp, grind =] theorem isWeylIsometry_iff {δ : C → C → W} {α : W → C} :
    cs.IsWeylIsometry δ α ↔ ∀ u v : W, δ (α u) (α v) = u⁻¹ * v := Iff.rfl

/-- A subset `S : Set C` is an **apartment** of `(C, δ)` if `S = Set.range α` for some global Weyl
isometry `α : W → C`. -/
def IsApartment (δ : C → C → W) (S : Set C) : Prop :=
  ∃ α : W → C, cs.IsWeylIsometry δ α ∧ Set.range α = S

/-- Definitional unfolding of `cs.IsApartment δ S`. -/
theorem isApartment_def (δ : C → C → W) (S : Set C) :
    cs.IsApartment δ S = ∃ α : W → C, cs.IsWeylIsometry δ α ∧ Set.range α = S := (rfl)

/-- Characterization of apartments as images of global Weyl isometries `W → C`. -/
@[simp, grind =] theorem isApartment_iff {δ : C → C → W} {S : Set C} :
    cs.IsApartment δ S ↔ ∃ α : W → C, cs.IsWeylIsometry δ α ∧ Set.range α = S :=
  Iff.rfl

/-- The **centered apartment retraction** `ρ_{α, u₀} : C → C` sending `x` to
`α (u₀ * δ (α u₀) x)`. -/
def apartmentRetract (_cs : CoxeterSystem M W) (δ : C → C → W) (α : W → C)
    (u₀ : W) (x : C) : C := α (u₀ * δ (α u₀) x)

/-- Evaluation of the centered apartment retraction:
`cs.apartmentRetract δ α u₀ x = α (u₀ * δ (α u₀) x)`. -/
@[simp, grind =] theorem apartmentRetract_apply (δ : C → C → W) (α : W → C)
    (u₀ : W) (x : C) : cs.apartmentRetract δ α u₀ x = α (u₀ * δ (α u₀) x) := (rfl)

/-- A subset `K : Set C` is **geodesically convex** in `(C, δ)` if every chamber on any minimal
gallery between chambers of `K` belongs to `K`. -/
def IsGeodesicallyConvex (δ : C → C → W) (K : Set C) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃ω : List B⦄ ⦃γ : List C⦄,
    cs.IsGalleryChain δ ω x y γ → ω.length = cs.chamberDist δ x y → ∀ z ∈ γ, z ∈ K

/-- Definitional unfolding of `cs.IsGeodesicallyConvex δ K`. -/
theorem isGeodesicallyConvex_def (δ : C → C → W) (K : Set C) :
    cs.IsGeodesicallyConvex δ K = (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K →
      ∀ ⦃ω : List B⦄ ⦃γ : List C⦄, cs.IsGalleryChain δ ω x y γ →
        ω.length = cs.chamberDist δ x y → ∀ z ∈ γ, z ∈ K) := (rfl)

/-- Characterization of geodesic convexity via minimal galleries. -/
@[grind =] theorem isGeodesicallyConvex_iff {δ : C → C → W} {K : Set C} :
    cs.IsGeodesicallyConvex δ K ↔ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K →
      ∀ ⦃ω : List B⦄ ⦃γ : List C⦄, cs.IsGalleryChain δ ω x y γ →
        ω.length = cs.chamberDist δ x y → ∀ z ∈ γ, z ∈ K := Iff.rfl

/-- The **positive half-apartment** consisting of chambers `α w` with `ℓ(w) < ℓ(t * w)`. -/
def posHalfApartment (α : W → C) (t : W) : Set C :=
  α '' {w : W | cs.length w < cs.length (t * w)}

/-- Definitional unfolding of `cs.posHalfApartment α t`. -/
theorem posHalfApartment_def (α : W → C) (t : W) :
    cs.posHalfApartment α t = α '' {w : W | cs.length w < cs.length (t * w)} := (rfl)

/-- Membership in `cs.posHalfApartment α t` holds iff `x = α w` with `ℓ(w) < ℓ(t * w)`. -/
@[simp, grind =] theorem mem_posHalfApartment_iff {α : W → C} {t : W} {x : C} :
    x ∈ cs.posHalfApartment α t ↔ ∃ w : W, cs.length w < cs.length (t * w) ∧ α w = x :=
  Set.mem_image _ _ _

/-- The **negative half-apartment** consisting of chambers `α w` with `ℓ(t * w) < ℓ(w)`. -/
def negHalfApartment (α : W → C) (t : W) : Set C :=
  α '' {w : W | cs.length (t * w) < cs.length w}

/-- Definitional unfolding of `cs.negHalfApartment α t`. -/
theorem negHalfApartment_def (α : W → C) (t : W) :
    cs.negHalfApartment α t = α '' {w : W | cs.length (t * w) < cs.length w} := (rfl)

/-- Membership in `cs.negHalfApartment α t` holds iff `x = α w` with `ℓ(t * w) < ℓ(w)`. -/
@[simp, grind =] theorem mem_negHalfApartment_iff {α : W → C} {t : W} {x : C} :
    x ∈ cs.negHalfApartment α t ↔ ∃ w : W, cs.length (t * w) < cs.length w ∧ α w = x :=
  Set.mem_image _ _ _

/-- Two chambers `x, y : C` are **opposite** with respect to `w₀ : W` when `δ x y = w₀`. -/
def AreOpposite (_cs : CoxeterSystem M W) (δ : C → C → W) (w₀ : W) (x y : C) : Prop :=
  δ x y = w₀

/-- Definitional unfolding of `cs.AreOpposite δ w₀ x y`. -/
theorem areOpposite_def (δ : C → C → W) (w₀ : W) (x y : C) :
    cs.AreOpposite δ w₀ x y = (δ x y = w₀) := (rfl)

/-- Opposition `cs.AreOpposite δ w₀ x y` holds iff `δ x y = w₀`. -/
@[simp, grind =] theorem areOpposite_iff {δ : C → C → W} {w₀ : W} {x y : C} :
    cs.AreOpposite δ w₀ x y ↔ δ x y = w₀ := Iff.rfl

end Definitions

/-! ### 2. Gate projections onto parabolic `J`-residues -/

section ResidueGates

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- In any Weyl-distance building, a chamber `x` has at most one gate in any subset `R : Set C`. -/
theorem IsGate.unique {cs : CoxeterSystem M W} {δ : C → C → W} [cs.IsWeylBuilding δ]
    {R : Set C} {x g g' : C} (hg : cs.IsGate δ R x g) (hg' : cs.IsGate δ R x g') : g = g' := by
  have h1 := hg.chamberDist_eq hg'.mem; have h2 := hg'.chamberDist_eq hg.mem
  have hzero : cs.chamberDist δ g g' = 0 := by omega
  exact cs.chamberDist_eq_zero_iff.mp hzero

private lemma dist_mem_parabolic_of_mem_buildingResidue {δ : C → C → W} [cs.IsWeylBuilding δ]
    {J : Set B} {c x y : C} (hx : x ∈ cs.buildingResidue δ J c)
    (hy : y ∈ cs.buildingResidue δ J c) : δ x y ∈ cs.parabolic J := by
  have hx' : cs.ResidueEquiv δ J c x := cs.residueEquiv_iff.mpr (cs.mem_buildingResidue_iff.mp hx)
  have hy' : cs.ResidueEquiv δ J c y := cs.residueEquiv_iff.mpr (cs.mem_buildingResidue_iff.mp hy)
  exact cs.residueEquiv_iff.mp ((cs.equivalence_residueEquiv δ J).trans
    ((cs.equivalence_residueEquiv δ J).symm hx') hy')

private lemma dist_eq_mul_wordProd_of_isMinimalCosetRep {δ : C → C → W} [cs.IsWeylBuilding δ]
    {J : Set B} {x g y : C} (hu : cs.IsMinimalCosetRep J (δ x g))
    {ω : List B} {γ : List C} (hω : cs.IsReduced ω) (hωJ : ∀ i ∈ ω, i ∈ J)
    (hγ : cs.IsStrictGalleryChain δ ω g y γ) : δ x y = δ x g * cs.wordProd ω := by
  induction ω using List.reverseRecOn generalizing y γ with
  | nil => rcases (cs.isStrictGalleryChain_nil δ g y γ).mp hγ with ⟨-, rfl⟩; simp
  | append_singleton ω i ih =>
    obtain ⟨z, γ₁, tail₂, rfl, h₁, h₂⟩ := cs.isStrictGalleryChain_append_iff.mp hγ
    rcases (cs.isStrictGalleryChain_cons δ i [] z y (z :: tail₂)).mp h₂ with
      ⟨y', γ₂', -, hzy', hnil⟩
    rcases (cs.isStrictGalleryChain_nil δ y' y γ₂').mp hnil with ⟨-, rfl⟩
    have hω' : cs.IsReduced ω := by simpa [List.length_append] using hω.take ω.length
    have hω'J : ∀ j ∈ ω, j ∈ J := fun j hj ↦ hωJ j (List.mem_append_left [i] hj)
    have hiJ : i ∈ J := hωJ i (List.mem_append_right ω (List.mem_singleton.mpr rfl))
    have hxz : δ x z = δ x g * cs.wordProd ω := ih hω' hω'J h₁
    have hvi : ¬ cs.IsRightDescent (cs.wordProd ω) i := by
      rw [cs.not_isRightDescent_iff, ← cs.wordProd_concat, List.concat_eq_append,
        hω.eq, hω'.eq, List.length_append, List.length_singleton]
    have hnd : ¬ cs.IsRightDescent (δ x z) i :=
      hxz ▸ cs.not_isRightDescent_mul_of_isMinimalCosetRep hu (cs.wordProd_mem_parabolic hω'J)
        (cs.simple_mem_parabolic hiJ) hvi
    rw [IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnd
      (cs.simpleAdj_iff.mp hzy'), hxz, cs.wordProd_append, cs.wordProd_singleton, mul_assoc]

private lemma isGate_buildingResidue_of_isMinimalCosetRep {δ : C → C → W}
    [cs.IsWeylBuilding δ] {J : Set B} {c x g : C} (hg : g ∈ cs.buildingResidue δ J c)
    (hu : cs.IsMinimalCosetRep J (δ x g)) : cs.IsGate δ (cs.buildingResidue δ J c) x g := by
  refine ⟨hg, fun y hy ↦ ?_⟩
  have hgy : δ g y ∈ cs.parabolic J := cs.dist_mem_parabolic_of_mem_buildingResidue hg hy
  obtain ⟨ω, hωred, hωJ, hωprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hgy
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hωred hωprod
  have hdist : δ x y = δ x g * δ g y :=
    hωprod ▸ cs.dist_eq_mul_wordProd_of_isMinimalCosetRep hu hωred hωJ hγ
  refine ⟨hdist, ?_⟩
  rw [cs.chamberDist_def, cs.chamberDist_def, cs.chamberDist_def, hdist,
    cs.length_mul_of_isMinimalCosetRep hu hgy]

private lemma exists_isMinimalCosetRep_buildingResidue (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c x : C) :
    ∃ g ∈ cs.buildingResidue δ J c, cs.IsMinimalCosetRep J (δ x g) := by
  classical
  have hex : ∃ n : ℕ, ∃ g ∈ cs.buildingResidue δ J c, cs.chamberDist δ x g = n :=
    ⟨cs.chamberDist δ x c, c, cs.self_mem_buildingResidue δ J c, rfl⟩
  obtain ⟨g, hg, hgn⟩ := Nat.find_spec hex
  refine ⟨g, hg, cs.isMinimalCosetRep_iff.mpr fun i hi hd ↦ ?_⟩
  obtain ⟨z, hgz, hxz⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x g i
  have hz : z ∈ cs.buildingResidue δ J c := cs.mem_buildingResidue_iff.mpr <|
    cs.residueEquiv_iff.mp <| (cs.equivalence_residueEquiv δ J).trans
      (cs.residueEquiv_iff.mpr (cs.mem_buildingResidue_iff.mp hg))
      (cs.residueEquiv_iff.mpr (hgz ▸ cs.simple_mem_parabolic hi))
  have hle : cs.chamberDist δ x g ≤ cs.chamberDist δ x z := hgn ▸ Nat.find_le ⟨z, hz, rfl⟩
  have hdesc := cs.isRightDescent_iff.mp hd
  rw [cs.chamberDist_def, cs.chamberDist_def, hxz] at hle; omega

/-- **`W^J`-characterization of gates in `J`-residues**: `g` is a gate for `x` in
`cs.buildingResidue δ J c` if and only if `g ∈ cs.buildingResidue δ J c` and `δ x g` is a
`J`-minimal coset representative. -/
theorem isGate_buildingResidue_iff_isMinimalCosetRep {δ : C → C → W} [cs.IsWeylBuilding δ]
    {J : Set B} {c x g : C} :
    cs.IsGate δ (cs.buildingResidue δ J c) x g ↔
      g ∈ cs.buildingResidue δ J c ∧ cs.IsMinimalCosetRep J (δ x g) := by
  refine ⟨fun hg ↦ ⟨hg.mem, ?_⟩,
    fun ⟨hg, hu⟩ ↦ cs.isGate_buildingResidue_of_isMinimalCosetRep hg hu⟩
  obtain ⟨g₀, hg₀, hu₀⟩ := cs.exists_isMinimalCosetRep_buildingResidue δ J c x
  exact hg.unique (cs.isGate_buildingResidue_of_isMinimalCosetRep hg₀ hu₀) ▸ hu₀

/-- **Existence and uniqueness of gates in `J`-residues**: every chamber `x : C` admits a unique
gate in `cs.buildingResidue δ J c`. -/
theorem existsUnique_isGate_buildingResidue (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c x : C) : ∃! g : C, cs.IsGate δ (cs.buildingResidue δ J c) x g := by
  obtain ⟨g, hg, hu⟩ := cs.exists_isMinimalCosetRep_buildingResidue δ J c x
  have hgate := cs.isGate_buildingResidue_of_isMinimalCosetRep hg hu
  exact ⟨g, hgate, fun g' hg' ↦ hg'.unique hgate⟩

/-- Every parabolic `J`-residue `cs.buildingResidue δ J c` in a Weyl-distance building is gated. -/
theorem isGatedSet_buildingResidue (δ : C → C → W) [cs.IsWeylBuilding δ] (J : Set B) (c : C) :
    cs.IsGatedSet δ (cs.buildingResidue δ J c) :=
  cs.existsUnique_isGate_buildingResidue δ J c

/-- The **gate projection** `C → C` onto `cs.buildingResidue δ J c`, sending each chamber `x : C`
to its unique gate in `cs.buildingResidue δ J c`. -/
noncomputable def residueGateProj (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c x : C) : C :=
  (cs.existsUnique_isGate_buildingResidue δ J c x).choose

/-- `cs.residueGateProj δ J c x` is the gate for `x` in `cs.buildingResidue δ J c`. -/
theorem isGate_residueGateProj (δ : C → C → W) [cs.IsWeylBuilding δ] (J : Set B) (c x : C) :
    cs.IsGate δ (cs.buildingResidue δ J c) x (cs.residueGateProj δ J c x) :=
  (cs.existsUnique_isGate_buildingResidue δ J c x).choose_spec.1

/-- `cs.residueGateProj δ J c x` belongs to `cs.buildingResidue δ J c`. -/
theorem residueGateProj_mem_buildingResidue (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c x : C) : cs.residueGateProj δ J c x ∈ cs.buildingResidue δ J c :=
  (cs.isGate_residueGateProj δ J c x).mem

/-- `δ x (cs.residueGateProj δ J c x)` is a `J`-minimal coset representative. -/
theorem isMinimalCosetRep_dist_residueGateProj (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c x : C) : cs.IsMinimalCosetRep J (δ x (cs.residueGateProj δ J c x)) :=
  (cs.isGate_buildingResidue_iff_isMinimalCosetRep.mp (cs.isGate_residueGateProj δ J c x)).2

/-- `g = cs.residueGateProj δ J c x` if and only if `g` is a gate for `x` in the `J`-residue. -/
theorem eq_residueGateProj_iff {δ : C → C → W} [cs.IsWeylBuilding δ] {J : Set B} {c x g : C} :
    g = cs.residueGateProj δ J c x ↔ cs.IsGate δ (cs.buildingResidue δ J c) x g :=
  ⟨fun h ↦ h ▸ cs.isGate_residueGateProj δ J c x,
    (cs.existsUnique_isGate_buildingResidue δ J c x).choose_spec.2 g⟩

/-- Characterization of `cs.residueGateProj δ J c x` via `W^J`-minimality. -/
theorem residueGateProj_eq_iff {δ : C → C → W} [cs.IsWeylBuilding δ] {J : Set B} {c x g : C} :
    cs.residueGateProj δ J c x = g ↔
      g ∈ cs.buildingResidue δ J c ∧ cs.IsMinimalCosetRep J (δ x g) :=
  eq_comm.trans (cs.eq_residueGateProj_iff.trans cs.isGate_buildingResidue_iff_isMinimalCosetRep)

/-- For every `y ∈ cs.buildingResidue δ J c`, `δ x (cs.residueGateProj δ J c x)` equals
`cs.minimalCosetRep J (δ x y)`. -/
theorem dist_residueGateProj_eq_minimalCosetRep {δ : C → C → W} [cs.IsWeylBuilding δ]
    {J : Set B} {c x y : C} (hy : y ∈ cs.buildingResidue δ J c) :
    δ x (cs.residueGateProj δ J c x) = cs.minimalCosetRep J (δ x y) := by
  refine cs.eq_minimalCosetRep_iff.mpr ⟨cs.isMinimalCosetRep_dist_residueGateProj δ J c x, ?_⟩
  have hgy := cs.dist_mem_parabolic_of_mem_buildingResidue
    (cs.residueGateProj_mem_buildingResidue δ J c x) hy
  rw [(cs.isGate_residueGateProj δ J c x).dist_eq hy, mul_inv_rev, mul_assoc, inv_mul_cancel,
    mul_one]
  exact inv_mem hgy

/-- **Bruhat minimization**: `δ x (cs.residueGateProj δ J c x)` lies below `δ x y` in the Bruhat
order for every `y ∈ cs.buildingResidue δ J c`. -/
theorem bruhatLE_dist_residueGateProj {δ : C → C → W} [cs.IsWeylBuilding δ]
    {J : Set B} {c x y : C} (hy : y ∈ cs.buildingResidue δ J c) :
    cs.BruhatLE (δ x (cs.residueGateProj δ J c x)) (δ x y) := by
  refine RightWeakLE.bruhatLE (cs.rightWeakLE_iff.mpr ?_)
  have hg := cs.isGate_residueGateProj δ J c x
  have hdist := hg.dist_eq hy; have hlen := hg.chamberDist_eq hy
  rw [hdist, inv_mul_cancel_left]
  rw [cs.chamberDist_def, cs.chamberDist_def, cs.chamberDist_def, hdist] at hlen
  exact hlen.symm

/-- **Metric minimization**: `cs.residueGateProj δ J c x` minimizes `cs.chamberDist δ x` over
`cs.buildingResidue δ J c`. -/
theorem chamberDist_residueGateProj_le {δ : C → C → W} [cs.IsWeylBuilding δ]
    {J : Set B} {c x y : C} (hy : y ∈ cs.buildingResidue δ J c) :
    cs.chamberDist δ x (cs.residueGateProj δ J c x) ≤ cs.chamberDist δ x y := by
  rw [cs.chamberDist_def, cs.chamberDist_def]
  exact (cs.bruhatLE_dist_residueGateProj (x := x) hy).length_le

/-- Equality `cs.chamberDist δ x (cs.residueGateProj δ J c x) = cs.chamberDist δ x y` for
`y ∈ cs.buildingResidue δ J c` holds if and only if `y = cs.residueGateProj δ J c x`. -/
theorem chamberDist_eq_chamberDist_residueGateProj_iff {δ : C → C → W} [cs.IsWeylBuilding δ]
    {J : Set B} {c x y : C} (hy : y ∈ cs.buildingResidue δ J c) :
    cs.chamberDist δ x (cs.residueGateProj δ J c x) = cs.chamberDist δ x y ↔
      y = cs.residueGateProj δ J c x := by
  have hadd := (cs.isGate_residueGateProj δ J c x).chamberDist_eq hy
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hzero : cs.chamberDist δ (cs.residueGateProj δ J c x) y = 0 := by omega
  exact (cs.chamberDist_eq_zero_iff.mp hzero).symm

/-- Equality `δ x (cs.residueGateProj δ J c x) = δ x y` for `y ∈ cs.buildingResidue δ J c`
holds if and only if `y = cs.residueGateProj δ J c x`. -/
theorem dist_eq_dist_residueGateProj_iff {δ : C → C → W} [cs.IsWeylBuilding δ]
    {J : Set B} {c x y : C} (hy : y ∈ cs.buildingResidue δ J c) :
    δ x (cs.residueGateProj δ J c x) = δ x y ↔ y = cs.residueGateProj δ J c x := by
  refine ⟨fun h ↦ (cs.chamberDist_eq_chamberDist_residueGateProj_iff hy).mp ?_,
    fun h ↦ h ▸ rfl⟩
  rw [cs.chamberDist_def, cs.chamberDist_def, h]

/-- Gate projection onto `cs.buildingResidue δ J c` fixes every chamber of the residue. -/
theorem residueGateProj_of_mem {δ : C → C → W} [cs.IsWeylBuilding δ] {J : Set B} {c y : C}
    (hy : y ∈ cs.buildingResidue δ J c) : cs.residueGateProj δ J c y = y :=
  cs.residueGateProj_eq_iff.mpr ⟨hy, (cs.dist_self δ y).symm ▸ cs.isMinimalCosetRep_one J⟩

/-- Gate projection onto a parabolic `J`-residue is idempotent. -/
@[simp] theorem residueGateProj_idem (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c x : C) :
    cs.residueGateProj δ J c (cs.residueGateProj δ J c x) = cs.residueGateProj δ J c x :=
  cs.residueGateProj_of_mem (cs.residueGateProj_mem_buildingResidue δ J c x)

private lemma chamberDist_residueGateProj_le_one_of_simple {δ : C → C → W}
    [cs.IsWeylBuilding δ] {J : Set B} {c x x' : C} {i : B} (hxx' : δ x x' = cs.simple i) :
    cs.chamberDist δ (cs.residueGateProj δ J c x) (cs.residueGateProj δ J c x') ≤ 1 := by
  let g := cs.residueGateProj δ J c x
  let g' := cs.residueGateProj δ J c x'
  change cs.chamberDist δ g g' ≤ 1
  by_cases hgg' : g = g'; · rw [hgg']; simp
  have hu := cs.isMinimalCosetRep_dist_residueGateProj δ J c x
  have hu' := cs.isMinimalCosetRep_dist_residueGateProj δ J c x'
  have hg_mem := cs.residueGateProj_mem_buildingResidue δ J c x
  have hg'_mem := cs.residueGateProj_mem_buildingResidue δ J c x'
  have hv := cs.dist_mem_parabolic_of_mem_buildingResidue hg_mem hg'_mem
  have hv_pos : 0 < cs.length (δ g g') := by
    have hne0 : cs.chamberDist δ g g' ≠ 0 := mt cs.chamberDist_eq_zero_iff.mp hgg'
    rw [cs.chamberDist_def] at hne0; omega
  have hxg' : δ x g' = δ x g * δ g g' := (cs.isGate_residueGateProj δ J c x).dist_eq hg'_mem
  have hx'g : δ x' g = δ x' g' * (δ g g')⁻¹ := by
    rw [(cs.isGate_residueGateProj δ J c x').dist_eq hg_mem, cs.dist_symm δ g g']
  have hlen1 : cs.length (δ x g * δ g g') = cs.length (δ x g) + cs.length (δ g g') :=
    cs.length_mul_of_isMinimalCosetRep hu hv
  have hlen2 : cs.length (δ x' g' * (δ g g')⁻¹) =
      cs.length (δ x' g') + cs.length (δ g g') := by
    rw [cs.length_mul_of_isMinimalCosetRep hu' (inv_mem hv), cs.length_inv]
  have hstep1 : δ x g * δ g g' = cs.simple i * δ x' g' := by
    rcases cs.dist_step_left (z := g') hxx' with hmul | heq; · rwa [hxg'] at hmul
    exfalso
    have heq1 : δ x g * δ g g' = δ x' g' := hxg'.symm.trans heq
    have heq2 : δ x' g' * (δ g g')⁻¹ = δ x g := by rw [← heq1, mul_inv_cancel_right]
    rw [heq1] at hlen1; rw [heq2] at hlen2; omega
  have hstep2 : δ x' g' * (δ g g')⁻¹ = cs.simple i * δ x g := by
    rcases cs.dist_step_left (z := g) (cs.simpleAdj_symm hxx') with hmul | heq
    · rwa [hx'g] at hmul
    exfalso
    have heq2 : δ x' g' * (δ g g')⁻¹ = δ x g := hx'g.symm.trans heq
    have heq1 : δ x g * δ g g' = δ x' g' := by rw [← heq2, inv_mul_cancel_right]
    rw [heq1] at hlen1; rw [heq2] at hlen2; omega
  have hle1 : cs.length (δ x g * δ g g') ≤ 1 + cs.length (δ x' g') := by
    rw [hstep1, ← cs.length_simple i]; exact cs.length_mul_le (cs.simple i) (δ x' g')
  have hle2 : cs.length (δ x' g' * (δ g g')⁻¹) ≤ 1 + cs.length (δ x g) := by
    rw [hstep2, ← cs.length_simple i]; exact cs.length_mul_le (cs.simple i) (δ x g)
  rw [cs.chamberDist_def]; omega

/-- **`1`-Lipschitz continuity of gate projections**: `cs.residueGateProj δ J c` is `1`-Lipschitz
with respect to `cs.chamberDist δ`. -/
theorem chamberDist_residueGateProj_le_chamberDist (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c x x' : C) :
    cs.chamberDist δ (cs.residueGateProj δ J c x) (cs.residueGateProj δ J c x') ≤
      cs.chamberDist δ x x' := by
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ x x')
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
  rw [cs.chamberDist_eq_length_of_isStrictGalleryChain_of_isReduced hω hγ]
  clear hω hprod
  induction ω generalizing x γ with
  | nil => rcases (cs.isStrictGalleryChain_nil δ x x' γ).mp hγ with ⟨-, rfl⟩; simp
  | cons i ω ih =>
    rcases (cs.isStrictGalleryChain_cons δ i ω x x' γ).mp hγ with ⟨z, γ', -, hxz, hγ'⟩
    calc
      cs.chamberDist δ (cs.residueGateProj δ J c x) (cs.residueGateProj δ J c x')
        ≤ cs.chamberDist δ (cs.residueGateProj δ J c x) (cs.residueGateProj δ J c z) +
            cs.chamberDist δ (cs.residueGateProj δ J c z) (cs.residueGateProj δ J c x') :=
          cs.chamberDist_triangle δ _ _ _
      _ ≤ 1 + ω.length := Nat.add_le_add
          (cs.chamberDist_residueGateProj_le_one_of_simple (cs.simpleAdj_iff.mp hxz))
          (ih z γ' hγ')
      _ = (i :: ω).length := by simp [Nat.add_comm]

end ResidueGates

/-! ### 3. Apartments, centered retractions, half-apartments, and spherical opposition -/

section ApartmentsAndOpposition

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- Every Weyl isometry `α : A₀ → C` into `(C, δ)` is injective. -/
theorem IsWeylIsometryOn.injective {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] {A₀ : Set W} {α : A₀ → C} (hα : cs.IsWeylIsometryOn δ α) :
    Function.Injective α := fun u v huv ↦ Subtype.ext <| inv_mul_eq_one.mp <| by
  rw [← hα u v, huv, cs.dist_self δ (α v)]

/-- Every Weyl isometry `α : A₀ → C` intertwines `cs.chamberDist δ` with `ℓ(u⁻¹ * v)`. -/
theorem IsWeylIsometryOn.chamberDist_eq {cs : CoxeterSystem M W} {δ : C → C → W}
    {A₀ : Set W} {α : A₀ → C} (hα : cs.IsWeylIsometryOn δ α) (u v : A₀) :
    cs.chamberDist δ (α u) (α v) = cs.length (u.val⁻¹ * v.val) := by
  rw [cs.chamberDist_def, hα u v]

/-- Every global Weyl isometry `α : W → C` into `(C, δ)` is injective. -/
theorem IsWeylIsometry.injective {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] {α : W → C} (hα : cs.IsWeylIsometry δ α) :
    Function.Injective α := fun u v huv ↦ inv_mul_eq_one.mp <| by
  rw [← hα u v, huv, cs.dist_self δ (α v)]

/-- Every global Weyl isometry `α : W → C` maps `cs.chamberDist δ` to `ℓ(u⁻¹ * v)`. -/
theorem IsWeylIsometry.chamberDist_eq {cs : CoxeterSystem M W} {δ : C → C → W}
    {α : W → C} (hα : cs.IsWeylIsometry δ α) (u v : W) :
    cs.chamberDist δ (α u) (α v) = cs.length (u⁻¹ * v) := by
  rw [cs.chamberDist_def, hα u v]

/-- The image `Set.range α` of any global Weyl isometry `α : W → C` is an apartment. -/
theorem IsWeylIsometry.isApartment_range {cs : CoxeterSystem M W} {δ : C → C → W}
    {α : W → C} (hα : cs.IsWeylIsometry δ α) : cs.IsApartment δ (Set.range α) := ⟨α, hα, rfl⟩

private def wordWalk (cs : CoxeterSystem M W) (u : W) : List B → List W
  | [] => [u]
  | i :: ω => u :: wordWalk cs (u * cs.simple i) ω

private lemma isStrictGalleryChain_map_wordWalk {δ : C → C → W} {α : W → C}
    (hα : cs.IsWeylIsometry δ α) (u : W) (ω : List B) :
    cs.IsStrictGalleryChain δ ω (α u) (α (u * cs.wordProd ω)) ((wordWalk cs u ω).map α) := by
  induction ω generalizing u with
  | nil =>
    rw [wordWalk, List.map_singleton, cs.wordProd_nil, mul_one, cs.isStrictGalleryChain_nil]
    exact ⟨rfl, rfl⟩
  | cons i ω ih =>
    rw [wordWalk, List.map_cons, cs.wordProd_cons, ← mul_assoc, cs.isStrictGalleryChain_cons]
    refine ⟨α (u * cs.simple i), (wordWalk cs (u * cs.simple i) ω).map α, rfl, ?_,
      ih (u * cs.simple i)⟩
    rw [cs.simpleAdj_iff, hα u (u * cs.simple i), inv_mul_cancel_left]

private lemma mem_wordWalk_iff_exists_take (u : W) (ω : List B) {w : W} :
    w ∈ wordWalk cs u ω → ∃ k ≤ ω.length, w = u * cs.wordProd (ω.take k) := by
  induction ω generalizing u with
  | nil => rw [wordWalk, List.mem_singleton]; rintro rfl; exact ⟨0, le_rfl, by simp⟩
  | cons i ω ih =>
    rw [wordWalk, List.mem_cons]
    rintro (rfl | hw); · exact ⟨0, Nat.zero_le _, by simp⟩
    obtain ⟨k, hk, rfl⟩ := ih (u * cs.simple i) hw
    exact ⟨k + 1, Nat.succ_le_succ hk, by rw [List.take_succ_cons, cs.wordProd_cons, mul_assoc]⟩

private lemma gallery_eq_map_wordWalk_of_length_eq {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) {u v : W} {ω : List B} {γ : List C}
    (hγ : cs.IsGalleryChain δ ω (α u) (α v) γ)
    (hlen : ω.length = cs.chamberDist δ (α u) (α v)) :
    cs.IsReduced ω ∧ cs.wordProd ω = u⁻¹ * v ∧ γ = (wordWalk cs u ω).map α := by
  have hbruhat : cs.BruhatLE (u⁻¹ * v) (cs.demazureProd ω) :=
    hα u v ▸ cs.bruhatLE_demazureProd_of_isGalleryChain hγ
  have hlen_uv : ω.length = cs.length (u⁻¹ * v) := hlen.trans (hα.chamberDist_eq u v)
  have hlen_le1 := hbruhat.length_le; have hlen_le2 := cs.length_demazureProd_le ω
  have hω : cs.IsReduced ω := cs.length_demazureProd_eq_length_iff.mp (by omega)
  have hdem : u⁻¹ * v = cs.demazureProd ω := by
    by_contra hne; have := hbruhat.length_lt_of_ne hne; omega
  have hprod : cs.wordProd ω = u⁻¹ * v :=
    (cs.demazureProd_eq_wordProd_of_isReduced hω).symm.trans hdem.symm
  have hwalk : cs.IsGalleryChain δ ω (α u) (α v) ((wordWalk cs u ω).map α) := by
    have hv : u * cs.wordProd ω = v := by rw [hprod, mul_inv_cancel_left]
    exact hv ▸ (cs.isStrictGalleryChain_map_wordWalk hα u ω).isGalleryChain
  exact ⟨hω, hprod, (cs.existsUnique_galleryChain_of_isReduced hω
    (hprod.trans (hα u v).symm)).unique hγ hwalk⟩

/-- **Geodesic convexity of Weyl-isometric apartments**: `Set.range α` is geodesically convex in
`(C, δ)` for every global Weyl isometry `α : W → C`. -/
theorem IsWeylIsometry.isGeodesicallyConvex_range {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] {α : W → C} (hα : cs.IsWeylIsometry δ α) :
    cs.IsGeodesicallyConvex δ (Set.range α) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ ω γ hγ hlen z hz
  obtain ⟨-, -, rfl⟩ := cs.gallery_eq_map_wordWalk_of_length_eq hα hγ hlen
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz; exact ⟨w, rfl⟩

/-- Every apartment `A` in `(C, δ)` is geodesically convex. -/
theorem IsApartment.isGeodesicallyConvex {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] {A : Set C} (hA : cs.IsApartment δ A) :
    cs.IsGeodesicallyConvex δ A := by
  obtain ⟨α, hα, rfl⟩ := hA; exact hα.isGeodesicallyConvex_range

/-- Every value of `cs.apartmentRetract δ α u₀` belongs to `Set.range α`. -/
theorem apartmentRetract_mem_range (δ : C → C → W) (α : W → C) (u₀ : W) (x : C) :
    cs.apartmentRetract δ α u₀ x ∈ Set.range α := ⟨u₀ * δ (α u₀) x, rfl⟩

/-- `cs.apartmentRetract δ α u₀` fixes every chamber in `Set.range α`. -/
theorem apartmentRetract_apply_of_mem_range {δ : C → C → W} {α : W → C}
    (hα : cs.IsWeylIsometry δ α) (u₀ : W) {z : C} (hz : z ∈ Set.range α) :
    cs.apartmentRetract δ α u₀ z = z := by
  obtain ⟨w, rfl⟩ := hz; rw [cs.apartmentRetract_apply, hα u₀ w, mul_inv_cancel_left]

/-- The image of `cs.apartmentRetract δ α u₀` equals `Set.range α`. -/
theorem range_apartmentRetract {δ : C → C → W} {α : W → C} (hα : cs.IsWeylIsometry δ α)
    (u₀ : W) : Set.range (cs.apartmentRetract δ α u₀) = Set.range α :=
  Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact cs.apartmentRetract_mem_range δ α u₀ x)
    fun z hz ↦ ⟨z, cs.apartmentRetract_apply_of_mem_range hα u₀ hz⟩

/-- Centered apartment retraction is idempotent. -/
theorem apartmentRetract_idem {δ : C → C → W} {α : W → C} (hα : cs.IsWeylIsometry δ α)
    (u₀ : W) (x : C) : cs.apartmentRetract δ α u₀ (cs.apartmentRetract δ α u₀ x) =
      cs.apartmentRetract δ α u₀ x :=
  cs.apartmentRetract_apply_of_mem_range hα u₀ (cs.apartmentRetract_mem_range δ α u₀ x)

/-- Centered apartment retraction preserves Weyl distance from the center chamber `α u₀`. -/
theorem dist_center_apartmentRetract {δ : C → C → W} {α : W → C}
    (hα : cs.IsWeylIsometry δ α) (u₀ : W) (x : C) :
    δ (α u₀) (cs.apartmentRetract δ α u₀ x) = δ (α u₀) x := by
  rw [cs.apartmentRetract_apply, hα u₀ (u₀ * δ (α u₀) x), inv_mul_cancel_left]

/-- `cs.apartmentRetract δ α u₀ x` is the unique chamber `z ∈ Set.range α` satisfying
`δ (α u₀) z = δ (α u₀) x`. -/
theorem existsUnique_mem_range_dist_eq {δ : C → C → W} {α : W → C}
    (hα : cs.IsWeylIsometry δ α) (u₀ : W) (x : C) :
    ∃! z : C, z ∈ Set.range α ∧ δ (α u₀) z = δ (α u₀) x := by
  refine ⟨cs.apartmentRetract δ α u₀ x,
    ⟨cs.apartmentRetract_mem_range δ α u₀ x,
      cs.dist_center_apartmentRetract hα u₀ x⟩, ?_⟩
  rintro _ ⟨⟨v, rfl⟩, hv⟩
  rw [hα u₀ v] at hv; rw [cs.apartmentRetract_apply, ← hv, mul_inv_cancel_left]

/-- **Parametrization independence of centered apartment retractions**: `cs.apartmentRetract`
depends only on the apartment `Set.range α` and the center chamber `α u₀`. -/
theorem apartmentRetract_eq_of_range_eq {δ : C → C → W} {α β : W → C}
    (hα : cs.IsWeylIsometry δ α) (hβ : cs.IsWeylIsometry δ β) {u₀ v₀ : W}
    (hrange : Set.range α = Set.range β) (hc : α u₀ = β v₀) :
    cs.apartmentRetract δ α u₀ = cs.apartmentRetract δ β v₀ := by
  funext x
  refine ((cs.existsUnique_mem_range_dist_eq hα u₀ x).unique
    ⟨cs.apartmentRetract_mem_range δ α u₀ x, cs.dist_center_apartmentRetract hα u₀ x⟩
    ⟨hrange.symm ▸ cs.apartmentRetract_mem_range δ β v₀ x, ?_⟩)
  rw [hc, cs.dist_center_apartmentRetract hβ v₀ x]

private lemma isGalleryChain_map_apartmentRetract {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) (u₀ : W) {ω : List B} {x y : C} {γ : List C}
    (hγ : cs.IsStrictGalleryChain δ ω x y γ) :
    cs.IsGalleryChain δ ω (cs.apartmentRetract δ α u₀ x) (cs.apartmentRetract δ α u₀ y)
      (γ.map (cs.apartmentRetract δ α u₀)) := by
  induction ω generalizing x γ with
  | nil => rcases (cs.isStrictGalleryChain_nil δ x y γ).mp hγ with ⟨rfl, rfl⟩; simp
  | cons i ω ih =>
    rcases (cs.isStrictGalleryChain_cons δ i ω x y γ).mp hγ with ⟨z, γ', rfl, hxz, hγ'⟩
    rw [List.map_cons, cs.isGalleryChain_cons]
    refine ⟨cs.apartmentRetract δ α u₀ z,
      γ'.map (cs.apartmentRetract δ α u₀), rfl, ?_, ih hγ'⟩
    rw [cs.panelEquiv_iff, cs.apartmentRetract_apply, cs.apartmentRetract_apply,
      hα (u₀ * δ (α u₀) x) (u₀ * δ (α u₀) z),
      mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rcases IsWeylBuilding.dist_step_right (cs := cs) (x := α u₀) (cs.simpleAdj_iff.mp hxz) with
      hmul | heq
    · right; rw [hmul, inv_mul_cancel_left]
    · left; rw [heq, inv_mul_cancel]

/-- **Bruhat contraction of centered apartment retractions**: the retracted Weyl distance lies
below `δ x y` in the Bruhat order. -/
theorem bruhatLE_dist_apartmentRetract {δ : C → C → W} [cs.IsWeylBuilding δ] {α : W → C}
    (hα : cs.IsWeylIsometry δ α) (u₀ : W) (x y : C) :
    cs.BruhatLE (δ (cs.apartmentRetract δ α u₀ x)
      (cs.apartmentRetract δ α u₀ y)) (δ x y) := by
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ x y)
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
  have hbruhat := cs.bruhatLE_demazureProd_of_isGalleryChain
    (cs.isGalleryChain_map_apartmentRetract hα u₀ hγ)
  rwa [cs.demazureProd_eq_wordProd_of_isReduced hω, ← hprod] at hbruhat

/-- **`1`-Lipschitz contraction of centered apartment retractions** in the gallery metric. -/
theorem chamberDist_apartmentRetract_le {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) (u₀ : W) (x y : C) :
    cs.chamberDist δ (cs.apartmentRetract δ α u₀ x) (cs.apartmentRetract δ α u₀ y) ≤
      cs.chamberDist δ x y := by
  rw [cs.chamberDist_def, cs.chamberDist_def]
  exact (cs.bruhatLE_dist_apartmentRetract hα u₀ x y).length_le

/-- For any reflection `t`, the positive and negative half-apartments cover `Set.range α`. -/
theorem posHalfApartment_union_negHalfApartment (α : W → C) {t : W} (ht : cs.IsReflection t) :
    cs.posHalfApartment α t ∪ cs.negHalfApartment α t = Set.range α := by
  ext x; simp only [cs.mem_posHalfApartment_iff, cs.mem_negHalfApartment_iff, Set.mem_union,
    Set.mem_range]
  refine ⟨fun h ↦ h.elim (fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩)
    fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  exact (lt_or_gt_of_ne (ht.length_mul_right_ne w)).elim (fun h ↦ Or.inr ⟨w, h, hw⟩)
    fun h ↦ Or.inl ⟨w, h, hw⟩

/-- For any global Weyl isometry `α : W → C`, `cs.posHalfApartment α t` and
`cs.negHalfApartment α t` are disjoint. -/
theorem disjoint_posHalfApartment_negHalfApartment {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) (t : W) :
    Disjoint (cs.posHalfApartment α t) (cs.negHalfApartment α t) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨w₁, hw₁, rfl⟩ := cs.mem_posHalfApartment_iff.mp hx₁
  obtain ⟨w₂, hw₂, heq⟩ := cs.mem_negHalfApartment_iff.mp hx₂
  exact lt_asymm hw₁ (hα.injective heq ▸ hw₂)

/-- Every positive half-apartment determined by a reflection `t` is nonempty (`α 1 ∈ Φ⁺`). -/
theorem nonempty_posHalfApartment (α : W → C) {t : W} (ht : cs.IsReflection t) :
    (cs.posHalfApartment α t).Nonempty :=
  ⟨α 1, cs.mem_posHalfApartment_iff.mpr
    ⟨1, by rw [mul_one, cs.length_one]; exact ht.odd_length.pos, rfl⟩⟩

/-- Every negative half-apartment determined by a reflection `t` is nonempty (`α t ∈ Φ⁻`). -/
theorem nonempty_negHalfApartment (α : W → C) {t : W} (ht : cs.IsReflection t) :
    (cs.negHalfApartment α t).Nonempty :=
  ⟨α t, cs.mem_negHalfApartment_iff.mpr
    ⟨t, by rw [ht.mul_self, cs.length_one]; exact ht.odd_length.pos, rfl⟩⟩

/-- Left multiplication by a reflection `t` exchanges `cs.posHalfApartment α t` and
`cs.negHalfApartment α t`. -/
theorem apply_mul_mem_negHalfApartment_iff {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) {t : W} (ht : cs.IsReflection t) (w : W) :
    α (t * w) ∈ cs.negHalfApartment α t ↔ α w ∈ cs.posHalfApartment α t := by
  rw [cs.mem_negHalfApartment_iff, cs.mem_posHalfApartment_iff]
  refine ⟨fun ⟨w', hw', heq⟩ ↦ ⟨w, ?_, rfl⟩,
    fun ⟨w', hw', heq⟩ ↦ ⟨t * w, ?_, rfl⟩⟩
  · have hw_eq : w' = t * w := hα.injective heq
    subst hw_eq; rwa [← mul_assoc, ht.mul_self, one_mul] at hw'
  · have hw_eq : w' = w := hα.injective heq
    subst hw_eq; rwa [← mul_assoc, ht.mul_self, one_mul]

private lemma length_lt_length_mul_iff_notMem_leftInversions {t : W} (ht : cs.IsReflection t)
    (w : W) : cs.length w < cs.length (t * w) ↔ t ∉ cs.leftInversions w := by
  rw [cs.mem_leftInversions]
  refine ⟨fun hlt hinv ↦ lt_asymm hlt hinv.2, fun hnot ↦ ?_⟩
  rcases lt_or_gt_of_ne (ht.length_mul_right_ne w) with hlt | hgt
  · exact False.elim (hnot ⟨ht, hlt⟩)
  · exact hgt

/-- **Geodesic convexity of positive half-apartments**: for any global Weyl isometry `α : W → C`
and any reflection `t`, `cs.posHalfApartment α t` is geodesically convex in `(C, δ)`. -/
theorem isGeodesicallyConvex_posHalfApartment {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) {t : W} (ht : cs.IsReflection t) :
    cs.IsGeodesicallyConvex δ (cs.posHalfApartment α t) := by
  intro x hx y hy ω γ hγ hlen z hz
  obtain ⟨u, hu_lt, rfl⟩ := cs.mem_posHalfApartment_iff.mp hx
  obtain ⟨v, hv_lt, rfl⟩ := cs.mem_posHalfApartment_iff.mp hy
  have hu := (cs.length_lt_length_mul_iff_notMem_leftInversions ht u).mp hu_lt
  have hv := (cs.length_lt_length_mul_iff_notMem_leftInversions ht v).mp hv_lt
  obtain ⟨hω, hprod, rfl⟩ := cs.gallery_eq_map_wordWalk_of_length_eq hα hγ hlen
  obtain ⟨w, hw_walk, rfl⟩ := List.mem_map.mp hz
  obtain ⟨k, -, rfl⟩ := cs.mem_wordWalk_iff_exists_take u ω hw_walk
  set zk := cs.wordProd (ω.take k)
  have hzk_le : cs.RightWeakLE zk (u⁻¹ * v) := by
    refine cs.rightWeakLE_iff_exists_isReduced_append.mpr
      ⟨ω.take k, ω.drop k, ?_, rfl, ?_⟩ <;> rwa [List.take_append_drop]
  have hsub := cs.rightWeakLE_iff_leftInversions_subset.mp hzk_le
  have hnot_uzk : t ∉ cs.leftInversions (u * zk) := by
    rw [cs.leftInversions_mul]; intro hmem
    have himg : t ∈ (fun r ↦ u * r * u⁻¹) '' cs.leftInversions zk :=
      hmem.elim (fun h ↦ False.elim (hu h.1)) And.left
    have hv_eq : cs.leftInversions v = symmDiff (cs.leftInversions u)
        ((fun r ↦ u * r * u⁻¹) '' cs.leftInversions (u⁻¹ * v)) := by
      simpa [mul_inv_cancel_left] using cs.leftInversions_mul u (u⁻¹ * v)
    exact hv (hv_eq ▸ Or.inr ⟨Set.image_mono hsub himg, hu⟩)
  exact cs.mem_posHalfApartment_iff.mpr
    ⟨u * zk, (cs.length_lt_length_mul_iff_notMem_leftInversions ht (u * zk)).mpr hnot_uzk, rfl⟩

/-- **Geodesic convexity of negative half-apartments**: for any global Weyl isometry `α : W → C`
and any reflection `t`, `cs.negHalfApartment α t` is geodesically convex in `(C, δ)`. -/
theorem isGeodesicallyConvex_negHalfApartment {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) {t : W} (ht : cs.IsReflection t) :
    cs.IsGeodesicallyConvex δ (cs.negHalfApartment α t) := by
  let β : W → C := fun w ↦ α (t * w)
  have hβ : cs.IsWeylIsometry δ β := fun u v ↦ by
    rw [hα (t * u) (t * v), mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have heq : cs.negHalfApartment α t = cs.posHalfApartment β t := by
    ext x; simp only [cs.mem_negHalfApartment_iff, cs.mem_posHalfApartment_iff, β]
    refine ⟨fun ⟨w, hw, hx⟩ ↦ ⟨t * w, ?_, ?_⟩,
      fun ⟨w, hw, hx⟩ ↦ ⟨t * w, ?_, hx⟩⟩ <;>
      rwa [← mul_assoc, ht.mul_self, one_mul]
  exact heq ▸ cs.isGeodesicallyConvex_posHalfApartment hβ ht

/-- Opposition with respect to a longest element `w₀` is symmetric. -/
theorem areOpposite_symm {δ : C → C → W} [cs.IsWeylBuilding δ] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) {x y : C} (h : cs.AreOpposite δ w₀ x y) :
    cs.AreOpposite δ w₀ y x := by
  rw [cs.areOpposite_iff] at h ⊢; rw [cs.dist_symm δ x y, h, hw₀.inv_eq]

private lemma mem_range_and_areOpposite_iff {δ : C → C → W} {α : W → C}
    (hα : cs.IsWeylIsometry δ α) (w₀ u : W) {y : C} :
    y ∈ Set.range α ∧ cs.AreOpposite δ w₀ (α u) y ↔ y = α (u * w₀) := by
  refine ⟨?_, fun hy ↦ ⟨⟨u * w₀, hy.symm⟩, ?_⟩⟩
  · rintro ⟨⟨v, rfl⟩, hop⟩
    rw [cs.areOpposite_iff, hα u v, inv_mul_eq_iff_eq_mul] at hop; rw [hop]
  · rw [hy, cs.areOpposite_iff, hα u (u * w₀), inv_mul_cancel_left]

/-- **Existence and uniqueness of opposite chambers in an apartment**: in `Set.range α`, `α u` has
a unique `w₀`-opposite chamber, namely `α (u * w₀)`. -/
theorem existsUnique_mem_apartment_areOpposite {δ : C → C → W} {α : W → C}
    (hα : cs.IsWeylIsometry δ α) (w₀ u : W) :
    ∃! y : C, y ∈ Set.range α ∧ cs.AreOpposite δ w₀ (α u) y :=
  ⟨α (u * w₀), (cs.mem_range_and_areOpposite_iff hα w₀ u).mpr rfl,
    fun _ hy ↦ (cs.mem_range_and_areOpposite_iff hα w₀ u).mp hy⟩

/-- If an apartment `A` contains opposite chambers `x, y ∈ A` with respect to a longest element
`w₀`, then every chamber `z ∈ A` satisfies `d(x, z) + d(z, y) = ℓ(w₀)`. -/
theorem chamberDist_add_chamberDist_of_isApartment_of_areOpposite {δ : C → C → W} {w₀ : W}
    (hw₀ : cs.IsLongest w₀) {A : Set C} (hA : cs.IsApartment δ A)
    {x y z : C} (hx : x ∈ A) (hy : y ∈ A) (hop : cs.AreOpposite δ w₀ x y) (hz : z ∈ A) :
    cs.chamberDist δ x z + cs.chamberDist δ z y = cs.length w₀ := by
  obtain ⟨α, hα, rfl⟩ := hA; obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hz
  have hy_eq : y = α (u * w₀) := (cs.mem_range_and_areOpposite_iff hα w₀ u).mp ⟨hy, hop⟩
  subst hy_eq; rw [hα.chamberDist_eq u v, hα.chamberDist_eq v (u * w₀)]
  have hmul : v⁻¹ * (u * w₀) = (u⁻¹ * v)⁻¹ * w₀ := by simp [mul_assoc]
  rw [hmul, ← cs.length_inv (u⁻¹ * v), add_comm]
  exact hw₀.length_mul_add_length (u⁻¹ * v)⁻¹

private lemma snd_mem_of_isStrictGalleryChain {δ : C → C → W} {ω : List B} {x y : C}
    {γ : List C} (hγ : cs.IsStrictGalleryChain δ ω x y γ) : y ∈ γ := by
  induction ω generalizing x γ with
  | nil => rcases (cs.isStrictGalleryChain_nil δ x y γ).mp hγ with ⟨rfl, rfl⟩; simp
  | cons i ω ih =>
    rcases (cs.isStrictGalleryChain_cons δ i ω x y γ).mp hγ with ⟨z, γ', rfl, -, hγ'⟩
    exact List.mem_cons_of_mem x (ih hγ')

/-- If an apartment `A` contains opposite chambers `x, y ∈ A` with respect to a longest element
`w₀`, then every chamber `z ∈ A` lies on a minimal gallery in `(C, δ)` from `x` to `y`. -/
theorem exists_galleryChain_mem_of_isApartment_of_areOpposite {δ : C → C → W}
    [cs.IsWeylBuilding δ] {w₀ : W} (hw₀ : cs.IsLongest w₀) {A : Set C}
    (hA : cs.IsApartment δ A) {x y z : C} (hx : x ∈ A) (hy : y ∈ A)
    (hop : cs.AreOpposite δ w₀ x y) (hz : z ∈ A) :
    ∃ (ω : List B) (γ : List C),
      cs.IsGalleryChain δ ω x y γ ∧ ω.length = cs.chamberDist δ x y ∧ z ∈ γ := by
  have hsum := cs.chamberDist_add_chamberDist_of_isApartment_of_areOpposite hw₀ hA hx hy hop hz
  obtain ⟨ω₁, hω₁, hprod₁⟩ := cs.exists_isReduced (δ x z)
  obtain ⟨ω₂, hω₂, hprod₂⟩ := cs.exists_isReduced (δ z y)
  obtain ⟨γ₁, hγ₁⟩ := cs.exists_strictGalleryChain_of_isReduced hω₁ hprod₁.symm
  obtain ⟨γ₂, hγ₂⟩ := cs.exists_strictGalleryChain_of_isReduced hω₂ hprod₂.symm
  have hγ₂_head : ∃ tail₂, γ₂ = z :: tail₂ := by
    cases ω₂ with
    | nil => exact ⟨[], ((cs.isStrictGalleryChain_nil δ z y γ₂).mp hγ₂).1⟩
    | cons i ω₂' =>
      rcases (cs.isStrictGalleryChain_cons δ i ω₂' z y γ₂).mp hγ₂ with ⟨_, t₂, hc, -, -⟩
      exact ⟨t₂, hc⟩
  obtain ⟨tail₂, rfl⟩ := hγ₂_head
  refine ⟨ω₁ ++ ω₂, γ₁ ++ tail₂, (hγ₁.append hγ₂).isGalleryChain, ?_,
    List.mem_append_left tail₂ (cs.snd_mem_of_isStrictGalleryChain hγ₁)⟩
  rw [List.length_append, ← hω₁.eq, ← hprod₁, ← cs.chamberDist_def,
    ← hω₂.eq, ← hprod₂, ← cs.chamberDist_def, hsum,
    cs.chamberDist_def, cs.areOpposite_iff.mp hop]

/-- **Uniqueness of spherical apartments through opposite chambers**: if `A₁` and `A₂` are
apartments in `(C, δ)` both containing opposite chambers `x` and `y` (`δ x y = w₀` for a longest
element `w₀`), then `A₁ = A₂`. -/
theorem eq_of_isApartment_of_areOpposite {δ : C → C → W} [cs.IsWeylBuilding δ] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) {A₁ A₂ : Set C} {x y : C}
    (hA₁ : cs.IsApartment δ A₁) (hA₂ : cs.IsApartment δ A₂)
    (hx₁ : x ∈ A₁) (hy₁ : y ∈ A₁) (hx₂ : x ∈ A₂) (hy₂ : y ∈ A₂)
    (hop : cs.AreOpposite δ w₀ x y) : A₁ = A₂ := by
  have hsub : ∀ {S₁ S₂ : Set C}, cs.IsApartment δ S₁ → cs.IsApartment δ S₂ →
      x ∈ S₁ → y ∈ S₁ → x ∈ S₂ → y ∈ S₂ → S₁ ⊆ S₂ := by
    intro S₁ S₂ hS₁ hS₂ hxS₁ hyS₁ hxS₂ hyS₂ z hz
    obtain ⟨ω, γ, hγ, hlen, hzγ⟩ :=
      cs.exists_galleryChain_mem_of_isApartment_of_areOpposite hw₀ hS₁ hxS₁ hyS₁ hop hz
    exact hS₂.isGeodesicallyConvex hxS₂ hyS₂ hγ hlen z hzγ
  exact Set.Subset.antisymm
    (hsub hA₁ hA₂ hx₁ hy₁ hx₂ hy₂) (hsub hA₂ hA₁ hx₂ hy₂ hx₁ hy₁)

end ApartmentsAndOpposition

/-! ### 4. `[Nontrivial]` non-vacuity and separation witnesses -/

section NonVacuity

private lemma isLongest_swap_zero_two_permThree :
    (TauCeti.permCoxeterSystem 3).IsLongest (Equiv.swap (0 : Fin 3) 2) := by
  rw [CoxeterSystem.isLongest_iff]; intro u
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_length_eq_card_inversion]
  revert u; decide

private lemma permTwo_eq_one_or_simple_zero (u : Equiv.Perm (Fin 2)) :
    u = 1 ∨ u = (TauCeti.permCoxeterSystem 2).simple 0 := by
  have hl : (TauCeti.permCoxeterSystem 2).length u ≤ 1 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]; revert u; decide
  rcases (by omega : (TauCeti.permCoxeterSystem 2).length u = 0 ∨
      (TauCeti.permCoxeterSystem 2).length u = 1) with h0 | h1
  · exact Or.inl ((TauCeti.permCoxeterSystem 2).length_eq_zero_iff.mp h0)
  · obtain ⟨i, rfl⟩ := (TauCeti.permCoxeterSystem 2).length_eq_one_iff.mp h1
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    exact Or.inr (hi ▸ rfl)

private lemma isLongest_simple_zero_permTwo :
    (TauCeti.permCoxeterSystem 2).IsLongest ((TauCeti.permCoxeterSystem 2).simple 0) := by
  rw [CoxeterSystem.isLongest_iff]; intro u
  rcases permTwo_eq_one_or_simple_zero u with rfl | rfl <;>
    simp [(TauCeti.permCoxeterSystem 2).simple_mul_simple_self]

/-- Thin `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` (`A₂`): `Set.univ` is an apartment of
`(Equiv.Perm (Fin 3), cs.thinDist)` containing opposite chambers `1 ≠ (0 2)` (`w₀ = (0 2)`). -/
theorem exists_nontrivial_apartment_and_opposite_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    let w₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsLongest w₀ ∧ cs.IsApartment cs.thinDist Set.univ ∧
      (1 : Equiv.Perm (Fin 3)) ≠ w₀ ∧ cs.AreOpposite cs.thinDist w₀ 1 w₀ := by
  let cs := TauCeti.permCoxeterSystem 3
  refine ⟨⟨cs.simple 0, 1, cs.simple_ne_one 0⟩, isLongest_swap_zero_two_permThree,
    ⟨id, fun u v ↦ cs.thinDist_apply u v, Set.range_id⟩, by decide, ?_⟩
  rw [cs.areOpposite_iff, cs.thinDist_apply, inv_one, one_mul]

/-- Negative `[Nontrivial]` separation witness on `Equiv.Perm (Fin 3)` (`A₂`): `{1}` is gated (as
the `∅`-residue of `1`) yet NOT an apartment, while `{1, (0 2)}` is NEITHER gated NOR geodesically
convex. -/
theorem exists_nontrivial_not_isApartment_and_not_isGatedSet_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    let w₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsGatedSet cs.thinDist ({1} : Set (Equiv.Perm (Fin 3))) ∧
      ¬ cs.IsApartment cs.thinDist ({1} : Set (Equiv.Perm (Fin 3))) ∧
      ¬ cs.IsGatedSet cs.thinDist ({1, w₀} : Set (Equiv.Perm (Fin 3))) ∧
      ¬ cs.IsGeodesicallyConvex cs.thinDist ({1, w₀} : Set (Equiv.Perm (Fin 3))) := by
  let cs := TauCeti.permCoxeterSystem 3
  let w₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hgated_one : cs.IsGatedSet cs.thinDist ({1} : Set (Equiv.Perm (Fin 3))) :=
    cs.buildingResidue_empty cs.thinDist 1 ▸ cs.isGatedSet_buildingResidue cs.thinDist ∅ 1
  have hnot_apt : ¬ cs.IsApartment cs.thinDist ({1} : Set (Equiv.Perm (Fin 3))) := by
    rintro ⟨α, hα, hr⟩
    exact cs.simple_ne_one 0 (hα.injective ((Set.mem_singleton_iff.mp
      (hr ▸ Set.mem_range_self (cs.simple 0))).trans
      (Set.mem_singleton_iff.mp (hr ▸ Set.mem_range_self 1)).symm))
  have hw0_len : (TauCeti.permCoxeterSystem 3).length (Equiv.swap 0 2) = 3 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]; decide
  have hd_1_w0 : cs.chamberDist cs.thinDist 1 w₀ = 3 := by
    rw [cs.chamberDist_def, cs.thinDist_apply, inv_one, one_mul]; exact hw0_len
  have hd_s0_1 : cs.chamberDist cs.thinDist (cs.simple 0) 1 = 1 := by
    rw [cs.chamberDist_def, cs.thinDist_apply, mul_one, cs.inv_simple, cs.length_simple]
  have hd_s0_w0 : cs.chamberDist cs.thinDist (cs.simple 0) w₀ = 2 := by
    rw [cs.chamberDist_def, cs.thinDist_apply, cs.inv_simple]
    have hsum := isLongest_swap_zero_two_permThree.length_mul_add_length (cs.simple 0)
    rw [cs.length_simple, hw0_len] at hsum
    exact Nat.add_right_cancel (hsum.trans (by norm_num))
  have hnot_gated : ¬ cs.IsGatedSet cs.thinDist ({1, w₀} : Set (Equiv.Perm (Fin 3))) := by
    intro hgated; obtain ⟨g, hg, -⟩ := hgated (cs.simple 0)
    rcases hg.mem with rfl | hg_w0
    · have hadd := hg.chamberDist_eq (Set.mem_insert_of_mem 1 (Set.mem_singleton w₀))
      rw [hd_s0_w0, hd_s0_1, hd_1_w0] at hadd; omega
    · rw [Set.mem_singleton_iff.mp hg_w0] at hg
      have hadd := hg.chamberDist_eq (Set.mem_insert 1 {w₀})
      rw [hd_s0_1, hd_s0_w0, cs.chamberDist_comm cs.thinDist w₀ 1, hd_1_w0] at hadd; omega
  have hnot_conv :
      ¬ cs.IsGeodesicallyConvex cs.thinDist ({1, w₀} : Set (Equiv.Perm (Fin 3))) := by
    intro hconv
    obtain ⟨ω, γ, hγ, hlen, hz⟩ := cs.exists_galleryChain_mem_of_isApartment_of_areOpposite
      isLongest_swap_zero_two_permThree ⟨id, fun u v ↦ cs.thinDist_apply u v, Set.range_id⟩
      (Set.mem_univ 1) (Set.mem_univ w₀)
      (by rw [cs.areOpposite_iff, cs.thinDist_apply, inv_one, one_mul])
      (Set.mem_univ (cs.simple 0))
    rcases hconv (Set.mem_insert 1 {w₀}) (Set.mem_insert_of_mem 1 (Set.mem_singleton w₀))
        hγ hlen (cs.simple 0) hz with hs1 | hsw0
    · exact cs.simple_ne_one 0 hs1
    · have hlen_s0 : (TauCeti.permCoxeterSystem 3).length (cs.simple 0) = 1 := cs.length_simple 0
      rw [Set.mem_singleton_iff.mp hsw0, hw0_len] at hlen_s0; omega
  exact ⟨⟨cs.simple 0, 1, cs.simple_ne_one 0⟩, hgated_one, hnot_apt, hnot_gated, hnot_conv⟩

/-- Thick `[Nontrivial]` separation and uniqueness witness on `(Fin 3, rankOneThickDist)` over
`Equiv.Perm (Fin 2)` (`A₁`): `{0, 1}` and `{0, 2}` are TWO distinct apartments sharing `0`,
whereas `{0, 1}` is the UNIQUE apartment containing the opposite pair `(0, 1)`. -/
theorem exists_nontrivial_distinct_apartments_and_unique_opposite_finThree :
    let cs := TauCeti.permCoxeterSystem 2
    let w₀ := cs.simple 0
    Nontrivial (Fin 3) ∧ Nontrivial (Equiv.Perm (Fin 2)) ∧ cs.IsLongest w₀ ∧
      cs.IsApartment rankOneThickDist ({0, 1} : Set (Fin 3)) ∧
      cs.IsApartment rankOneThickDist ({0, 2} : Set (Fin 3)) ∧
      ({0, 1} : Set (Fin 3)) ≠ ({0, 2} : Set (Fin 3)) ∧
      (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) ∩ ({0, 2} : Set (Fin 3)) ∧
      cs.AreOpposite rankOneThickDist w₀ 0 1 ∧
      ∀ A : Set (Fin 3),
        (cs.IsApartment rankOneThickDist A ∧ (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A) ↔
          A = ({0, 1} : Set (Fin 3)) := by
  let cs := TauCeti.permCoxeterSystem 2
  let w₀ := cs.simple 0
  have hw0_ne : (TauCeti.permCoxeterSystem 2).simple 0 ≠ 1 := cs.simple_ne_one 0
  have hiso : ∀ {c : Fin 3}, c ≠ 0 →
      cs.IsWeylIsometry rankOneThickDist (fun u ↦ if u = 1 then 0 else c) := by
    intro c hc u v
    rcases permTwo_eq_one_or_simple_zero u with rfl | rfl <;>
      rcases permTwo_eq_one_or_simple_zero v with rfl | rfl <;> dsimp only
    · simp
    · simp [hw0_ne, rankOneThickDist_of_ne hc.symm]
    · simp [hw0_ne, rankOneThickDist_of_ne hc]
    · simp [hw0_ne]
  have hrange : ∀ {c : Fin 3},
      Set.range (fun u : Equiv.Perm (Fin 2) ↦ if u = 1 then (0 : Fin 3) else c) = {0, c} := by
    intro c; ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨1, by simp [h0]⟩)
      fun hc' ↦ ⟨w₀, by simp [w₀, hc']⟩⟩
    rintro ⟨u, rfl⟩; by_cases hu : u = 1 <;> simp [hu]
  have hapt1 : cs.IsApartment rankOneThickDist ({0, 1} : Set (Fin 3)) :=
    ⟨fun u ↦ if u = 1 then 0 else 1, hiso (by decide), hrange⟩
  have hapt2 : cs.IsApartment rankOneThickDist ({0, 2} : Set (Fin 3)) :=
    ⟨fun u ↦ if u = 1 then 0 else 2, hiso (by decide), hrange⟩
  have hop01 : cs.AreOpposite rankOneThickDist w₀ 0 1 := by
    rw [cs.areOpposite_iff, rankOneThickDist_of_ne (by decide)]
  have hne_set : ({0, 1} : Set (Fin 3)) ≠ ({0, 2} : Set (Fin 3)) := by
    intro h
    have hmem : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
      h ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    rcases hmem with h10 | h12
    · exact absurd h10 (by decide)
    · exact absurd (Set.mem_singleton_iff.mp h12) (by decide)
  refine ⟨inferInstance, ⟨w₀, 1, hw0_ne⟩, isLongest_simple_zero_permTwo,
    hapt1, hapt2, hne_set, ⟨Set.mem_insert 0 {1}, Set.mem_insert 0 {2}⟩, hop01, fun A ↦ ?_⟩
  exact ⟨fun ⟨hA, h0, h1⟩ ↦ cs.eq_of_isApartment_of_areOpposite
    isLongest_simple_zero_permTwo hA hapt1 h0 h1
    (Set.mem_insert 0 {1}) (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)) hop01,
    fun h ↦ h ▸ ⟨hapt1, Set.mem_insert 0 {1},
      Set.mem_insert_of_mem 0 (Set.mem_singleton 1)⟩⟩

end NonVacuity

end CoxeterSystem
end
