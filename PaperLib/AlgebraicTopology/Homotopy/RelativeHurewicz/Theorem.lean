module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Relative

import PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.FaceRelation

/-!
# The Relative Hurewicz Theorem for Simply Connected Subspaces

Let `B ⊆ Y` be a simply connected subspace (`[SimplyConnectedSpace B]`) and `b ∈ B`. When every
point of `Y` is joined by a path to a point of `B` and the relative homotopy sets
`π_{k+1}(Y, B, b)` (`RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩`) are trivial for all
`k < n + 1`, the relative Hurewicz homomorphism `π_{n+2}(Y, B, b) → H_{n+2}(Y, B; ℤ)` is an
isomorphism of abelian groups in **every** degree `n + 2 ≥ 2` (`n : ℕ`), requiring **no** simple
connectivity on the ambient space `Y` (even in degree `n + 2 = 2`).

We establish this both in universe `Type u` over `ULift.{u} ℤ` coefficients
(`TauCeti.RelHomotopyGroup.hurewiczULiftIntHom`,
`TauCeti.RelHomotopyGroup.bijective_hurewiczULiftIntHom_of_simplyConnected`,
`TauCeti.RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected`) and specialized to `Type 0` over
`ℤ` (`TauCeti.RelHomotopyGroup.bijective_hurewicz_of_simplyConnected`,
`TauCeti.RelHomotopyGroup.bijective_hurewiczIntHom_of_simplyConnected`,
`TauCeti.RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected`), together with a `[Nontrivial]` sphere
witness on `(S^{n+2}, {N})`.

## Main declarations

- `TauCeti.RelHomotopyGroup.hurewiczULiftIntHom`,
  `TauCeti.RelHomotopyGroup.hurewiczULiftIntHom_def`,
  `TauCeti.RelHomotopyGroup.hurewiczULiftIntHom_apply`: universe-polymorphic integral relative
  Hurewicz homomorphism `π_{n+2}(X, A, a₀) →+ H_{n+2}(X, A; ULift.{u} ℤ)`.
- `TauCeti.RelHomotopyGroup.surjective_hurewiczULiftIntHom`: surjectivity of
  `hurewiczULiftIntHom` for path-connected subspaces `B ⊆ Y` in `TopCat.{u}`.
- `TauCeti.RelHomotopyGroup.injective_hurewiczULiftIntHom_of_simplyConnected`,
  `TauCeti.RelHomotopyGroup.bijective_hurewiczULiftIntHom_of_simplyConnected`,
  `TauCeti.RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected`,
  `TauCeti.RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected_def`,
  `TauCeti.RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected_apply`: universe-polymorphic
  relative Hurewicz theorem and `≃+` isomorphism for simply connected `B ⊆ Y`.
- `TauCeti.RelHomotopyGroup.injective_hurewiczIntHom_of_simplyConnected`,
  `TauCeti.RelHomotopyGroup.injective_hurewicz_of_simplyConnected`,
  `TauCeti.RelHomotopyGroup.bijective_hurewiczIntHom_of_simplyConnected`,
  `TauCeti.RelHomotopyGroup.bijective_hurewicz_of_simplyConnected`,
  `TauCeti.RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected`,
  `TauCeti.RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected_def`,
  `TauCeti.RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected_apply`: `TopCat.{0}` specializations
  for `TauCeti.RelHomotopyGroup.hurewiczIntHom` over `ModuleCat.of ℤ ℤ`.
- `TauCeti.RelHomotopyGroup.exists_nontrivial_sphere_hurewiczAddEquiv`: `[Nontrivial]` witness on
  `(S^{n+2}, {N})` realizing `π_{n+2}(S^{n+2}, {N}, N) ≃+ H_{n+2}(S^{n+2}, {N}; ℤ)`.
-/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicTopology Metric Set Topology TauCeti

namespace TauCeti.RelHomotopyGroup

/-- Universe-polymorphic integral relative Hurewicz homomorphism
`π_{n+2}(X, A, a₀) →+ H_{n+2}(X, A; ULift.{u} ℤ)`, sending `[p]` to `(hurewicz R (n + 1) [p]) 1`
for `R = ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)`. -/
def hurewiczULiftIntHom (X : BasedTopPair.{u}) (n : ℕ) :
    Additive (RelHomotopyGroup (Fin (n + 1)) X) →+
      ↑(X.pair.singularHomology (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2) :
        ModuleCat (ULift.{u} ℤ)) where
  toFun a := (hurewiczHom (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n a).hom 1
  map_zero' := by simp
  map_add' a b := by simp

/-- Explicit definitional unfolding of `TauCeti.RelHomotopyGroup.hurewiczULiftIntHom`. -/
theorem hurewiczULiftIntHom_def (X : BasedTopPair.{u}) (n : ℕ)
    (a : Additive (RelHomotopyGroup (Fin (n + 1)) X)) :
    hurewiczULiftIntHom X n a =
      (hurewiczHom (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n a).hom 1 := by
  rw [hurewiczULiftIntHom]; rfl

/-- Evaluation of `TauCeti.RelHomotopyGroup.hurewiczULiftIntHom` in terms of `hurewicz`. -/
@[simp, grind =]
theorem hurewiczULiftIntHom_apply (X : BasedTopPair.{u}) (n : ℕ)
    (a : Additive (RelHomotopyGroup (Fin (n + 1)) X)) :
    hurewiczULiftIntHom X n a =
      (hurewicz (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 1) a.toMul).hom 1 := by
  rw [hurewiczULiftIntHom_def, hurewiczHom_apply]

/-- **Universe-polymorphic surjectivity of the relative Hurewicz homomorphism**: if `B ⊆ Y` is
path-connected, every point of `Y` is joined by a path to `B`, and `π_{k+1}(Y, B, b)` is trivial
for every `k < n + 1`, then `hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n` is surjective. -/
theorem surjective_hurewiczULiftIntHom {Y : TopCat.{u}} {B : Set Y}
    (b : B) {n : ℕ} (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a) (hB : IsPathConnected B)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Surjective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n) := by
  let RZ := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)
  have hex_apply (c : SingularCube (TopPair.ofSubset B).fst (n + 2))
      (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range (TopPair.ofSubset B).map))
      (x : ((cubeBoundaryPair.{u} (n + 2)).singularHomology RZ (n + 2) :
        ModuleCat (ULift.{u} ℤ))) :
      ∃ a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩),
        hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n a =
          TopPair.singularHomologyMap (cubeBoundaryPairHom c hc) RZ (n + 2) x := by
    obtain ⟨a₀, ha₀⟩ := exists_hurewicz_eq_singularHomologyMap RZ b hB c hc
    let e := singularHomologyCubeBoundaryPairIso RZ (n + 2)
    let k : ℤ := (e.hom x).down
    have hk : k • e.inv (1 : ULift.{u} ℤ) = x := by
      have hm := map_zsmul e.inv.hom k (1 : ULift.{u} ℤ)
      change e.inv (k • 1) = k • e.inv 1 at hm
      have hk1 : k • (1 : ULift.{u} ℤ) = e.hom x := by ext; simp [k]
      rw [← hm, hk1, Iso.hom_inv_id_apply]
    refine ⟨k • Additive.ofMul a₀, ?_⟩
    rw [map_zsmul, hurewiczULiftIntHom_apply, toMul_ofMul, ha₀, ModuleCat.comp_apply, ← hk]
    exact (map_zsmul (TopPair.singularHomologyMap (cubeBoundaryPairHom c hc) RZ (n + 2)).hom k
      (e.inv 1)).symm
  have hex_cub (c : SingularCube (TopPair.ofSubset B).fst (n + 2))
      (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range (TopPair.ofSubset B).map)) :
      ∃ a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩),
        hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n a =
          (TopPair.singularCubicalHomologyIso (ULift.{u} ℤ) (TopPair.ofSubset B) (n + 2)).inv
            (((TopPair.ofSubset B).cubicalChainComplex (ULift.{u} ℤ)).homologyπ (n + 2)
              (TopPair.cubicalCycleOfCube (ULift.{u} ℤ) c hc)) := by
    rw [← homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle (ULift.{u} ℤ) c hc,
      ← ModuleCat.comp_apply, TopPair.singularCubicalHomologyIso_inv_naturality,
      ModuleCat.comp_apply]
    exact hex_apply c hc _
  obtain ⟨D⟩ := nonempty_subspaceCubeDeformation_of_relHomotopyGroup (n := (n + 2 : ℕ)) h₀
    fun k hk a ↦ (subsingleton_iff_of_joined (N := Fin k)
      (X := ⟨TopPair.ofSubset B, b⟩) (hB.joinedIn _ b.property _ a.property).joined_subtype).1
        (h k (by
          have hk' : k + 1 < n + 2 := by exact_mod_cast hk
          omega))
  rw [← TopPair.range_ofSubset_map (B := B)] at D
  intro y
  let iso := TopPair.singularCubicalHomologyIso (ULift.{u} ℤ) (TopPair.ofSubset B) (n + 2)
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ (iso.hom y)
  let S := (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n).range.comap iso.inv.hom.toAddMonoidHom
  let T : Submodule (ULift.{u} ℤ)
      (((TopPair.ofSubset B).cubicalChainComplex (ULift.{u} ℤ)).homology (n + 2)) :=
    { S with
      smul_mem' k x hx := by
        rw [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          AddSubgroup.mem_toAddSubmonoid, AddSubgroup.mem_comap,
          LinearMap.toAddMonoidHom_coe] at hx ⊢
        rw [LinearMap.map_smul]
        obtain ⟨a, ha⟩ := hx
        refine ⟨k.down • a, ?_⟩
        rw [map_zsmul, ha]
        have hk_cast : k = (k.down : ULift.{u} ℤ) := by ext; simp
        conv_rhs => rw [hk_cast]
        exact (Int.cast_smul_eq_zsmul (ULift.{u} ℤ) k.down _).symm }
  have hmem := D.homologyπ_mem_of_cube (ULift.{u} ℤ) (m := n + 1)
    (by exact_mod_cast Nat.lt_succ_self _) T (fun c hc ↦ hex_cub c hc) z
  obtain ⟨a, ha⟩ := AddSubgroup.mem_comap.1 hmem
  rw [LinearMap.toAddMonoidHom_coe, hz, Iso.hom_inv_id_apply] at ha
  exact ⟨a, ha⟩

/-- **Universe-polymorphic injectivity of the relative Hurewicz homomorphism for a simply connected
subspace**: if `B ⊆ Y` is simply connected, every point of `Y` is joined by a path to `B`, and
`π_{k+1}(Y, B, b)` is trivial for all `k < n + 1`, then
`hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n` is injective (in every degree `n + 2 ≥ 2`, with no
connectivity assumption on `Y`). -/
theorem injective_hurewiczULiftIntHom_of_simplyConnected {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Injective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n) :=
  injective_hurewicz_ring_aux b (ULift.{u} ℤ) ULift.ringEquiv h₀ h
    (exists_singularCubicalHomologyIso_inv_cubeBoundaryPairCycle_ulift.{u} (n + 1))

/-- **Universe-polymorphic relative Hurewicz theorem for a simply connected subspace**: if
`B ⊆ Y` is simply connected, every point of `Y` is joined by a path to `B`, and `π_{k+1}(Y, B, b)`
is trivial for every `k < n + 1`, then `hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n` is
bijective. -/
theorem bijective_hurewiczULiftIntHom_of_simplyConnected {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Bijective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n) :=
  ⟨injective_hurewiczULiftIntHom_of_simplyConnected b h₀ h,
   surjective_hurewiczULiftIntHom b h₀ (isPathConnected_iff_pathConnectedSpace.2 inferInstance) h⟩

/-- **Universe-polymorphic relative Hurewicz isomorphism**
`π_{n+2}(Y, B, b) ≃+ H_{n+2}(Y, B; ULift.{u} ℤ)` for a simply connected subspace `B ⊆ Y`. -/
def hurewiczULiftAddEquivOfSimplyConnected {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) ≃+
      ↑((TopPair.ofSubset B).singularHomology (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2) :
        ModuleCat (ULift.{u} ℤ)) :=
  AddEquiv.ofBijective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n)
    (bijective_hurewiczULiftIntHom_of_simplyConnected b h₀ h)

/-- Explicit definitional unfolding of
`TauCeti.RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected`. -/
theorem hurewiczULiftAddEquivOfSimplyConnected_def {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    hurewiczULiftAddEquivOfSimplyConnected b h₀ h =
      AddEquiv.ofBijective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n)
        (bijective_hurewiczULiftIntHom_of_simplyConnected b h₀ h) := by
  rw [hurewiczULiftAddEquivOfSimplyConnected]

/-- Evaluation of `TauCeti.RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected`. -/
@[simp, grind =]
theorem hurewiczULiftAddEquivOfSimplyConnected_apply {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩))
    (a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩)) :
    hurewiczULiftAddEquivOfSimplyConnected b h₀ h a =
      (hurewicz (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 1) a.toMul).hom 1 :=
  (AddEquiv.ofBijective_apply _ _ a).trans (hurewiczULiftIntHom_apply _ n a)

section UniverseZero

/-- **Injectivity of the integral relative Hurewicz homomorphism**
`hurewiczIntHom : π_{n+2}(Y, B, b) →+ H_{n+2}(Y, B; ℤ)` for a simply connected subspace `B ⊆ Y` in
all degrees `n + 2 ≥ 2` (with no simple-connectivity assumption on `Y`). -/
theorem injective_hurewiczIntHom_of_simplyConnected {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Injective (hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n) := by
  have hinj := injective_hurewicz_ring_aux b ℤ (RingEquiv.refl ℤ) h₀ h
    (exists_singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle_eq_units_smul (n + 1))
  intro x y hxy; apply hinj; dsimp only
  rwa [hurewiczHom_apply, hurewiczHom_apply, ← hurewiczIntHom_apply, ← hurewiczIntHom_apply]

/-- Multiplicatively indexed form of `injective_hurewiczIntHom_of_simplyConnected`. -/
theorem injective_hurewicz_of_simplyConnected {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Injective fun a : RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩ ↦
      (hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1 := by
  intro x y hxy
  have hxy' : hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n (Additive.ofMul x) =
      hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n (Additive.ofMul y) := by
    rwa [hurewiczIntHom_apply, hurewiczIntHom_apply, toMul_ofMul, toMul_ofMul]
  exact Additive.ofMul.injective (injective_hurewiczIntHom_of_simplyConnected b h₀ h hxy')

/-- **The relative Hurewicz theorem for a simply connected subspace**: if `B ⊆ Y` is simply
connected, every point of `Y` is joined by a path to `B`, and `π_{k+1}(Y, B, b)` is trivial for all
`k < n + 1`, then `hurewiczIntHom : π_{n+2}(Y, B, b) →+ H_{n+2}(Y, B; ℤ)` is bijective. -/
theorem bijective_hurewiczIntHom_of_simplyConnected {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Bijective (hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n) := by
  refine ⟨injective_hurewiczIntHom_of_simplyConnected b h₀ h, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := surjective_hurewicz (n := n) b h₀
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance) (fun k hk ↦ h k (by omega)) z
  exact ⟨Additive.ofMul a, (hurewiczIntHom_apply _ n (Additive.ofMul a)).trans ha⟩

/-- Multiplicative-domain form of `bijective_hurewiczIntHom_of_simplyConnected`. -/
theorem bijective_hurewicz_of_simplyConnected {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Bijective fun a : RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩ ↦
      (hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1 := by
  convert (bijective_hurewiczIntHom_of_simplyConnected b h₀ h).comp Additive.ofMul.bijective using 1
  funext a; exact (hurewiczIntHom_apply _ n (Additive.ofMul a)).symm

/-- **The relative Hurewicz isomorphism `π_{n+2}(Y, B, b) ≃+ H_{n+2}(Y, B; ℤ)`** for a simply
connected subspace `B ⊆ Y` in all degrees `n + 2 ≥ 2`. -/
def hurewiczAddEquivOfSimplyConnected {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) ≃+
      ↑((TopPair.ofSubset B).singularHomology (ModuleCat.of ℤ ℤ) (n + 2) : ModuleCat ℤ) :=
  AddEquiv.ofBijective (hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n)
    (bijective_hurewiczIntHom_of_simplyConnected b h₀ h)

/-- Explicit definitional unfolding of
`TauCeti.RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected`. -/
theorem hurewiczAddEquivOfSimplyConnected_def {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    hurewiczAddEquivOfSimplyConnected b h₀ h =
      AddEquiv.ofBijective (hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n)
        (bijective_hurewiczIntHom_of_simplyConnected b h₀ h) := by
  rw [hurewiczAddEquivOfSimplyConnected]

/-- Evaluation of `TauCeti.RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected`. -/
@[simp, grind =]
theorem hurewiczAddEquivOfSimplyConnected_apply {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩))
    (a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩)) :
    hurewiczAddEquivOfSimplyConnected b h₀ h a =
      (hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a.toMul).hom 1 :=
  (AddEquiv.ofBijective_apply _ _ a).trans (hurewiczIntHom_apply _ n a)

/-- `[Nontrivial]` non-vacuity witness: on `(S^{n+2}, {N}, N)`, the relative Hurewicz isomorphism
`hurewiczAddEquivOfSimplyConnected` realizes a nontrivial additive isomorphism between
`π_{n+2}(S^{n+2}, {N}, N)` and `H_{n+2}(S^{n+2}, {N}; ℤ)`. -/
theorem exists_nontrivial_sphere_hurewiczAddEquiv (n : ℕ) :
    let Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
    let B : Set Y := {sphereNorthPole (n + 2)}
    let b : B := ⟨sphereNorthPole (n + 2), rfl⟩
    Nontrivial Y ∧
      Nontrivial (Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩)) ∧
      Nontrivial ↑((TopPair.ofSubset B).singularHomology (ModuleCat.of ℤ ℤ) (n + 2) :
        ModuleCat ℤ) ∧
      Function.Bijective (hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n) := by
  let Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
  let B : Set Y := {sphereNorthPole (n + 2)}
  let b : B := ⟨sphereNorthPole (n + 2), rfl⟩
  obtain ⟨hNY, hNRel, _⟩ := exists_nontrivial_sphere_pairClass_cubeVertTrans n
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 3))) = n + 3 :=
    finrank_euclideanSpace_fin
  have hsub0 : Subsingleton (HomotopyGroup (Fin 0) Y b.val) :=
    subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) hfin (by simp) b.val
  have : Nonempty Y := ⟨b.val⟩
  have hpc : PathConnectedSpace Y :=
    pathConnectedSpace_iff_zerothHomotopy.2
      ⟨inferInstance, (HomotopyGroup.pi0EquivZerothHomotopy (x := b.val)).symm.subsingleton⟩
  have hjoined : ∀ y : Y, ∃ a ∈ B, Joined y a :=
    fun y ↦ ⟨b.val, b.property, PathConnectedSpace.joined y b.val⟩
  have hsub : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩) := by
    intro k hk
    have hB_sub : Subsingleton (HomotopyGroup (Fin k) (TopPair.ofSubset B).snd b) := by
      have hBs : Subsingleton (TopPair.ofSubset B).snd := inferInstanceAs (Subsingleton B)
      refine ⟨fun p q ↦ Quotient.inductionOn₂ p q fun f g ↦ ?_⟩
      have hfg : f = g :=
        Subtype.ext (ContinuousMap.ext fun t ↦ @Subsingleton.elim _ hBs (f.val t) (g.val t))
      exact congrArg Quotient.mk'' hfg
    have hY_sub : Subsingleton (HomotopyGroup (Option (Fin k)) Y b.val) := by
      have hsub_fin : Subsingleton (HomotopyGroup (Fin (k + 1)) Y b.val) :=
        subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) hfin
          (by simpa using Nat.succ_lt_succ hk) b.val
      exact (HomotopyGroup.congrEquiv (finSuccEquiv k)).subsingleton_congr.1 hsub_fin
    exact subsingleton_of_subsingleton_homotopyGroup hB_sub hY_sub
  have hbij := bijective_hurewiczIntHom_of_simplyConnected b hjoined hsub
  have hNAdd : Nontrivial (Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩)) :=
    Additive.ofMul.nontrivial
  let eqv := hurewiczAddEquivOfSimplyConnected b hjoined hsub
  have hNHom : Nontrivial ↑((TopPair.ofSubset B).singularHomology (ModuleCat.of ℤ ℤ) (n + 2) :
      ModuleCat ℤ) := eqv.symm.toEquiv.nontrivial
  exact ⟨hNY, hNAdd, hNHom, hbij⟩

end UniverseZero

end TauCeti.RelHomotopyGroup

end
