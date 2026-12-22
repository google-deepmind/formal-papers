module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Multiplicative Second Exterior Powers of Commutative Groups

This module constructs the universal alternating multiplicative second exterior power
$\Lambda^2 G$ (`Wedge2 G`) of a commutative group $G$, its unit-group specialization
$\Lambda^2 A^\times$ (`UnitWedge2 A`) for a commutative monoid $A$, and its canonical additive
group isomorphism with the $\mathbb{Z}$-module second exterior power
$\bigwedge^2_{\mathbb{Z}} G_{\mathrm{add}}$:

- Alternating multiplicatively bilinear maps (`IsAlternatingMulBilinear`) from a multiplicative
  commutative group $G$ into an additive commutative group $M$, together with their identity,
  inversion, skew-symmetry, and integer-power laws (`IsAlternatingMulBilinear.map_one_left`,
  `IsAlternatingMulBilinear.map_inv_left`, `IsAlternatingMulBilinear.map_swap`,
  `IsAlternatingMulBilinear.map_zpow_left`).
- The universal quotient `Wedge2 G`, pure exterior wedges `Wedge2.wedge2` (`wedge2`), universal
  lifting (`Wedge2.lift`, `Wedge2.lift_unique`, `Wedge2.liftEquiv`), and homomorphism
  extensionality (`Wedge2.hom_ext`, `Wedge2.hom_eq_iff`).
- Functorial pushforwards along monoid homomorphisms (`Wedge2.map`), surjectivity preservation
  (`Wedge2.map_surjective`), induced additive equivalences (`Wedge2.mapEquiv`), unit-group
  pushforwards along semiring homomorphisms (`mapWedge2`), and vanishing on cyclic groups
  (`wedge2_eq_zero_of_isCyclic`, `Wedge2.subsingleton_of_isCyclic`).
- The $2 \times 2$ integer determinant witness on $\mathbb{Z}^2$ (`detMulBilinearWitness`),
  separation and nontriviality witnesses (`exists_isAlternatingMulBilinear`,
  `not_isAlternatingMulBilinear_const_one`, `exists_not_isAlternatingMulBilinear`,
  `wedge2_basis_ne_zero`, `Wedge2.instNontrivialIntProd`), and the natural additive isomorphism
  `Wedge2.equivExteriorPower` between `Wedge2 G` and `⋀[ℤ]^2 (Additive G)`
  (`Wedge2.equivExteriorPower_map`).

## Main declarations

- `IsAlternatingMulBilinear`: predicate for alternating multiplicatively bilinear maps
  `G → G → M`.
- `Wedge2`, `UnitWedge2`, `Wedge2.wedge2`: the multiplicative second exterior power $\Lambda^2 G$,
  its unit specialization $\Lambda^2 A^\times$, and the pure exterior product $u \wedge v$.
- `Wedge2.lift`, `Wedge2.liftEquiv`, `Wedge2.hom_ext`: universal property and extensionality of
  $\Lambda^2 G$.
- `Wedge2.map`, `Wedge2.map_surjective`, `Wedge2.mapEquiv`, `mapWedge2`: functoriality of
  $\Lambda^2 G$ and $\Lambda^2 A^\times$.
- `wedge2_eq_zero_of_isCyclic`, `Wedge2.subsingleton_of_isCyclic`: vanishing of $\Lambda^2 G$ for
  cyclic groups.
- `detMulBilinearWitness`, `Wedge2.instNontrivialIntProd`: $2 \times 2$ determinant witness and
  nontriviality of $\Lambda^2(\mathbb{Z}^2)$.
- `IsAlternatingMulBilinear.toAlternatingMap`, `Wedge2.equivExteriorPower`,
  `Wedge2.equivExteriorPower_map`: natural isomorphism $\Lambda^2 G \simeq+ \bigwedge^2_{\mathbb{Z}}
  G_{\mathrm{add}}$.

## Source correspondence

- `sec:wedge2_commutative_groups`: module overview of multiplicative second exterior powers of
  commutative groups.
- `def:wedge2_exterior_power`: `IsAlternatingMulBilinear`, `isAlternatingMulBilinear_def`,
  `isAlternatingMulBilinear_iff`, `wedge2RelSet`, `wedge2RelSet_def`, `wedge2RelSubgroup`,
  `wedge2RelSubgroup_def`, `Wedge2`, `Wedge2.mkHom`, `Wedge2.mkHom_def`,
  `Wedge2.mkHom_eq_zero_iff`, `Wedge2.mkHom_of`, `UnitWedge2`, `Wedge2.wedge2`, `wedge2_def`,
  `wedge2_eq_mkHom`.
- `lem:wedge2_universal_property`: `IsAlternatingMulBilinear.map_mul_left`,
  `IsAlternatingMulBilinear.map_mul_right`, `IsAlternatingMulBilinear.map_self`,
  `IsAlternatingMulBilinear.map_one_left`, `IsAlternatingMulBilinear.map_one_right`,
  `IsAlternatingMulBilinear.map_inv_left`, `IsAlternatingMulBilinear.map_inv_right`,
  `IsAlternatingMulBilinear.map_inv_inv`, `IsAlternatingMulBilinear.map_swap`,
  `IsAlternatingMulBilinear.map_zpow_left`, `IsAlternatingMulBilinear.map_zpow_right`,
  `wedge2_mul_left`, `wedge2_mul_right`, `wedge2_self`, `isAlternatingMulBilinear_wedge2`,
  `wedge2_one_left`, `wedge2_one_right`, `wedge2_inv_left`, `wedge2_inv_right`, `wedge2_inv_inv`,
  `wedge2_swap`, `wedge2_zpow_left`, `wedge2_zpow_right`, `Wedge2.lift`, `Wedge2.lift_wedge2`,
  `Wedge2.hom_ext`, `Wedge2.hom_eq_iff`, `Wedge2.lift_unique`, `Wedge2.liftEquiv`,
  `Wedge2.liftEquiv_apply_coe`, `Wedge2.liftEquiv_apply`, `Wedge2.liftEquiv_symm_apply`.
- `prop:wedge2_functoriality_cyclic`: `Wedge2.map`, `Wedge2.map_wedge2`, `Wedge2.map_id`,
  `Wedge2.map_comp`, `Wedge2.map_surjective`, `Wedge2.mapEquiv`, `Wedge2.mapEquiv_apply`,
  `Wedge2.mapEquiv_symm_apply`, `Wedge2.mapEquiv_refl`, `Wedge2.mapEquiv_symm`,
  `Wedge2.mapEquiv_trans`, `mapWedge2`, `mapWedge2_wedge2`, `mapWedge2_id`, `mapWedge2_comp`,
  `wedge2_eq_zero_of_isCyclic`, `Wedge2.subsingleton_of_isCyclic`.
- `thm:wedge2_iso_exterior_power`: `detMulBilinearWitness`, `detMulBilinearWitness_def`,
  `isAlternatingMulBilinear_detMulBilinearWitness`, `detMulBilinearWitness_basis`,
  `exists_isAlternatingMulBilinear`, `not_isAlternatingMulBilinear_const_one`,
  `exists_not_isAlternatingMulBilinear`, `wedge2_basis_ne_zero`, `Wedge2.instNontrivialIntProd`,
  `IsAlternatingMulBilinear.toAlternatingMap`, `IsAlternatingMulBilinear.toAlternatingMap_apply`,
  `isAlternatingMulBilinear_of_alternatingMap`, `Wedge2.equivExteriorPower`,
  `Wedge2.equivExteriorPower_apply_wedge2`, `Wedge2.equivExteriorPower_symm_apply_ιMulti`,
  `Wedge2.equivExteriorPower_map`.
-/

@[expose] public section

section AlternatingMulBilinear

variable {G : Type*} [CommGroup G] {M : Type*} [AddCommGroup M]

/-- Let $G$ be a commutative group and $M$ an additive commutative group. A binary map
$f : G \to G \to M$ is alternating multiplicatively bilinear if it is a homomorphism in each
argument and vanishes on the diagonal $f(u, u) = 0$. -/
def IsAlternatingMulBilinear (f : G → G → M) : Prop :=
  (∀ u₁ u₂ v, f (u₁ * u₂) v = f u₁ v + f u₂ v) ∧
    (∀ u v₁ v₂, f u (v₁ * v₂) = f u v₁ + f u v₂) ∧
    (∀ u, f u u = 0)

/-- Definitional equality for `IsAlternatingMulBilinear`. -/
lemma isAlternatingMulBilinear_def (f : G → G → M) :
    IsAlternatingMulBilinear f =
      ((∀ u₁ u₂ v, f (u₁ * u₂) v = f u₁ v + f u₂ v) ∧
        (∀ u v₁ v₂, f u (v₁ * v₂) = f u v₁ + f u v₂) ∧
        (∀ u, f u u = 0)) :=
  rfl

/-- Unfolding characterization of an alternating multiplicatively bilinear binary map
$f : G \to G \to M$. -/
@[simp, grind =]
theorem isAlternatingMulBilinear_iff {f : G → G → M} :
    IsAlternatingMulBilinear f ↔
      (∀ u₁ u₂ v, f (u₁ * u₂) v = f u₁ v + f u₂ v) ∧
        (∀ u v₁ v₂, f u (v₁ * v₂) = f u v₁ + f u v₂) ∧
        (∀ u, f u u = 0) :=
  Iff.rfl

/-- An alternating multiplicatively bilinear map is additive in its first multiplicative
argument: $f(u_1 u_2, v) = f(u_1, v) + f(u_2, v)$. -/
theorem IsAlternatingMulBilinear.map_mul_left {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (u₁ u₂ v : G) : f (u₁ * u₂) v = f u₁ v + f u₂ v :=
  hf.1 u₁ u₂ v

/-- An alternating multiplicatively bilinear map is additive in its second multiplicative
argument: $f(u, v_1 v_2) = f(u, v_1) + f(u, v_2)$. -/
theorem IsAlternatingMulBilinear.map_mul_right {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (u v₁ v₂ : G) : f u (v₁ * v₂) = f u v₁ + f u v₂ :=
  hf.2.1 u v₁ v₂

/-- An alternating multiplicatively bilinear map vanishes on repeated arguments:
$f(u, u) = 0$. -/
theorem IsAlternatingMulBilinear.map_self {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (u : G) : f u u = 0 :=
  hf.2.2 u

/-- An alternating multiplicatively bilinear map vanishes when its first argument is $1$:
$f(1, v) = 0$. -/
theorem IsAlternatingMulBilinear.map_one_left {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (v : G) : f 1 v = 0 := by
  have h : f 1 v + f 1 v = f 1 v + 0 := by
    rw [← hf.map_mul_left, one_mul, add_zero]
  exact add_left_cancel h

/-- An alternating multiplicatively bilinear map vanishes when its second argument is $1$:
$f(u, 1) = 0$. -/
theorem IsAlternatingMulBilinear.map_one_right {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (u : G) : f u 1 = 0 := by
  have h : f u 1 + f u 1 = f u 1 + 0 := by
    rw [← hf.map_mul_right, one_mul, add_zero]
  exact add_left_cancel h

/-- Inverting the first argument negates an alternating multiplicatively bilinear map:
$f(u^{-1}, v) = -f(u, v)$. -/
theorem IsAlternatingMulBilinear.map_inv_left {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (u v : G) : f u⁻¹ v = -f u v :=
  eq_neg_of_add_eq_zero_left
    ((hf.map_mul_left u⁻¹ u v).symm.trans (by rw [inv_mul_cancel, hf.map_one_left]))

/-- Inverting the second argument negates an alternating multiplicatively bilinear map:
$f(u, v^{-1}) = -f(u, v)$. -/
theorem IsAlternatingMulBilinear.map_inv_right {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (u v : G) : f u v⁻¹ = -f u v :=
  eq_neg_of_add_eq_zero_left
    ((hf.map_mul_right u v⁻¹ v).symm.trans (by rw [inv_mul_cancel, hf.map_one_right]))

/-- Inverting both arguments leaves an alternating multiplicatively bilinear map invariant:
$f(u^{-1}, v^{-1}) = f(u, v)$. -/
theorem IsAlternatingMulBilinear.map_inv_inv {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (u v : G) : f u⁻¹ v⁻¹ = f u v := by
  rw [hf.map_inv_left, hf.map_inv_right, neg_neg]

/-- Skew-symmetry of an alternating multiplicatively bilinear map:
$f(u, v) = -f(v, u)$. -/
theorem IsAlternatingMulBilinear.map_swap {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (u v : G) : f u v = -f v u := by
  refine eq_neg_of_add_eq_zero_left ?_
  have h := hf.map_self (u * v)
  rw [hf.map_mul_left, hf.map_mul_right, hf.map_mul_right, hf.map_self, hf.map_self,
    zero_add, add_zero] at h
  exact h

/-- Integer powers in the first argument pull out as $\mathbb{Z}$-scalar multiples under an
alternating multiplicatively bilinear map: $f(u^m, v) = m \cdot f(u, v)$. -/
theorem IsAlternatingMulBilinear.map_zpow_left {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (m : ℤ) (u v : G) : f (u ^ m) v = m • f u v := by
  let g : Additive G →+ M := AddMonoidHom.mk' (fun a ↦ f (Additive.toMul a) v)
    (fun a b ↦ by simp only [toMul_add]; exact hf.map_mul_left _ _ _)
  exact map_zsmul g m (Additive.ofMul u)

/-- Integer powers in the second argument pull out as $\mathbb{Z}$-scalar multiples under an
alternating multiplicatively bilinear map: $f(u, v^n) = n \cdot f(u, v)$. -/
theorem IsAlternatingMulBilinear.map_zpow_right {f : G → G → M} (hf : IsAlternatingMulBilinear f)
    (n : ℤ) (u v : G) : f u (v ^ n) = n • f u v := by
  let g : Additive G →+ M := AddMonoidHom.mk' (fun b ↦ f u (Additive.toMul b))
    (fun a b ↦ by simp only [toMul_add]; exact hf.map_mul_right _ _ _)
  exact map_zsmul g n (Additive.ofMul v)

end AlternatingMulBilinear

section Wedge2Quotient

variable {G : Type*} [CommGroup G]

variable (G) in
/-- Generating relation set in $\mathbb{Z}[G \times G]$ for the multiplicative second exterior
power $\Lambda^2 G$. -/
def wedge2RelSet : Set (FreeAddCommGroup (G × G)) :=
  {x | (∃ u₁ u₂ v : G, x = FreeAddCommGroup.of (u₁ * u₂, v) -
        FreeAddCommGroup.of (u₁, v) - FreeAddCommGroup.of (u₂, v)) ∨
      (∃ u v₁ v₂ : G, x = FreeAddCommGroup.of (u, v₁ * v₂) -
        FreeAddCommGroup.of (u, v₁) - FreeAddCommGroup.of (u, v₂)) ∨
      (∃ u : G, x = FreeAddCommGroup.of (u, u))}

variable (G) in
/-- Definitional equality for `wedge2RelSet`. -/
lemma wedge2RelSet_def :
    wedge2RelSet G =
      {x | (∃ u₁ u₂ v : G, x = FreeAddCommGroup.of (u₁ * u₂, v) -
            FreeAddCommGroup.of (u₁, v) - FreeAddCommGroup.of (u₂, v)) ∨
          (∃ u v₁ v₂ : G, x = FreeAddCommGroup.of (u, v₁ * v₂) -
            FreeAddCommGroup.of (u, v₁) - FreeAddCommGroup.of (u, v₂)) ∨
          (∃ u : G, x = FreeAddCommGroup.of (u, u))} :=
  rfl

variable (G) in
/-- Relation subgroup of $\mathbb{Z}[G \times G]$ defining the multiplicative second exterior
power $\Lambda^2 G$. -/
def wedge2RelSubgroup : AddSubgroup (FreeAddCommGroup (G × G)) :=
  AddSubgroup.closure (wedge2RelSet G)

variable (G) in
/-- Definitional equality for `wedge2RelSubgroup`. -/
lemma wedge2RelSubgroup_def :
    wedge2RelSubgroup G = AddSubgroup.closure (wedge2RelSet G) :=
  rfl

variable (G) in
/-- The multiplicative second exterior power $\Lambda^2 G$ of a commutative group $G$. -/
def Wedge2 : Type _ := FreeAddCommGroup (G × G) ⧸ wedge2RelSubgroup G
deriving AddCommGroup

/-- Canonical additive quotient projection $\mathbb{Z}[G \times G] \to+ \Lambda^2 G$. -/
def Wedge2.mkHom : FreeAddCommGroup (G × G) →+ Wedge2 G where
  toFun := QuotientAddGroup.mk
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional evaluation of `Wedge2.mkHom`. -/
lemma Wedge2.mkHom_def (x : FreeAddCommGroup (G × G)) :
    Wedge2.mkHom x = QuotientAddGroup.mk x :=
  rfl

/-- A formal linear combination of pairs in $G \times G$ maps to zero in $\Lambda^2 G$ if and
only if it belongs to `wedge2RelSubgroup G`. -/
lemma Wedge2.mkHom_eq_zero_iff (x : FreeAddCommGroup (G × G)) :
    Wedge2.mkHom x = 0 ↔ x ∈ wedge2RelSubgroup G :=
  QuotientAddGroup.eq_zero_iff x

namespace Wedge2

/-- The pure exterior wedge product $u \wedge v \in \Lambda^2 G$ of two elements $u, v \in G$. -/
def wedge2 (u v : G) : Wedge2 G := QuotientAddGroup.mk (FreeAddCommGroup.of (u, v))

end Wedge2

export Wedge2 (wedge2)

/-- The canonical quotient projection $\mathbb{Z}[G \times G] \to+ \Lambda^2 G$ sends a formal
generator $(u, v)$ to the pure wedge $u \wedge v$. -/
@[simp, grind =]
theorem Wedge2.mkHom_of (p : G × G) :
    Wedge2.mkHom (FreeAddCommGroup.of p) = wedge2 p.1 p.2 :=
  rfl

/-- Definitional equality for the pure exterior wedge product `wedge2 u v`. -/
lemma wedge2_def (u v : G) : wedge2 u v = QuotientAddGroup.mk (FreeAddCommGroup.of (u, v)) := rfl

/-- The pure wedge product $u \wedge v$ equals the image of the generator $(u, v)$ under the
canonical quotient homomorphism `Wedge2.mkHom`. -/
lemma wedge2_eq_mkHom (u v : G) : wedge2 u v = Wedge2.mkHom (FreeAddCommGroup.of (u, v)) := rfl

/-- Left multiplicativity in $\Lambda^2 G$: $(u_1 u_2) \wedge v = u_1 \wedge v + u_2 \wedge v$. -/
@[simp, grind =]
theorem wedge2_mul_left (u₁ u₂ v : G) : wedge2 (u₁ * u₂) v = wedge2 u₁ v + wedge2 u₂ v := by
  rw [wedge2_eq_mkHom, wedge2_eq_mkHom, wedge2_eq_mkHom, ← sub_eq_zero, ← map_add, ← map_sub,
    Wedge2.mkHom_eq_zero_iff, ← sub_sub]
  exact AddSubgroup.subset_closure (Or.inl ⟨u₁, u₂, v, rfl⟩)

/-- Right multiplicativity in $\Lambda^2 G$: $u \wedge (v_1 v_2) = u \wedge v_1 + u \wedge v_2$. -/
@[simp, grind =]
theorem wedge2_mul_right (u v₁ v₂ : G) :
    wedge2 u (v₁ * v₂) = wedge2 u v₁ + wedge2 u v₂ := by
  rw [wedge2_eq_mkHom, wedge2_eq_mkHom, wedge2_eq_mkHom, ← sub_eq_zero, ← map_add, ← map_sub,
    Wedge2.mkHom_eq_zero_iff, ← sub_sub]
  exact AddSubgroup.subset_closure (Or.inr (Or.inl ⟨u, v₁, v₂, rfl⟩))

/-- The alternating identity $u \wedge u = 0$ in $\Lambda^2 G$. -/
@[simp, grind =]
theorem wedge2_self (u : G) : wedge2 u u = 0 := by
  rw [wedge2_eq_mkHom, Wedge2.mkHom_eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr (Or.inr ⟨u, rfl⟩))

/-- The canonical exterior product $(u, v) \mapsto u \wedge v$ into $\Lambda^2 G$ is alternating
multiplicatively bilinear. -/
theorem isAlternatingMulBilinear_wedge2 : IsAlternatingMulBilinear (wedge2 (G := G)) :=
  ⟨wedge2_mul_left, wedge2_mul_right, wedge2_self⟩

/-- Left identity property of the exterior product in $\Lambda^2 G$: $1 \wedge v = 0$. -/
@[simp, grind =]
theorem wedge2_one_left (v : G) : wedge2 (1 : G) v = 0 :=
  isAlternatingMulBilinear_wedge2.map_one_left v

/-- Right identity property of the exterior product in $\Lambda^2 G$: $u \wedge 1 = 0$. -/
@[simp, grind =]
theorem wedge2_one_right (u : G) : wedge2 u (1 : G) = 0 :=
  isAlternatingMulBilinear_wedge2.map_one_right u

/-- Left inversion property of the exterior product in $\Lambda^2 G$:
$u^{-1} \wedge v = -(u \wedge v)$. -/
@[simp, grind =]
theorem wedge2_inv_left (u v : G) : wedge2 u⁻¹ v = -wedge2 u v :=
  isAlternatingMulBilinear_wedge2.map_inv_left u v

/-- Right inversion property of the exterior product in $\Lambda^2 G$:
$u \wedge v^{-1} = -(u \wedge v)$. -/
@[simp, grind =]
theorem wedge2_inv_right (u v : G) : wedge2 u v⁻¹ = -wedge2 u v :=
  isAlternatingMulBilinear_wedge2.map_inv_right u v

/-- Simultaneous inversion of both factors leaves the exterior product invariant in
$\Lambda^2 G$: $u^{-1} \wedge v^{-1} = u \wedge v$. -/
theorem wedge2_inv_inv (u v : G) : wedge2 u⁻¹ v⁻¹ = wedge2 u v :=
  isAlternatingMulBilinear_wedge2.map_inv_inv u v

/-- Skew-symmetry of the exterior product: $u \wedge v = -(v \wedge u)$ in $\Lambda^2 G$. -/
theorem wedge2_swap (u v : G) : wedge2 u v = -wedge2 v u :=
  isAlternatingMulBilinear_wedge2.map_swap u v

/-- Left integer-power homogeneity of the exterior product in $\Lambda^2 G$:
$u^m \wedge v = m \cdot (u \wedge v)$. -/
@[simp, grind =]
theorem wedge2_zpow_left (m : ℤ) (u v : G) : wedge2 (u ^ m) v = m • wedge2 u v :=
  isAlternatingMulBilinear_wedge2.map_zpow_left m u v

/-- Right integer-power homogeneity of the exterior product in $\Lambda^2 G$:
$u \wedge v^n = n \cdot (u \wedge v)$. -/
@[simp, grind =]
theorem wedge2_zpow_right (n : ℤ) (u v : G) : wedge2 u (v ^ n) = n • wedge2 u v :=
  isAlternatingMulBilinear_wedge2.map_zpow_right n u v

end Wedge2Quotient

/-- The second exterior power $\Lambda^2 A^\times$ of the unit group of a commutative monoid
$A$. -/
abbrev UnitWedge2 (A : Type*) [CommMonoid A] : Type _ := Wedge2 Aˣ

section UniversalProperty

variable {G : Type*} [CommGroup G] {M : Type*} [AddCommGroup M]

/-- Universal lifting property of $\Lambda^2 G$: an alternating multiplicatively bilinear map
$f : G \to G \to M$ descends to an additive homomorphism $\Lambda^2 G \to+ M$. -/
def Wedge2.lift (f : G → G → M) (hf : IsAlternatingMulBilinear f) : Wedge2 G →+ M :=
  QuotientAddGroup.lift (wedge2RelSubgroup G) (FreeAddCommGroup.lift fun p : G × G ↦ f p.1 p.2)
    ((AddSubgroup.closure_le _).2 (by
      rcases hf with ⟨hmul₁, hmul₂, hself⟩
      rintro y (⟨u₁, u₂, v, rfl⟩ | ⟨u, v₁, v₂, rfl⟩ | ⟨u, rfl⟩)
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub,
          FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of,
          FreeAddCommGroup.lift_apply_of, hmul₁ u₁ u₂ v, sub_sub, sub_self]
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub,
          FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of,
          FreeAddCommGroup.lift_apply_of, hmul₂ u v₁ v₂, sub_sub, sub_self]
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, FreeAddCommGroup.lift_apply_of, hself u]))

/-- The universal lift $\tilde{f} : \Lambda^2 G \to+ M$ of an alternating multiplicatively
bilinear map $f$ evaluates to $f(u, v)$ on a pure wedge $u \wedge v$. -/
@[simp, grind =]
theorem Wedge2.lift_wedge2 (f : G → G → M) (hf : IsAlternatingMulBilinear f) (u v : G) :
    Wedge2.lift f hf (wedge2 u v) = f u v :=
  FreeAddCommGroup.lift_apply_of (fun p : G × G ↦ f p.1 p.2) (u, v)

/-- Two additive homomorphisms out of $\Lambda^2 G$ are equal if they agree on all pure wedges. -/
@[ext]
theorem Wedge2.hom_ext {φ ψ : Wedge2 G →+ M}
    (h : ∀ u v : G, φ (wedge2 u v) = ψ (wedge2 u v)) : φ = ψ := by
  apply QuotientAddGroup.addMonoidHom_ext
  ext ⟨u, v⟩
  exact h u v

/-- Two additive homomorphisms out of $\Lambda^2 G$ are equal if and only if they agree on all
pure wedges $u \wedge v$. -/
theorem Wedge2.hom_eq_iff {φ ψ : Wedge2 G →+ M} :
    φ = ψ ↔ ∀ u v : G, φ (wedge2 u v) = ψ (wedge2 u v) :=
  ⟨fun h u v ↦ DFunLike.congr_fun h (wedge2 u v), Wedge2.hom_ext⟩

/-- Uniqueness in the universal property of $\Lambda^2 G$: any additive homomorphism
$\varphi : \Lambda^2 G \to+ M$ satisfying $\varphi(u \wedge v) = f(u, v)$ equals the universal
lift of $f$. -/
theorem Wedge2.lift_unique {f : G → G → M} (hf : IsAlternatingMulBilinear f) {φ : Wedge2 G →+ M}
    (hφ : ∀ u v : G, φ (wedge2 u v) = f u v) : φ = Wedge2.lift f hf :=
  Wedge2.hom_ext fun u v ↦ (hφ u v).trans (Wedge2.lift_wedge2 f hf u v).symm

/-- Universal property of $\Lambda^2 G$ as a bijection between additive homomorphisms
$\Lambda^2 G \to+ M$ and alternating multiplicatively bilinear maps $G \to G \to M$. -/
def Wedge2.liftEquiv : (Wedge2 G →+ M) ≃ {f : G → G → M // IsAlternatingMulBilinear f} where
  toFun φ := ⟨fun u v ↦ φ (wedge2 u v),
    ⟨fun u₁ u₂ v ↦ (congrArg φ (wedge2_mul_left u₁ u₂ v)).trans (map_add φ _ _),
      fun u v₁ v₂ ↦ (congrArg φ (wedge2_mul_right u v₁ v₂)).trans (map_add φ _ _),
      fun u ↦ (congrArg φ (wedge2_self u)).trans (map_zero φ)⟩⟩
  invFun f := Wedge2.lift f.val f.property
  left_inv _ := (Wedge2.lift_unique _ fun _ _ ↦ rfl).symm
  right_inv f :=
    Subtype.ext <| funext fun u ↦ funext fun v ↦ Wedge2.lift_wedge2 f.val f.property u v

/-- Underlying binary map associated to $\varphi : \Lambda^2 G \to+ M$ under the universal
equivalence of $\Lambda^2 G$. -/
@[grind =]
theorem Wedge2.liftEquiv_apply_coe (φ : Wedge2 G →+ M) :
    (Wedge2.liftEquiv φ : G → G → M) = fun u v ↦ φ (wedge2 u v) :=
  rfl

/-- Evaluation of the universal equivalence of $\Lambda^2 G$ on $u, v \in G$. -/
@[simp, grind =]
theorem Wedge2.liftEquiv_apply (φ : Wedge2 G →+ M) (u v : G) :
    (Wedge2.liftEquiv φ : G → G → M) u v = φ (wedge2 u v) :=
  rfl

/-- Inverse of the universal equivalence of $\Lambda^2 G$ is the universal lift. -/
@[simp, grind =]
theorem Wedge2.liftEquiv_symm_apply
    (f : {f : G → G → M // IsAlternatingMulBilinear f}) :
    Wedge2.liftEquiv.symm f = Wedge2.lift f.val f.property :=
  rfl

end UniversalProperty

section Functoriality

variable {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K]

/-- Functoriality of $\Lambda^2$ with respect to group homomorphisms $\varphi : G \to* H$. -/
def Wedge2.map (φ : G →* H) : Wedge2 G →+ Wedge2 H :=
  Wedge2.lift (fun u v ↦ wedge2 (φ u) (φ v))
    ⟨fun u₁ u₂ v ↦ by simp only [map_mul, wedge2_mul_left],
      fun u v₁ v₂ ↦ by simp only [map_mul, wedge2_mul_right],
      fun u ↦ wedge2_self (φ u)⟩

/-- The functorial pushforward $\Lambda^2 \varphi : \Lambda^2 G \to+ \Lambda^2 H$ maps a pure
wedge $u \wedge v$ to $\varphi(u) \wedge \varphi(v)$. -/
@[simp, grind =]
theorem Wedge2.map_wedge2 (φ : G →* H) (u v : G) :
    Wedge2.map φ (wedge2 u v) = wedge2 (φ u) (φ v) :=
  rfl

/-- Functoriality of $\Lambda^2$ preserves the identity homomorphism:
$\Lambda^2(\mathrm{id}_G) = \mathrm{id}_{\Lambda^2 G}$. -/
@[simp]
theorem Wedge2.map_id : Wedge2.map (MonoidHom.id G) = AddMonoidHom.id (Wedge2 G) := by
  ext u v
  simp only [Wedge2.map_wedge2, MonoidHom.id_apply, AddMonoidHom.id_apply]

/-- Functoriality of $\Lambda^2$ preserves composition of group homomorphisms:
$\Lambda^2(\psi \circ \varphi) = \Lambda^2 \psi \circ \Lambda^2 \varphi$. -/
theorem Wedge2.map_comp (ψ : H →* K) (φ : G →* H) :
    Wedge2.map (ψ.comp φ) = (Wedge2.map ψ).comp (Wedge2.map φ) := by
  ext u v
  simp only [Wedge2.map_wedge2, MonoidHom.comp_apply, AddMonoidHom.comp_apply]

/-- A surjective group homomorphism $\varphi : G \to* H$ induces a surjective additive
homomorphism $\Lambda^2 \varphi : \Lambda^2 G \to+ \Lambda^2 H$. -/
theorem Wedge2.map_surjective {φ : G →* H} (hφ : Function.Surjective φ) :
    Function.Surjective (Wedge2.map φ) := by
  intro y
  change y ∈ (Wedge2.map φ).range
  refine QuotientAddGroup.induction_on y fun z ↦
    FreeAddCommGroup.induction_on z (Wedge2.map φ).range.zero_mem ?_
      (fun _ ih ↦ (Wedge2.map φ).range.neg_mem ih)
      (fun _ _ ih₁ ih₂ ↦ (Wedge2.map φ).range.add_mem ih₁ ih₂)
  rintro ⟨u', v'⟩
  obtain ⟨u, rfl⟩ := hφ u'
  obtain ⟨v, rfl⟩ := hφ v'
  exact ⟨wedge2 u v, Wedge2.map_wedge2 φ u v⟩

/-- A multiplicative isomorphism $e : G \simeq* H$ induces an additive isomorphism
$\Lambda^2 G \simeq+ \Lambda^2 H$. -/
def Wedge2.mapEquiv (e : G ≃* H) : Wedge2 G ≃+ Wedge2 H :=
  AddMonoidHom.toAddEquiv (Wedge2.map e.toMonoidHom) (Wedge2.map e.symm.toMonoidHom)
    (Wedge2.hom_ext fun u v ↦ by
      simp only [AddMonoidHom.comp_apply, Wedge2.map_wedge2, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply, AddMonoidHom.id_apply])
    (Wedge2.hom_ext fun u v ↦ by
      simp only [AddMonoidHom.comp_apply, Wedge2.map_wedge2, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, AddMonoidHom.id_apply])

/-- Forward action of the additive equivalence $\Lambda^2 G \simeq+ \Lambda^2 H$ induced by a
group isomorphism $e : G \simeq* H$. -/
@[simp, grind =]
theorem Wedge2.mapEquiv_apply (e : G ≃* H) (x : Wedge2 G) :
    Wedge2.mapEquiv e x = Wedge2.map e.toMonoidHom x :=
  rfl

/-- Inverse action of the additive equivalence $\Lambda^2 G \simeq+ \Lambda^2 H$ induced by a
group isomorphism $e : G \simeq* H$. -/
@[grind =]
theorem Wedge2.mapEquiv_symm_apply (e : G ≃* H) (y : Wedge2 H) :
    (Wedge2.mapEquiv e).symm y = Wedge2.map e.symm.toMonoidHom y :=
  rfl

/-- The identity group isomorphism induces the identity additive equivalence on $\Lambda^2 G$. -/
@[simp]
theorem Wedge2.mapEquiv_refl : Wedge2.mapEquiv (MulEquiv.refl G) = AddEquiv.refl (Wedge2 G) :=
  AddEquiv.ext fun x ↦ DFunLike.congr_fun (Wedge2.map_id (G := G)) x

/-- Symmetry compatibility of the additive equivalence on $\Lambda^2$ induced by
$e : G \simeq* H$. -/
@[simp]
theorem Wedge2.mapEquiv_symm (e : G ≃* H) :
    (Wedge2.mapEquiv e).symm = Wedge2.mapEquiv e.symm :=
  rfl

/-- Composition compatibility of the additive equivalence on $\Lambda^2$ across group
isomorphisms. -/
theorem Wedge2.mapEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    Wedge2.mapEquiv (e₁.trans e₂) = (Wedge2.mapEquiv e₁).trans (Wedge2.mapEquiv e₂) := by
  ext x
  simp only [Wedge2.mapEquiv_apply, AddEquiv.trans_apply]
  exact DFunLike.congr_fun (Wedge2.map_comp e₂.toMonoidHom e₁.toMonoidHom) x

end Functoriality

section UnitFunctoriality

variable {A B C : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring C]

/-- Functoriality of $\Lambda^2 A^\times$ under a semiring homomorphism $f : A \to+* B$. -/
def mapWedge2 (f : A →+* B) : UnitWedge2 A →+ UnitWedge2 B :=
  Wedge2.map (Units.map f.toMonoidHom)

/-- The functorial pushforward $\Lambda^2 A^\times \to+ \Lambda^2 B^\times$ induced by a semiring
homomorphism $f : A \to+* B$ maps $u \wedge v$ to $f^\times(u) \wedge f^\times(v)$. -/
@[simp, grind =]
theorem mapWedge2_wedge2 (f : A →+* B) (u v : Aˣ) :
    mapWedge2 f (wedge2 u v) = wedge2 (Units.map f.toMonoidHom u) (Units.map f.toMonoidHom v) :=
  rfl

variable (A) in
/-- Functoriality of $\Lambda^2 A^\times$ preserves the identity semiring homomorphism. -/
@[simp]
theorem mapWedge2_id :
    mapWedge2 (RingHom.id A) = AddMonoidHom.id (UnitWedge2 A) := by
  ext u v
  rfl

/-- Functoriality of $\Lambda^2 A^\times$ preserves composition of semiring homomorphisms. -/
theorem mapWedge2_comp (g : B →+* C) (f : A →+* B) :
    mapWedge2 (g.comp f) = (mapWedge2 g).comp (mapWedge2 f) := by
  ext u v
  rfl

end UnitFunctoriality

section Cyclic

variable {G : Type*} [CommGroup G] [IsCyclic G]

/-- Every pure exterior product $u \wedge v$ in $\Lambda^2 G$ vanishes when $G$ is cyclic. -/
theorem wedge2_eq_zero_of_isCyclic (u v : G) : wedge2 u v = 0 := by
  obtain ⟨g, hg⟩ := exists_zpow_surjective G
  obtain ⟨m, rfl⟩ := hg u
  obtain ⟨n, rfl⟩ := hg v
  rw [wedge2_zpow_left, wedge2_zpow_right, wedge2_self, smul_zero, smul_zero]

/-- The multiplicative second exterior power $\Lambda^2 G$ of a cyclic commutative group $G$ is a
subsingleton. -/
theorem Wedge2.subsingleton_of_isCyclic : Subsingleton (Wedge2 G) := by
  have hid : AddMonoidHom.id (Wedge2 G) = 0 :=
    Wedge2.hom_ext fun u v ↦ wedge2_eq_zero_of_isCyclic u v
  exact ⟨fun x y ↦
    (DFunLike.congr_fun hid x).trans (DFunLike.congr_fun hid y).symm⟩

end Cyclic

section DeterminantWitness

/-- Explicit $2 \times 2$ integer determinant map on the multiplicative group of $\mathbb{Z}^2$. -/
def detMulBilinearWitness (u v : Multiplicative (ℤ × ℤ)) : ℤ :=
  (Multiplicative.toAdd u).1 * (Multiplicative.toAdd v).2 -
    (Multiplicative.toAdd u).2 * (Multiplicative.toAdd v).1

/-- Definitional equality for `detMulBilinearWitness`. -/
lemma detMulBilinearWitness_def (u v : Multiplicative (ℤ × ℤ)) :
    detMulBilinearWitness u v =
      (Multiplicative.toAdd u).1 * (Multiplicative.toAdd v).2 -
        (Multiplicative.toAdd u).2 * (Multiplicative.toAdd v).1 :=
  rfl

/-- The $2 \times 2$ integer determinant map on the multiplicative group of $\mathbb{Z}^2$ is an
alternating multiplicatively bilinear map. -/
theorem isAlternatingMulBilinear_detMulBilinearWitness :
    IsAlternatingMulBilinear detMulBilinearWitness :=
  ⟨fun _ _ _ ↦ by
      simp only [detMulBilinearWitness, toAdd_mul, Prod.fst_add, Prod.snd_add]; ring,
    fun _ _ _ ↦ by
      simp only [detMulBilinearWitness, toAdd_mul, Prod.fst_add, Prod.snd_add]; ring,
    fun _ ↦ by simp only [detMulBilinearWitness]; ring⟩

/-- The $2 \times 2$ integer determinant map evaluates to $1$ on the standard basis pair of
$\mathbb{Z}^2$. -/
@[simp]
theorem detMulBilinearWitness_basis :
    detMulBilinearWitness (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = 1 :=
  rfl

/-- Non-vacuity witness: there exists an alternating multiplicatively bilinear map on the
multiplicative group of $\mathbb{Z}^2$. -/
theorem exists_isAlternatingMulBilinear :
    ∃ f : Multiplicative (ℤ × ℤ) → Multiplicative (ℤ × ℤ) → ℤ,
      IsAlternatingMulBilinear f :=
  ⟨detMulBilinearWitness, isAlternatingMulBilinear_detMulBilinearWitness⟩

/-- The constant map $\Gamma_2 \times \Gamma_2 \to \mathbb{Z}$ with value $1$ on the
multiplicative group of $\mathbb{Z}^2$ is not alternating multiplicatively bilinear. -/
theorem not_isAlternatingMulBilinear_const_one :
    ¬ IsAlternatingMulBilinear (fun (_ _ : Multiplicative (ℤ × ℤ)) ↦ (1 : ℤ)) :=
  fun h ↦ one_ne_zero (h.map_self 1)

/-- Non-tautology witness: the constant map $1$ on the multiplicative group of $\mathbb{Z}^2$ is
not alternating multiplicatively bilinear. -/
theorem exists_not_isAlternatingMulBilinear :
    ∃ f : Multiplicative (ℤ × ℤ) → Multiplicative (ℤ × ℤ) → ℤ,
      ¬ IsAlternatingMulBilinear f :=
  ⟨fun _ _ ↦ 1, not_isAlternatingMulBilinear_const_one⟩

/-- The standard basis pure wedge $e_1 \wedge e_2$ in $\Lambda^2(\mathbb{Z}^2)$ is nonzero. -/
theorem wedge2_basis_ne_zero :
    wedge2 (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ≠ 0 := by
  intro h
  have h1 : Wedge2.lift detMulBilinearWitness isAlternatingMulBilinear_detMulBilinearWitness
      (wedge2 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))) = 0 := by
    rw [h, map_zero]
  rw [Wedge2.lift_wedge2, detMulBilinearWitness_basis] at h1
  exact one_ne_zero h1

/-- The multiplicative second exterior power $\Lambda^2(\mathbb{Z}^2)$ is a nontrivial abelian
group. -/
instance Wedge2.instNontrivialIntProd : Nontrivial (Wedge2 (Multiplicative (ℤ × ℤ))) :=
  ⟨⟨_, 0, wedge2_basis_ne_zero⟩⟩

end DeterminantWitness

section ExteriorPowerIso

variable {G H : Type*} [CommGroup G] [CommGroup H] {M : Type*} [AddCommGroup M]

private lemma update_fin2_0 {α : Type*} (a b x : α) : Function.update ![a, b] 0 x = ![x, b] := by
  ext i
  fin_cases i <;> rfl

private lemma update_fin2_1 {α : Type*} (a b x : α) : Function.update ![a, b] 1 x = ![a, x] := by
  ext i
  fin_cases i <;> rfl

private lemma fin2_vec_eta {α : Type*} (v : Fin 2 → α) : ![v 0, v 1] = v := by
  ext i
  fin_cases i <;> rfl

/-- Convert an alternating multiplicatively bilinear map $f : G \to G \to M$ into a
$\mathbb{Z}$-linear alternating map on $G_{\mathrm{add}}^2$. -/
def IsAlternatingMulBilinear.toAlternatingMap {f : G → G → M} (hf : IsAlternatingMulBilinear f) :
    Additive G [⋀^Fin 2]→ₗ[ℤ] M where
  toFun v := f (Additive.toMul (v 0)) (Additive.toMul (v 1))
  map_update_add' v i x y := by
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0), toMul_add]
      exact hf.map_mul_left _ _ _
    · simp only [Fin.mk_one, Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1), toMul_add]
      exact hf.map_mul_right _ _ _
  map_update_smul' v i c x := by
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0), toMul_zsmul]
      exact hf.map_zpow_left c _ _
    · simp only [Fin.mk_one, Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1), toMul_zsmul]
      exact hf.map_zpow_right c _ _
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> try contradiction
    · dsimp at hv; rw [hv]; exact hf.map_self _
    · dsimp at hv; rw [← hv]; exact hf.map_self _

/-- Applying the canonical alternating map on $G_{\mathrm{add}}^2$ evaluates the underlying
bilinear map on the multiplicative components. -/
@[simp, grind =]
theorem IsAlternatingMulBilinear.toAlternatingMap_apply {f : G → G → M}
    (hf : IsAlternatingMulBilinear f) (v : Fin 2 → Additive G) :
    hf.toAlternatingMap v = f (Additive.toMul (v 0)) (Additive.toMul (v 1)) :=
  rfl

/-- Any $\mathbb{Z}$-linear alternating map on $G_{\mathrm{add}}^2$ defines an alternating
multiplicatively bilinear map $G \to G \to M$. -/
theorem isAlternatingMulBilinear_of_alternatingMap (F : Additive G [⋀^Fin 2]→ₗ[ℤ] M) :
    IsAlternatingMulBilinear (fun u v : G ↦ F ![Additive.ofMul u, Additive.ofMul v]) := by
  refine ⟨fun u₁ u₂ v ↦ ?_, fun u v₁ v₂ ↦ ?_, fun u ↦ ?_⟩
  · have h := F.map_update_add ![Additive.ofMul u₁, Additive.ofMul v] 0
      (Additive.ofMul u₁) (Additive.ofMul u₂)
    simp only [update_fin2_0, ← ofMul_mul] at h
    exact h
  · have h := F.map_update_add ![Additive.ofMul u, Additive.ofMul v₁] 1
      (Additive.ofMul v₁) (Additive.ofMul v₂)
    simp only [update_fin2_1, ← ofMul_mul] at h
    exact h
  · exact F.map_eq_zero_of_eq ![Additive.ofMul u, Additive.ofMul u] (i := 0) (j := 1) rfl
      Fin.zero_ne_one

variable (G) in
/-- Canonical additive group isomorphism
$\Lambda^2 G \simeq+ \bigwedge^2_{\mathbb{Z}} G_{\mathrm{add}}$ between the multiplicative second
exterior power of a commutative group $G$ and the second $\mathbb{Z}$-module exterior power of its
underlying additive group. -/
noncomputable def Wedge2.equivExteriorPower : Wedge2 G ≃+ ⋀[ℤ]^2 (Additive G) :=
  AddMonoidHom.toAddEquiv
    (Wedge2.lift (fun u v ↦ exteriorPower.ιMulti ℤ 2 ![Additive.ofMul u, Additive.ofMul v])
      (isAlternatingMulBilinear_of_alternatingMap (exteriorPower.ιMulti ℤ 2)))
    (exteriorPower.alternatingMapLinearEquiv
      (isAlternatingMulBilinear_wedge2 (G := G)).toAlternatingMap).toAddMonoidHom
    (Wedge2.hom_ext fun u v ↦ by
      simp only [AddMonoidHom.comp_apply, Wedge2.lift_wedge2, LinearMap.toAddMonoidHom_coe,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        IsAlternatingMulBilinear.toAlternatingMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        toMul_ofMul, AddMonoidHom.id_apply])
    (by
      let f₁ : Wedge2 G →+ ⋀[ℤ]^2 (Additive G) := Wedge2.lift
        (fun u v ↦ exteriorPower.ιMulti ℤ 2 ![Additive.ofMul u, Additive.ofMul v])
        (isAlternatingMulBilinear_of_alternatingMap (exteriorPower.ιMulti ℤ 2))
      let f₂ : ⋀[ℤ]^2 (Additive G) →+ Wedge2 G := (exteriorPower.alternatingMapLinearEquiv
        (isAlternatingMulBilinear_wedge2 (G := G)).toAlternatingMap).toAddMonoidHom
      have hlin : (f₁.comp f₂).toIntLinearMap = LinearMap.id :=
        exteriorPower.linearMap_ext <| AlternatingMap.ext fun m ↦ by
          change f₁ (f₂ (exteriorPower.ιMulti ℤ 2 m)) = exteriorPower.ιMulti ℤ 2 m
          simp only [f₁, f₂, LinearMap.toAddMonoidHom_coe,
            exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
            IsAlternatingMulBilinear.toAlternatingMap_apply, Wedge2.lift_wedge2,
            ofMul_toMul, fin2_vec_eta m]
      exact AddMonoidHom.ext fun y ↦ DFunLike.congr_fun hlin y)

/-- Forward action of the canonical additive isomorphism
$\Lambda^2 G \simeq+ \bigwedge^2_{\mathbb{Z}} G_{\mathrm{add}}$ on a pure wedge
$u \wedge v \in \Lambda^2 G$. -/
@[simp, grind =]
theorem Wedge2.equivExteriorPower_apply_wedge2 (u v : G) :
    Wedge2.equivExteriorPower G (wedge2 u v) =
      exteriorPower.ιMulti ℤ 2 ![Additive.ofMul u, Additive.ofMul v] :=
  Wedge2.lift_wedge2
    (fun u v ↦ exteriorPower.ιMulti ℤ 2 ![Additive.ofMul u, Additive.ofMul v])
    (isAlternatingMulBilinear_of_alternatingMap (exteriorPower.ιMulti ℤ 2)) u v

/-- Inverse action of the canonical additive isomorphism
$\Lambda^2 G \simeq+ \bigwedge^2_{\mathbb{Z}} G_{\mathrm{add}}$ on a pure exterior power generator
$m_0 \wedge m_1 \in \bigwedge^2_{\mathbb{Z}} G_{\mathrm{add}}$. -/
@[simp, grind =]
theorem Wedge2.equivExteriorPower_symm_apply_ιMulti (m : Fin 2 → Additive G) :
    (Wedge2.equivExteriorPower G).symm (exteriorPower.ιMulti ℤ 2 m) =
      wedge2 (Additive.toMul (m 0)) (Additive.toMul (m 1)) := by
  rw [AddEquiv.symm_apply_eq, Wedge2.equivExteriorPower_apply_wedge2]
  exact congrArg (exteriorPower.ιMulti ℤ 2) (fin2_vec_eta m).symm

/-- Naturality of the canonical isomorphism $\Lambda^2 G \simeq+ \bigwedge^2_{\mathbb{Z}}
G_{\mathrm{add}}$ with respect to group homomorphisms $\varphi : G \to* H$. -/
theorem Wedge2.equivExteriorPower_map (φ : G →* H) (x : Wedge2 G) :
    Wedge2.equivExteriorPower H (Wedge2.map φ x) =
      exteriorPower.map 2 (MonoidHom.toAdditive φ).toIntLinearMap
        (Wedge2.equivExteriorPower G x) := by
  let lhs : Wedge2 G →+ ⋀[ℤ]^2 (Additive H) :=
    (Wedge2.equivExteriorPower H).toAddMonoidHom.comp (Wedge2.map φ)
  let rhs : Wedge2 G →+ ⋀[ℤ]^2 (Additive H) :=
    (exteriorPower.map 2 (MonoidHom.toAdditive φ).toIntLinearMap).toAddMonoidHom.comp
      (Wedge2.equivExteriorPower G).toAddMonoidHom
  have h : lhs = rhs := Wedge2.hom_ext fun u v ↦ by
    change Wedge2.equivExteriorPower H (Wedge2.map φ (wedge2 u v)) =
      exteriorPower.map 2 (MonoidHom.toAdditive φ).toIntLinearMap
        (Wedge2.equivExteriorPower G (wedge2 u v))
    rw [Wedge2.map_wedge2, Wedge2.equivExteriorPower_apply_wedge2,
      Wedge2.equivExteriorPower_apply_wedge2, exteriorPower.map_apply_ιMulti]
    refine congrArg (exteriorPower.ιMulti ℤ 2 (M := Additive H)) ?_
    ext i
    fin_cases i <;> rfl
  exact DFunLike.congr_fun h x

end ExteriorPowerIso
