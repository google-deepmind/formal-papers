module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import PaperLib.GroupTheory.ExteriorPower.NonabelianSquare
public import PaperLib.GroupTheory.ExteriorPower.NonabelianTensorMod.Basic
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Non-Abelian Exterior Square Modulo $q$, Centers, Quotient Invariance, and Abelian Case

This module builds on `PaperLib.GroupTheory.ExteriorPower.NonabelianTensorMod.Basic` to
develop the Brown–Loday–Conduché–Rodríguez-Fernández **non-abelian exterior square modulo $q$**
($G \wedge^q G$, `NonabelianExteriorSquareMod q G`) for a group $G$ and $q \in \mathbb{N}$:

1. **Universal presentation of $G \wedge^q G$**: defined as the quotient
   $(G \otimes^q G) / \nabla^q(G)$ with generators `wedgeMod q g h` and `diagWedgeMod q g`,
   universal property `IsExteriorModHom` / `liftExteriorMod` / `exteriorMod_hom_ext`, functoriality
   `mapExteriorMod` and `mapEquivExteriorMod`, conjugation action `conjAutExteriorMod`, integer
   power laws `diagWedgeMod_inv` and `diagWedgeMod_zpow`, and the $q = 0$ identification
   `mulEquivNonabelianExteriorSquare`.
2. **Crossed-module boundary, $q$-Schur multiplier, centers, and quotient invariance**: canonical
   crossed module `etaHom : NonabelianExteriorSquareMod q G →* G` (`range_etaHom`,
   `etaHom_zero_comp`, `instIsCrossedModuleEtaHom`), $q$-Schur multiplier `schurMultiplierMod`,
   $q$-exterior center `exteriorQCenter` and $q$-power exterior center `exteriorQPowerCenter` with
   isomorphism invariance, and quotient invariance `exteriorSquareModQuotientMulEquiv` whenever
   $A \le E^{\wedge, q}(G)$.
3. **Abelian groups and separation witnesses**: commutativity
   `instIsMulCommutative_tensorSquareMod_of_commGroup` and finite generation
   `instFG_tensorSquareMod_of_commGroup_of_fg` of $A \otimes^q A$, plus non-triviality and
   separation witnesses on `Equiv.Perm (Fin 3)` and `Multiplicative (ZMod 4)`.

## Main declarations

- `NonabelianExteriorSquareMod`, `mkExteriorModHom`, `wedgeMod`, `diagWedgeMod`,
  `exteriorSquareMod_subgroup_eq_top`.
- `IsExteriorModHom`, `liftExteriorMod`, `exteriorMod_hom_ext`, `mapExteriorMod`,
  `mapEquivExteriorMod`, `conjAutExteriorMod`, `mulEquivNonabelianExteriorSquare`.
- `etaHom`, `range_etaHom`, `etaHom_zero_comp`, `instIsCrossedModuleEtaHom`, `schurMultiplierMod`,
  `schurMultiplierMod_le_center`.
- `exteriorQCenter`, `exteriorQPowerCenter`, `exteriorSquareModQuotientMulEquiv`.
- `instIsMulCommutative_tensorSquareMod_of_commGroup`, `instFG_tensorSquareMod_of_commGroup_of_fg`.
- `exists_isTensorModHom`, `exists_not_isTensorModHom`, `wedgeMod_swap_fin3_ne_one`,
  `diagWedgeMod_two_ofAdd_one_ne_one`, `subsingleton_exteriorSquareMod_zero_of_isCyclic`,
  `exteriorQCenter_two_zmod4_eq_top`, `exteriorQPowerCenter_two_zmod4_ne_top`.

## References

* Ammu E. Antony, Sathasivam K, Viji Z. Thomas, *Invariance of Schur multiplier, Bogomolov
  multiplier and the minimal number of generators under a variant of isoclinism*,
  arXiv:2207.06005 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Group.NonabelianTensorMod

open PaperLib
open scoped commutatorElement

section ExteriorSquareMod

/-- The **non-abelian exterior square modulo $q$** ($G \wedge^q G$) of a group $G$, obtained as
the quotient $(G \otimes^q G) / \nabla^q(G)$. -/
def NonabelianExteriorSquareMod (q : ℕ) (G : Type*) [Group G] : Type _ :=
  NonabelianTensorSquareMod q G ⧸ nablaMod q G
deriving Group, Inhabited

/-- Quotient homomorphism $G \otimes^q G \to_* G \wedge^q G$. -/
def mkExteriorModHom (q : ℕ) (G : Type*) [Group G] :
    NonabelianTensorSquareMod q G →* NonabelianExteriorSquareMod q G :=
  QuotientGroup.mk' (nablaMod q G)

/-- Definitional equality for `mkExteriorModHom`. -/
lemma mkExteriorModHom_def (q : ℕ) (G : Type*) [Group G] :
    mkExteriorModHom q G = QuotientGroup.mk' (nablaMod q G) := rfl

section
variable {q : ℕ} {G H K Q : Type*} [Group G] [Group H] [Group K] [Group Q]

/-- Pure exterior generator $g \wedge^q h$ in `NonabelianExteriorSquareMod q G`. -/
def wedgeMod (q : ℕ) (g h : G) : NonabelianExteriorSquareMod q G :=
  mkExteriorModHom q G (tensorMod q g h)

/-- Definitional equality for `wedgeMod`. -/
lemma wedgeMod_def (q : ℕ) (g h : G) :
    wedgeMod q g h = mkExteriorModHom q G (tensorMod q g h) := rfl

/-- Power-diagonal generator $\{g\}$ in `NonabelianExteriorSquareMod q G`. -/
def diagWedgeMod (q : ℕ) (g : G) : NonabelianExteriorSquareMod q G :=
  mkExteriorModHom q G (diagMod q g)

/-- Definitional equality for `diagWedgeMod`. -/
lemma diagWedgeMod_def (q : ℕ) (g : G) :
    diagWedgeMod q g = mkExteriorModHom q G (diagMod q g) := rfl

@[simp, grind =]
theorem mkExteriorModHom_tensorMod (g h : G) :
    mkExteriorModHom q G (tensorMod q g h) = wedgeMod q g h := rfl

@[simp, grind =]
theorem mkExteriorModHom_diagMod (g : G) :
    mkExteriorModHom q G (diagMod q g) = diagWedgeMod q g := rfl

/-- Any subgroup of `NonabelianExteriorSquareMod q G` containing all generators equals `⊤`. -/
theorem exteriorSquareMod_subgroup_eq_top {S : Subgroup (NonabelianExteriorSquareMod q G)}
    (hw : ∀ g h : G, wedgeMod q g h ∈ S) (hd : ∀ g : G, diagWedgeMod q g ∈ S) : S = ⊤ := by
  have hcomap : S.comap (mkExteriorModHom q G) = ⊤ :=
    tensorSquareMod_subgroup_eq_top hw hd
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (nablaMod q G) x
  have hy : y ∈ S.comap (mkExteriorModHom q G) := by rw [hcomap]; exact Subgroup.mem_top y
  exact hy

/-- Left crossed-derivation identity in $G \wedge^q G$. -/
theorem wedgeMod_mul_left (g g₁ h : G) :
    wedgeMod q (g * g₁) h = wedgeMod q (g * g₁ * g⁻¹) (g * h * g⁻¹) * wedgeMod q g h := by
  rw [wedgeMod_def, tensorMod_mul_left, map_mul]; rfl

/-- Right crossed-derivation identity in $G \wedge^q G$. -/
theorem wedgeMod_mul_right (g h h₁ : G) :
    wedgeMod q g (h * h₁) = wedgeMod q g h * wedgeMod q (h * g * h⁻¹) (h * h₁ * h⁻¹) := by
  rw [wedgeMod_def, tensorMod_mul_right, map_mul]; rfl

@[simp, grind =]
theorem wedgeMod_self (g : G) : wedgeMod q g g = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨g, rfl⟩)

end

/-- `wedgeMod q` is crossed-alternating on `G`. -/
theorem isCrossedAlternating_wedgeMod (q : ℕ) (G : Type*) [Group G] :
    IsCrossedAlternating (wedgeMod (G := G) q) :=
  ⟨wedgeMod_mul_left, wedgeMod_mul_right, wedgeMod_self⟩

section
variable {q : ℕ} {G H K Q : Type*} [Group G] [Group H] [Group K] [Group Q]

@[simp, grind =]
theorem wedgeMod_one_left (h : G) : wedgeMod q (1 : G) h = 1 :=
  (isCrossedAlternating_wedgeMod q G).map_one_left h

@[simp, grind =]
theorem wedgeMod_one_right (g : G) : wedgeMod q g (1 : G) = 1 :=
  (isCrossedAlternating_wedgeMod q G).map_one_right g

@[simp, grind =]
theorem wedgeMod_inv_self_right (g : G) : wedgeMod q g g⁻¹ = 1 :=
  (isCrossedAlternating_wedgeMod q G).map_inv_self_right g

@[simp, grind =]
theorem wedgeMod_inv_self_left (g : G) : wedgeMod q g⁻¹ g = 1 :=
  (isCrossedAlternating_wedgeMod q G).map_inv_self_left g

@[simp, grind =]
theorem inv_wedgeMod (g h : G) : (wedgeMod q g h)⁻¹ = wedgeMod q h g :=
  (isCrossedAlternating_wedgeMod q G).inv_apply g h

/-- Skew-inversion in $G \wedge^q G$: $h \wedge^q g = (g \wedge^q h)^{-1}$. -/
theorem wedgeMod_swap (g h : G) : wedgeMod q h g = (wedgeMod q g h)⁻¹ :=
  (isCrossedAlternating_wedgeMod q G).map_swap g h

/-- Left-inverse rule in $G \wedge^q G$. -/
theorem wedgeMod_inv_left (g h : G) : wedgeMod q g⁻¹ h = (wedgeMod q g (g⁻¹ * h * g))⁻¹ :=
  (isCrossedAlternating_wedgeMod q G).map_inv_left g h

/-- Right-inverse rule in $G \wedge^q G$. -/
theorem wedgeMod_inv_right (g h : G) : wedgeMod q g h⁻¹ = (wedgeMod q (h⁻¹ * g * h) h)⁻¹ :=
  (isCrossedAlternating_wedgeMod q G).map_inv_right g h

/-- When $g$ and $h$ commute, $g \wedge^q h^n = (g \wedge^q h)^n$ for all $n \in \mathbb{Z}$. -/
theorem wedgeMod_zpow_right_of_commute {g h : G} (hgh : Commute g h) (n : ℤ) :
    wedgeMod q g (h ^ n) = (wedgeMod q g h) ^ n := by
  simp only [wedgeMod_def, tensorMod_zpow_right_of_commute hgh n, map_zpow]

/-- When $g$ and $h$ commute, $g^n \wedge^q h = (g \wedge^q h)^n$ for all $n \in \mathbb{Z}$. -/
theorem wedgeMod_zpow_left_of_commute {g h : G} (hgh : Commute g h) (n : ℤ) :
    wedgeMod q (g ^ n) h = (wedgeMod q g h) ^ n := by
  simp only [wedgeMod_def, tensorMod_zpow_left_of_commute hgh n, map_zpow]

/-- Conjugation of `wedgeMod q g₁ h₁` by `diagWedgeMod q g`. -/
theorem diagWedgeMod_conj_wedgeMod (g g₁ h₁ : G) :
    diagWedgeMod q g * wedgeMod q g₁ h₁ * (diagWedgeMod q g)⁻¹ =
      wedgeMod q (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹) := by
  simp only [diagWedgeMod_def, wedgeMod_def, ← map_inv, ← map_mul, diagMod_conj_tensorMod]

/-- Multiplicative expansion of `diagWedgeMod q (g * g₁)`. -/
theorem diagWedgeMod_mul (g g₁ : G) :
    diagWedgeMod q (g * g₁) = diagWedgeMod q g * ((List.range (q - 1)).map fun j : ℕ ↦
      wedgeMod q g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod * diagWedgeMod q g₁ := by
  simp only [diagWedgeMod_def, wedgeMod_def]
  rw [diagMod_mul, map_mul, map_mul, map_list_prod, List.map_map]; rfl

@[simp, grind =]
theorem diagWedgeMod_one : diagWedgeMod q (1 : G) = 1 := by
  simp only [diagWedgeMod_def, diagMod_one, map_one]

/-- Commutator of power-diagonal generators in $G \wedge^q G$. -/
theorem commutatorElement_diagWedgeMod (g g₁ : G) :
    ⁅diagWedgeMod q g, diagWedgeMod q g₁⁆ = wedgeMod q (g ^ q) (g₁ ^ q) := by
  simp only [diagWedgeMod_def, wedgeMod_def, ← map_commutatorElement, commutatorElement_diagMod]

/-- Value of `diagWedgeMod q` on a group commutator. -/
theorem diagWedgeMod_commutator (g h : G) : diagWedgeMod q ⁅g, h⁆ = (wedgeMod q g h) ^ q := by
  simp only [diagWedgeMod_def, wedgeMod_def, diagMod_commutator, map_pow]

@[simp]
theorem diagWedgeMod_zero_eq_one (g : G) : diagWedgeMod 0 g = 1 := by
  simp only [diagWedgeMod_def, diagMod_zero_eq_one, map_one]

/-- For odd $q$, `diagWedgeMod q` is multiplicative on commuting elements. -/
theorem diagWedgeMod_mul_of_odd_of_commute (hq : Odd q) {g h : G} (hgh : Commute g h) :
    diagWedgeMod q (g * h) = diagWedgeMod q g * diagWedgeMod q h := by
  simp only [diagWedgeMod_def, diagMod_mul_of_odd_of_commute hq hgh, map_mul]

/-- Predicate characterizing pairs `(f, d)` descending to `NonabelianExteriorSquareMod q G`. -/
def IsExteriorModHom (q : ℕ) (f : G → G → Q) (d : G → Q) : Prop :=
  IsTensorModHom q f d ∧ ∀ g : G, f g g = 1

/-- Definitional unfolding equality for `IsExteriorModHom`. -/
lemma isExteriorModHom_def (q : ℕ) (f : G → G → Q) (d : G → Q) :
    IsExteriorModHom q f d = (IsTensorModHom q f d ∧ ∀ g : G, f g g = 1) := rfl

/-- Logical equivalence characterizing `IsExteriorModHom`. -/
theorem isExteriorModHom_iff {q : ℕ} {f : G → G → Q} {d : G → Q} :
    IsExteriorModHom q f d ↔ IsTensorModHom q f d ∧ ∀ g : G, f g g = 1 := Iff.rfl

end

/-- The universal generators `(wedgeMod q, diagWedgeMod q)` form an `IsExteriorModHom` pair. -/
theorem isExteriorModHom_wedgeMod (q : ℕ) (G : Type*) [Group G] :
    IsExteriorModHom q (wedgeMod (G := G) q) (diagWedgeMod q) :=
  ⟨⟨wedgeMod_mul_left, wedgeMod_mul_right, diagWedgeMod_conj_wedgeMod, diagWedgeMod_mul,
    commutatorElement_diagWedgeMod, diagWedgeMod_commutator,
    fun hq g ↦ hq ▸ diagWedgeMod_zero_eq_one g⟩, wedgeMod_self⟩

section
variable {q : ℕ} {G H K Q : Type*} [Group G] [Group H] [Group K] [Group Q]

/-- Precomposing an `IsExteriorModHom` pair with `φ : G →* H` preserves `IsExteriorModHom`. -/
theorem IsExteriorModHom.comp_monoidHom {f : H → H → Q} {d : H → Q} (hf : IsExteriorModHom q f d)
    (φ : G →* H) : IsExteriorModHom q (fun g h ↦ f (φ g) (φ h)) (fun g ↦ d (φ g)) :=
  ⟨hf.1.comp_monoidHom φ, fun g ↦ hf.2 (φ g)⟩

/-- Every `IsExteriorModHom` pair annihilates `nablaMod q G` under `liftTensorMod`. -/
theorem nablaMod_le_ker_liftTensorMod {f : G → G → Q} {d : G → Q} (hf : IsExteriorModHom q f d) :
    nablaMod q G ≤ (liftTensorMod q f d hf.1).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨g, rfl⟩
  exact MonoidHom.mem_ker.mpr (by rw [liftTensorMod_tensorMod, hf.2 g])

/-- Universal lift from `NonabelianExteriorSquareMod q G` to `Q` associated to an
`IsExteriorModHom` pair `(f, d)`. -/
def liftExteriorMod (q : ℕ) (f : G → G → Q) (d : G → Q) (hf : IsExteriorModHom q f d) :
    NonabelianExteriorSquareMod q G →* Q :=
  QuotientGroup.lift (nablaMod q G) (liftTensorMod q f d hf.1) (nablaMod_le_ker_liftTensorMod hf)

/-- Definitional unfolding equality for `liftExteriorMod`. -/
lemma liftExteriorMod_def (q : ℕ) (f : G → G → Q) (d : G → Q) (hf : IsExteriorModHom q f d) :
    liftExteriorMod q f d hf =
      QuotientGroup.lift (nablaMod q G) (liftTensorMod q f d hf.1)
        (nablaMod_le_ker_liftTensorMod hf) := rfl

@[simp, grind =]
theorem liftExteriorMod_wedgeMod (f : G → G → Q) (d : G → Q) (hf : IsExteriorModHom q f d)
    (g h : G) : liftExteriorMod q f d hf (wedgeMod q g h) = f g h :=
  liftTensorMod_tensorMod f d hf.1 g h

@[simp, grind =]
theorem liftExteriorMod_diagWedgeMod (f : G → G → Q) (d : G → Q) (hf : IsExteriorModHom q f d)
    (g : G) : liftExteriorMod q f d hf (diagWedgeMod q g) = d g :=
  liftTensorMod_diagMod f d hf.1 g

/-- Two homomorphisms out of `NonabelianExteriorSquareMod q G` agree iff they agree on
`wedgeMod q g h` and `diagWedgeMod q g`. -/
@[ext]
theorem exteriorMod_hom_ext {Φ Ψ : NonabelianExteriorSquareMod q G →* Q}
    (hw : ∀ g h : G, Φ (wedgeMod q g h) = Ψ (wedgeMod q g h))
    (hd : ∀ g : G, Φ (diagWedgeMod q g) = Ψ (diagWedgeMod q g)) : Φ = Ψ := by
  have hcomp : Φ.comp (mkExteriorModHom q G) = Ψ.comp (mkExteriorModHom q G) :=
    tensorMod_hom_ext hw hd
  ext x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (nablaMod q G) x
  exact DFunLike.congr_fun hcomp y

/-- Equivalence of homomorphisms out of `NonabelianExteriorSquareMod q G`. -/
theorem exteriorMod_hom_eq_iff {Φ Ψ : NonabelianExteriorSquareMod q G →* Q} :
    Φ = Ψ ↔ (∀ g h : G, Φ (wedgeMod q g h) = Ψ (wedgeMod q g h)) ∧
      (∀ g : G, Φ (diagWedgeMod q g) = Ψ (diagWedgeMod q g)) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ by rw [h], fun _ ↦ by rw [h]⟩, fun ⟨hw, hd⟩ ↦ exteriorMod_hom_ext hw hd⟩

/-- Uniqueness of `liftExteriorMod`. -/
theorem liftExteriorMod_unique {f : G → G → Q} {d : G → Q} (hf : IsExteriorModHom q f d)
    {Φ : NonabelianExteriorSquareMod q G →* Q}
    (hw : ∀ g h : G, Φ (wedgeMod q g h) = f g h)
    (hd : ∀ g : G, Φ (diagWedgeMod q g) = d g) : Φ = liftExteriorMod q f d hf :=
  exteriorMod_hom_ext (fun g h ↦ by rw [hw, liftExteriorMod_wedgeMod])
    (fun g ↦ by rw [hd, liftExteriorMod_diagWedgeMod])

/-- Functorial homomorphism $(G \wedge^q G) \to_* (H \wedge^q H)$ induced by
$\varphi : G \to_* H$. -/
def mapExteriorMod (q : ℕ) (φ : G →* H) :
    NonabelianExteriorSquareMod q G →* NonabelianExteriorSquareMod q H :=
  liftExteriorMod q (fun g h ↦ wedgeMod q (φ g) (φ h)) (fun g ↦ diagWedgeMod q (φ g))
    ((isExteriorModHom_wedgeMod q H).comp_monoidHom φ)

/-- Definitional unfolding equality for `mapExteriorMod`. -/
lemma mapExteriorMod_def (q : ℕ) (φ : G →* H) :
    mapExteriorMod q φ =
      liftExteriorMod q (fun g h ↦ wedgeMod q (φ g) (φ h)) (fun g ↦ diagWedgeMod q (φ g))
        ((isExteriorModHom_wedgeMod q H).comp_monoidHom φ) := rfl

@[simp, grind =]
theorem mapExteriorMod_wedgeMod (φ : G →* H) (g h : G) :
    mapExteriorMod q φ (wedgeMod q g h) = wedgeMod q (φ g) (φ h) :=
  liftExteriorMod_wedgeMod _ _ _ g h

@[simp, grind =]
theorem mapExteriorMod_diagWedgeMod (φ : G →* H) (g : G) :
    mapExteriorMod q φ (diagWedgeMod q g) = diagWedgeMod q (φ g) :=
  liftExteriorMod_diagWedgeMod _ _ _ g

@[simp]
theorem mapExteriorMod_id :
    mapExteriorMod q (MonoidHom.id G) = MonoidHom.id (NonabelianExteriorSquareMod q G) := by
  ext <;> simp

/-- Composition functoriality for `mapExteriorMod`. -/
theorem mapExteriorMod_comp (ψ : H →* K) (φ : G →* H) :
    mapExteriorMod q (ψ.comp φ) = (mapExteriorMod q ψ).comp (mapExteriorMod q φ) := by
  ext <;> simp

@[simp]
theorem mapExteriorMod_comp_apply (ψ : H →* K) (φ : G →* H)
    (x : NonabelianExteriorSquareMod q G) :
    mapExteriorMod q ψ (mapExteriorMod q φ x) = mapExteriorMod q (ψ.comp φ) x :=
  (DFunLike.congr_fun (mapExteriorMod_comp ψ φ) x).symm

/-- Surjectivity preservation for `mapExteriorMod`. -/
theorem mapExteriorMod_surjective {φ : G →* H} (hφ : Function.Surjective φ) :
    Function.Surjective (mapExteriorMod q φ) := by
  rw [← MonoidHom.range_eq_top]
  refine exteriorSquareMod_subgroup_eq_top (fun h₁ h₂ ↦ ?_) (fun h ↦ ?_)
  · obtain ⟨g₁, rfl⟩ := hφ h₁; obtain ⟨g₂, rfl⟩ := hφ h₂
    exact ⟨wedgeMod q g₁ g₂, mapExteriorMod_wedgeMod φ g₁ g₂⟩
  · obtain ⟨g, rfl⟩ := hφ h; exact ⟨diagWedgeMod q g, mapExteriorMod_diagWedgeMod φ g⟩

/-- Group isomorphism $(G \wedge^q G) \simeq_* (H \wedge^q H)$ induced by $e : G \simeq_* H$. -/
def mapEquivExteriorMod (q : ℕ) (e : G ≃* H) :
    NonabelianExteriorSquareMod q G ≃* NonabelianExteriorSquareMod q H :=
  { mapExteriorMod q e.toMonoidHom with
    invFun := mapExteriorMod q e.symm.toMonoidHom
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp }

@[simp, grind =]
theorem mapEquivExteriorMod_apply (e : G ≃* H) (x : NonabelianExteriorSquareMod q G) :
    mapEquivExteriorMod q e x = mapExteriorMod q e.toMonoidHom x := rfl

@[simp]
theorem mapEquivExteriorMod_symm (e : G ≃* H) :
    (mapEquivExteriorMod q e).symm = mapEquivExteriorMod q e.symm := rfl

/-- Evaluation of `(mapEquivExteriorMod q e).symm` via `mapExteriorMod`. -/
theorem mapEquivExteriorMod_symm_apply (e : G ≃* H) (y : NonabelianExteriorSquareMod q H) :
    (mapEquivExteriorMod q e).symm y = mapExteriorMod q e.symm.toMonoidHom y := rfl

@[simp]
theorem mapEquivExteriorMod_refl :
    mapEquivExteriorMod q (MulEquiv.refl G) =
      MulEquiv.refl (NonabelianExteriorSquareMod q G) := by
  ext x; change mapExteriorMod q (MonoidHom.id G) x = x; simp

/-- Transitivity of `mapEquivExteriorMod`. -/
theorem mapEquivExteriorMod_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    mapEquivExteriorMod q (e₁.trans e₂) =
      (mapEquivExteriorMod q e₁).trans (mapEquivExteriorMod q e₂) := by
  ext x; simp

/-- Left conjugation action of $G$ on `NonabelianExteriorSquareMod q G` via automorphisms. -/
def conjAutExteriorMod (q : ℕ) : G →* MulAut (NonabelianExteriorSquareMod q G) where
  toFun x := mapEquivExteriorMod q (MulAut.conj x)
  map_one' := by rw [map_one, MulAut.one_def, mapEquivExteriorMod_refl, ← MulAut.one_def]
  map_mul' x y := by rw [map_mul, MulAut.mul_def, MulAut.mul_def, mapEquivExteriorMod_trans]

/-- Unfolding equality for `conjAutExteriorMod x`. -/
theorem conjAutExteriorMod_apply (x : G) :
    conjAutExteriorMod q x = mapEquivExteriorMod q (MulAut.conj x) := rfl

@[simp, grind =]
theorem conjAutExteriorMod_apply_wedgeMod (x g h : G) :
    conjAutExteriorMod q x (wedgeMod q g h) = wedgeMod q (x * g * x⁻¹) (x * h * x⁻¹) := rfl

@[simp, grind =]
theorem conjAutExteriorMod_apply_diagWedgeMod (x g : G) :
    conjAutExteriorMod q x (diagWedgeMod q g) = diagWedgeMod q (x * g * x⁻¹) := rfl

/-- Canonical `MulDistribMulAction` of $G$ on `NonabelianExteriorSquareMod q G`. -/
instance instMulDistribMulActionExteriorSquareMod :
    MulDistribMulAction G (NonabelianExteriorSquareMod q G) where
  smul x t := conjAutExteriorMod q x t
  one_smul t := by change conjAutExteriorMod q (1 : G) t = t; rw [map_one, MulAut.one_apply]
  mul_smul x y t := by
    change conjAutExteriorMod q (x * y) t = conjAutExteriorMod q x (conjAutExteriorMod q y t)
    rw [map_mul, MulAut.mul_apply]
  smul_one x := map_one (conjAutExteriorMod q x)
  smul_mul x t₁ t₂ := map_mul (conjAutExteriorMod q x) t₁ t₂

/-- Definitional formula for the $G$-action on `NonabelianExteriorSquareMod q G`. -/
theorem smul_exteriorSquareMod_def (x : G) (t : NonabelianExteriorSquareMod q G) :
    x • t = conjAutExteriorMod q x t := rfl

@[simp, grind =]
theorem smul_wedgeMod (x g h : G) :
    x • wedgeMod q g h = wedgeMod q (x * g * x⁻¹) (x * h * x⁻¹) := rfl

@[simp, grind =]
theorem smul_diagWedgeMod (x g : G) :
    x • diagWedgeMod q g = diagWedgeMod q (x * g * x⁻¹) := rfl

/-- Equivariance of the quotient projection `mkExteriorModHom q G` under the $G$-actions. -/
theorem mkExteriorModHom_smul (x : G) (t : NonabelianTensorSquareMod q G) :
    mkExteriorModHom q G (x • t) = x • mkExteriorModHom q G t := by
  have hcomp : (mkExteriorModHom q G).comp (conjAutTensorMod q x).toMonoidHom =
      (conjAutExteriorMod q x).toMonoidHom.comp (mkExteriorModHom q G) := by
    ext <;> simp
  exact DFunLike.congr_fun hcomp t

/-- Inverse law for `diagWedgeMod q`: $\{g^{-1}\} = \{g\}^{-1}$ for all $q \in \mathbb{N}$. -/
@[simp, grind =]
theorem diagWedgeMod_inv (g : G) : diagWedgeMod q g⁻¹ = (diagWedgeMod q g)⁻¹ := by
  have h := diagWedgeMod_mul (q := q) g g⁻¹
  have hprod : ((List.range (q - 1)).map fun j : ℕ ↦
      wedgeMod q g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g⁻¹ *
        (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      have hc : Commute (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1))) g⁻¹ :=
        ((Commute.refl g).zpow_left _).inv_right
      rw [hc.eq, mul_inv_cancel_right, ← zpow_natCast g⁻¹ (j + 1),
        wedgeMod_zpow_right_of_commute (Commute.refl g⁻¹), wedgeMod_self, one_zpow]
  rw [mul_inv_cancel, diagWedgeMod_one, hprod, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Integer-power law for `diagWedgeMod q`: $\{g^n\} = \{g\}^n$ for all $n \in \mathbb{Z}$. -/
theorem diagWedgeMod_zpow (g : G) (n : ℤ) : diagWedgeMod q (g ^ n) = (diagWedgeMod q g) ^ n := by
  have hnat : ∀ m : ℕ, diagWedgeMod q (g ^ m) = (diagWedgeMod q g) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, diagWedgeMod_mul, ih]
      have hprod : ((List.range (q - 1)).map fun j : ℕ ↦
          wedgeMod q (g ^ m)⁻¹ (((g ^ m) ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g *
            ((g ^ m) ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod = 1 :=
        List.prod_eq_one fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
          have hcm : Commute ((g ^ m) ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1))) g :=
            ((Commute.refl g).pow_left m).zpow_left _
          rw [hcm.eq, mul_inv_cancel_right, ← zpow_natCast g (j + 1),
            wedgeMod_zpow_right_of_commute ((Commute.refl g).pow_left m).inv_left,
            ← zpow_natCast g m, ← zpow_neg,
            wedgeMod_zpow_left_of_commute (Commute.refl g), wedgeMod_self, one_zpow, one_zpow]
      rw [hprod, mul_one]
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m => rw [zpow_negSucc, zpow_negSucc, diagWedgeMod_inv, hnat (m + 1)]

end

/-- The standard exterior pairing on `NonabelianExteriorSquare G` satisfies `IsExteriorModHom 0`. -/
theorem isExteriorModHom_zero_wedge (G : Type*) [Group G] :
    IsExteriorModHom 0 (fun g h : G ↦ NonabelianExteriorSquare.wedge g h) (fun _ ↦ 1) :=
  ⟨⟨NonabelianExteriorSquare.wedge_mul_left, NonabelianExteriorSquare.wedge_mul_right,
    fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ rfl⟩, NonabelianExteriorSquare.wedge_self⟩

/-- Canonical isomorphism $G \wedge^0 G \simeq_* G \wedge G$ identifying the $q = 0$ exterior
square with `NonabelianExteriorSquare G`. -/
def mulEquivNonabelianExteriorSquare (G : Type*) [Group G] :
    NonabelianExteriorSquareMod 0 G ≃* NonabelianExteriorSquare G where
  toFun := liftExteriorMod 0 (fun g h ↦ NonabelianExteriorSquare.wedge g h) (fun _ ↦ 1)
    (isExteriorModHom_zero_wedge G)
  invFun := NonabelianExteriorSquare.lift (wedgeMod 0) (isCrossedAlternating_wedgeMod 0 G)
  left_inv x := by
    have hL : (NonabelianExteriorSquare.lift (wedgeMod 0)
        (isCrossedAlternating_wedgeMod 0 G)).comp
        (liftExteriorMod 0 (fun g h ↦ NonabelianExteriorSquare.wedge g h) (fun _ ↦ 1)
          (isExteriorModHom_zero_wedge G)) = MonoidHom.id _ :=
      exteriorMod_hom_ext (fun g h ↦ by simp) (fun g ↦ by simp)
    exact DFunLike.congr_fun hL x
  right_inv y := by
    have hR : (liftExteriorMod 0 (fun g h ↦ NonabelianExteriorSquare.wedge g h) (fun _ ↦ 1)
        (isExteriorModHom_zero_wedge G)).comp
        (NonabelianExteriorSquare.lift (wedgeMod 0) (isCrossedAlternating_wedgeMod 0 G)) =
        MonoidHom.id _ :=
      NonabelianExteriorSquare.hom_ext fun g h ↦ by simp
    exact DFunLike.congr_fun hR y
  map_mul' := map_mul _

section
variable {q : ℕ} {G H : Type*} [Group G] [Group H]

@[simp, grind =]
theorem mulEquivNonabelianExteriorSquare_wedgeMod (g h : G) :
    mulEquivNonabelianExteriorSquare G (wedgeMod 0 g h) = NonabelianExteriorSquare.wedge g h := by
  simp [mulEquivNonabelianExteriorSquare]

/-- At $q = 0$, `mulEquivNonabelianExteriorSquare` sends `diagWedgeMod 0 g` to `1`. -/
theorem mulEquivNonabelianExteriorSquare_diagWedgeMod (g : G) :
    mulEquivNonabelianExteriorSquare G (diagWedgeMod 0 g) = 1 := by
  simp [mulEquivNonabelianExteriorSquare]

@[simp, grind =]
theorem mulEquivNonabelianExteriorSquare_symm_wedge (g h : G) :
    (mulEquivNonabelianExteriorSquare G).symm (NonabelianExteriorSquare.wedge g h) =
      wedgeMod 0 g h := by
  simp [mulEquivNonabelianExteriorSquare]

end

/-- Canonical boundary homomorphism $\eta : G \wedge^q G \to_* G$ sending
$g \wedge^q h \mapsto [g, h]$ and $\{g\} \mapsto g^q$. -/
def etaHom (q : ℕ) (G : Type*) [Group G] : NonabelianExteriorSquareMod q G →* G :=
  liftExteriorMod q (fun g h : G ↦ ⁅g, h⁆) (fun g : G ↦ g ^ q)
    ⟨isTensorModHom_commutator_pow q G, commutatorElement_self⟩

/-- Definitional unfolding equality for `etaHom`. -/
lemma etaHom_def (q : ℕ) (G : Type*) [Group G] :
    etaHom q G = liftExteriorMod q (fun g h : G ↦ ⁅g, h⁆) (fun g : G ↦ g ^ q)
      ⟨isTensorModHom_commutator_pow q G, commutatorElement_self⟩ := rfl

section
variable {q : ℕ} {G H : Type*} [Group G] [Group H]

@[simp, grind =]
theorem etaHom_wedgeMod (g h : G) : etaHom q G (wedgeMod q g h) = ⁅g, h⁆ :=
  liftExteriorMod_wedgeMod _ _ _ g h

@[simp, grind =]
theorem etaHom_diagWedgeMod (g : G) : etaHom q G (diagWedgeMod q g) = g ^ q :=
  liftExteriorMod_diagWedgeMod _ _ _ g

/-- Compatibility of `etaHom` with `etaPre` along `mkExteriorModHom`. -/
theorem etaHom_comp_mkExteriorModHom :
    (etaHom q G).comp (mkExteriorModHom q G) = etaPre q G := by
  ext <;> simp

/-- Naturality of `etaHom` under group homomorphisms. -/
theorem map_comp_etaHom (φ : G →* H) :
    φ.comp (etaHom q G) = (etaHom q H).comp (mapExteriorMod q φ) := by
  ext <;> simp

end

/-- At $q = 0$, `etaHom 0 G` factors through `NonabelianExteriorSquare.commutatorHom`. -/
theorem etaHom_zero_comp (G : Type*) [Group G] :
    etaHom 0 G = NonabelianExteriorSquare.commutatorHom.comp
      (mulEquivNonabelianExteriorSquare G).toMonoidHom := by
  ext <;> simp

/-- The image of $\eta : G \wedge^q G \to_* G$ equals $\mho_1(q, G) \sqcup [G, G]$. -/
theorem range_etaHom (q : ℕ) (G : Type*) [Group G] :
    (etaHom q G).range = (⊤ : Subgroup G).agemo q 1 ⊔ commutator G := by
  apply le_antisymm
  · have htop : (((⊤ : Subgroup G).agemo q 1 ⊔ commutator G).comap (etaHom q G)) = ⊤ := by
      refine exteriorSquareMod_subgroup_eq_top (fun g h ↦ ?_) (fun g ↦ ?_)
      · rw [Subgroup.mem_comap, etaHom_wedgeMod, commutator_def]
        exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (Subgroup.mem_top g)
          (Subgroup.mem_top h))
      · rw [Subgroup.mem_comap, etaHom_diagWedgeMod]
        have hmem : g ^ q ∈ (⊤ : Subgroup G).agemo q 1 := by
          simpa only [pow_one] using @Subgroup.pow_mem_agemo G _ ⊤ q 1 g (Subgroup.mem_top g)
        exact Subgroup.mem_sup_left hmem
    rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap, htop]
  · refine sup_le (Subgroup.agemo_le_iff.mpr fun g _ ↦ ?_) ?_
    · rw [pow_one]; exact ⟨diagWedgeMod q g, etaHom_diagWedgeMod g⟩
    · rw [commutator_def, Subgroup.commutator_le]; intro g _ h _
      exact ⟨wedgeMod q g h, etaHom_wedgeMod g h⟩

section
variable {q : ℕ} {G : Type*} [Group G]

/-- `etaHom q G` is a precrossed module under `conjAutExteriorMod`. -/
instance instIsPrecrossedModuleEtaHom : IsPrecrossedModule (etaHom q G) where
  bdy_smul x t := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (nablaMod q G) t
    have h1 := DFunLike.congr_fun (etaHom_comp_mkExteriorModHom (q := q) (G := G)) (x • y)
    have h2 := DFunLike.congr_fun (etaHom_comp_mkExteriorModHom (q := q) (G := G)) y
    rw [MonoidHom.comp_apply] at h1 h2
    change etaHom q G (x • mkExteriorModHom q G y) = x * etaHom q G (mkExteriorModHom q G y) * x⁻¹
    rw [← mkExteriorModHom_smul, h1, h2, IsPrecrossedModule.bdy_smul]

/-- `etaHom q G` is a crossed module under `conjAutExteriorMod`. -/
instance instIsCrossedModuleEtaHom : IsCrossedModule (etaHom q G) where
  peiffer t s := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (nablaMod q G) t
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (nablaMod q G) s
    have hy := DFunLike.congr_fun (etaHom_comp_mkExteriorModHom (q := q) (G := G)) y
    rw [MonoidHom.comp_apply] at hy
    change etaHom q G (mkExteriorModHom q G y) • mkExteriorModHom q G z =
      mkExteriorModHom q G y * mkExteriorModHom q G z * (mkExteriorModHom q G y)⁻¹
    rw [hy, ← mkExteriorModHom_smul, IsCrossedModule.peiffer, map_mul, map_mul, map_inv]

end

/-- The $q$-Schur multiplier $M^q(G) = \ker(\eta : G \wedge^q G \to_* G)$. -/
def schurMultiplierMod (q : ℕ) (G : Type*) [Group G] :
    Subgroup (NonabelianExteriorSquareMod q G) := (etaHom q G).ker

/-- Definitional unfolding equality for `schurMultiplierMod`. -/
lemma schurMultiplierMod_def (q : ℕ) (G : Type*) [Group G] :
    schurMultiplierMod q G = (etaHom q G).ker := rfl

section
variable {q : ℕ} {G H : Type*} [Group G] [Group H]

@[simp, grind =]
theorem mem_schurMultiplierMod_iff {x : NonabelianExteriorSquareMod q G} :
    x ∈ schurMultiplierMod q G ↔ etaHom q G x = 1 := Iff.rfl

/-- $M^q(G)$ lies in the center of $G \wedge^q G$. -/
theorem schurMultiplierMod_le_center :
    schurMultiplierMod q G ≤ Subgroup.center (NonabelianExteriorSquareMod q G) :=
  IsCrossedModule.ker_le_center

/-- Canonical `CommGroup` structure on `schurMultiplierMod q G`. -/
instance instCommGroupSchurMultiplierMod :
    CommGroup ↥(schurMultiplierMod q G) := IsCrossedModule.instCommGroupKer

/-- `schurMultiplierMod q G` is multiplicatively commutative. -/
instance instIsMulCommutative_schurMultiplierMod :
    IsMulCommutative ↥(schurMultiplierMod q G) := IsCrossedModule.instIsMulCommutativeKer

end

/-- The $q$-exterior center
$Z^{\wedge, q}(G) = \{g \in G \mid \forall h \in G,\; g \wedge^q h = 1\}$. -/
def exteriorQCenter (q : ℕ) (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | ∀ h : G, wedgeMod q g h = 1}
  one_mem' h := wedgeMod_one_left h
  mul_mem' {g₁ g₂} hg₁ hg₂ h := by
    have hc₁ : g₁ ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun k ↦ by
      have hk := congrArg (etaHom q G) (hg₁ k)
      rw [etaHom_wedgeMod, map_one, commutatorElement_eq_one_iff_mul_comm] at hk; exact hk.symm
    rw [wedgeMod_mul_left, (Subgroup.mem_center_iff.mp hc₁ g₂).symm, mul_inv_cancel_right,
      (Subgroup.mem_center_iff.mp hc₁ h).symm, mul_inv_cancel_right, hg₂ h, hg₁ h, mul_one]
  inv_mem' {g} hg h := by rw [wedgeMod_inv_left, hg _, inv_one]

/-- Definitional unfolding equality for `exteriorQCenter`. -/
lemma exteriorQCenter_def (q : ℕ) (G : Type*) [Group G] :
    (exteriorQCenter q G : Set G) = {g : G | ∀ h : G, wedgeMod q g h = 1} := rfl

section
variable {q : ℕ} {G H : Type*} [Group G] [Group H]

@[simp, grind =]
theorem mem_exteriorQCenter_iff {g : G} :
    g ∈ exteriorQCenter q G ↔ ∀ h : G, wedgeMod q g h = 1 := Iff.rfl

/-- $Z^{\wedge, q}(G) \le Z(G)$. -/
theorem exteriorQCenter_le_center : exteriorQCenter q G ≤ Subgroup.center G := fun g hg ↦
  Subgroup.mem_center_iff.mpr fun h ↦ by
    have hh := congrArg (etaHom q G) (hg h)
    rw [etaHom_wedgeMod, map_one, commutatorElement_eq_one_iff_mul_comm] at hh
    exact hh.symm

/-- Normality of `exteriorQCenter q G`. -/
instance instNormalExteriorQCenter : (exteriorQCenter q G).Normal :=
  Subgroup.normal_of_le_center exteriorQCenter_le_center

/-- Invariance of `exteriorQCenter` under group isomorphisms. -/
theorem map_equiv_exteriorQCenter (e : G ≃* H) :
    (exteriorQCenter q G).map e.toMonoidHom = exteriorQCenter q H := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ h
    obtain ⟨k, rfl⟩ := e.surjective h
    change wedgeMod q (e.toMonoidHom x) (e.toMonoidHom k) = 1
    rw [← mapExteriorMod_wedgeMod e.toMonoidHom x k, hx k, map_one]
  · intro hy
    refine ⟨e.symm y, fun k ↦ ?_, e.apply_symm_apply y⟩
    apply (mapEquivExteriorMod q e).injective
    rw [map_one, mapEquivExteriorMod_apply, mapExteriorMod_wedgeMod]
    change wedgeMod q (e (e.symm y)) (e k) = 1
    rw [e.apply_symm_apply]; exact hy (e k)

end

/-- The $q$-power exterior center
$E^{\wedge, q}(G) = \{g \in Z^{\wedge, q}(G) \mid \{g\} = 1\}$. -/
def exteriorQPowerCenter (q : ℕ) (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | (∀ h : G, wedgeMod q g h = 1) ∧ diagWedgeMod q g = 1}
  one_mem' := ⟨fun h ↦ wedgeMod_one_left h, diagWedgeMod_one⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    refine ⟨mem_exteriorQCenter_iff.mp ((exteriorQCenter q G).mul_mem
      (mem_exteriorQCenter_iff.mpr hg₁.1) (mem_exteriorQCenter_iff.mpr hg₂.1)), ?_⟩
    have hinv : g₁⁻¹ ∈ exteriorQCenter q G :=
      (exteriorQCenter q G).inv_mem (mem_exteriorQCenter_iff.mpr hg₁.1)
    rw [diagWedgeMod_mul, hg₁.2, hg₂.2, List.prod_eq_one (fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact hinv _), mul_one, mul_one]
  inv_mem' {g} hg :=
    ⟨mem_exteriorQCenter_iff.mp ((exteriorQCenter q G).inv_mem (mem_exteriorQCenter_iff.mpr hg.1)),
      by rw [diagWedgeMod_inv, hg.2, inv_one]⟩

/-- Definitional unfolding equality for `exteriorQPowerCenter`. -/
lemma exteriorQPowerCenter_def (q : ℕ) (G : Type*) [Group G] :
    (exteriorQPowerCenter q G : Set G) =
      {g : G | (∀ h : G, wedgeMod q g h = 1) ∧ diagWedgeMod q g = 1} := rfl

section
variable {q : ℕ} {G H : Type*} [Group G] [Group H]

@[simp, grind =]
theorem mem_exteriorQPowerCenter_iff {g : G} :
    g ∈ exteriorQPowerCenter q G ↔ (∀ h : G, wedgeMod q g h = 1) ∧ diagWedgeMod q g = 1 :=
  Iff.rfl

/-- `exteriorQPowerCenter q G ≤ exteriorQCenter q G`. -/
theorem exteriorQPowerCenter_le_exteriorQCenter :
    exteriorQPowerCenter q G ≤ exteriorQCenter q G := fun _ hg ↦ hg.1

/-- `exteriorQPowerCenter q G ≤ Subgroup.center G`. -/
theorem exteriorQPowerCenter_le_center : exteriorQPowerCenter q G ≤ Subgroup.center G :=
  exteriorQPowerCenter_le_exteriorQCenter.trans exteriorQCenter_le_center

/-- Normality of `exteriorQPowerCenter q G`. -/
instance instNormalExteriorQPowerCenter : (exteriorQPowerCenter q G).Normal :=
  Subgroup.normal_of_le_center exteriorQPowerCenter_le_center

/-- At $q = 0$, `exteriorQPowerCenter 0 G = exteriorQCenter 0 G`. -/
@[simp]
theorem exteriorQPowerCenter_zero_eq :
    exteriorQPowerCenter 0 G = exteriorQCenter 0 G := by
  ext g; simp [diagWedgeMod_zero_eq_one]

/-- Invariance of `exteriorQPowerCenter` under group isomorphisms. -/
theorem map_equiv_exteriorQPowerCenter (e : G ≃* H) :
    (exteriorQPowerCenter q G).map e.toMonoidHom = exteriorQPowerCenter q H := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : e x ∈ (exteriorQCenter q G).map e.toMonoidHom :=
      ⟨x, exteriorQPowerCenter_le_exteriorQCenter hx, rfl⟩
    rw [map_equiv_exteriorQCenter] at hmem
    refine ⟨mem_exteriorQCenter_iff.mp hmem, ?_⟩
    rw [← mapExteriorMod_diagWedgeMod e.toMonoidHom x, hx.2, map_one]
  · intro hy
    have hmem : y ∈ (exteriorQCenter q G).map e.toMonoidHom := by
      rw [map_equiv_exteriorQCenter]; exact hy.1
    rcases hmem with ⟨x, hx, rfl⟩
    refine ⟨x, ⟨hx, (mapEquivExteriorMod q e).injective ?_⟩, rfl⟩
    rw [map_one, mapEquivExteriorMod_apply, mapExteriorMod_diagWedgeMod]; exact hy.2

end

end ExteriorSquareMod

section QuotientInvariance

section
variable {q : ℕ} {G : Type*} [Group G]

private lemma wedgeMod_mul_mem_left {A : Subgroup G}
    (hA : A ≤ exteriorQPowerCenter q G) {a : G} (ha : a ∈ A) (g h : G) :
    wedgeMod q (a * g) h = wedgeMod q g h := by
  have hac := Subgroup.mem_center_iff.mp (exteriorQPowerCenter_le_center (hA ha))
  rw [wedgeMod_mul_left, (hac g).symm, mul_inv_cancel_right,
    (hac h).symm, mul_inv_cancel_right, (hA ha).1 h, mul_one]

private lemma wedgeMod_mul_mem_right {A : Subgroup G}
    (hA : A ≤ exteriorQPowerCenter q G) (g : G) {b : G} (hb : b ∈ A) (h : G) :
    wedgeMod q g (b * h) = wedgeMod q g h := by
  have hbc := Subgroup.mem_center_iff.mp (exteriorQPowerCenter_le_center (hA hb))
  rw [wedgeMod_mul_right, wedgeMod_swap b g, (hA hb).1 g, inv_one, one_mul,
    (hbc g).symm, mul_inv_cancel_right, (hbc h).symm, mul_inv_cancel_right]

private lemma diagWedgeMod_mul_mem {A : Subgroup G}
    (hA : A ≤ exteriorQPowerCenter q G) {a : G} (ha : a ∈ A) (g : G) :
    diagWedgeMod q (a * g) = diagWedgeMod q g := by
  have hainv : a⁻¹ ∈ exteriorQCenter q G :=
    (exteriorQCenter q G).inv_mem (exteriorQPowerCenter_le_exteriorQCenter (hA ha))
  rw [diagWedgeMod_mul, (hA ha).2, List.prod_eq_one (fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact hainv _), one_mul, one_mul]

private lemma wedgeMod_eq_of_mk_eq {A : Subgroup G} [A.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) {g₁ g₂ h₁ h₂ : G}
    (hg : QuotientGroup.mk' A g₁ = QuotientGroup.mk' A g₂)
    (hh : QuotientGroup.mk' A h₁ = QuotientGroup.mk' A h₂) :
    wedgeMod q g₁ h₁ = wedgeMod q g₂ h₂ := by
  have ha : g₁ * g₂⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' A (g₁ * g₂⁻¹) = 1; rw [map_mul, map_inv, hg, mul_inv_cancel])
  have hb : h₁ * h₂⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' A (h₁ * h₂⁻¹) = 1; rw [map_mul, map_inv, hh, mul_inv_cancel])
  rw [show g₁ = (g₁ * g₂⁻¹) * g₂ by group, show h₁ = (h₁ * h₂⁻¹) * h₂ by group,
    wedgeMod_mul_mem_left hA ha, wedgeMod_mul_mem_right hA g₂ hb]

private lemma diagWedgeMod_eq_of_mk_eq {A : Subgroup G} [A.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) {g₁ g₂ : G}
    (hg : QuotientGroup.mk' A g₁ = QuotientGroup.mk' A g₂) :
    diagWedgeMod q g₁ = diagWedgeMod q g₂ := by
  have ha : g₁ * g₂⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' A (g₁ * g₂⁻¹) = 1; rw [map_mul, map_inv, hg, mul_inv_cancel])
  rw [show g₁ = (g₁ * g₂⁻¹) * g₂ by group, diagWedgeMod_mul_mem hA ha]

end

/-- Lifting pair on `Quotient.out` representatives satisfies `IsExteriorModHom` whenever
$A \le E^{\wedge, q}(G)$. -/
theorem isExteriorModHom_quotientOut (q : ℕ) {G : Type*} [Group G]
    {A : Subgroup G} [A.Normal] (hA : A ≤ exteriorQPowerCenter q G) :
    IsExteriorModHom q (fun x y : G ⧸ A ↦ wedgeMod q (Quotient.out x) (Quotient.out y))
      (fun x : G ⧸ A ↦ diagWedgeMod q (Quotient.out x)) := by
  have hout : ∀ z : G ⧸ A, QuotientGroup.mk' A (Quotient.out z) = z := fun z ↦ Quotient.out_eq z
  refine ⟨⟨fun x x₁ y ↦ ?_, fun x y y₁ ↦ ?_, fun x x₁ y₁ ↦ ?_, fun x x₁ ↦ ?_,
    fun x x₁ ↦ ?_, fun x y ↦ ?_, fun hq x ↦ hq ▸ diagWedgeMod_zero_eq_one _⟩,
    fun x ↦ wedgeMod_self _⟩ <;> dsimp only
  · have h1 : wedgeMod q (Quotient.out (x * x₁)) (Quotient.out y) =
        wedgeMod q (Quotient.out x * Quotient.out x₁) (Quotient.out y) :=
      wedgeMod_eq_of_mk_eq hA (by simp [hout]) rfl
    have h2 : wedgeMod q (Quotient.out (x * x₁ * x⁻¹)) (Quotient.out (x * y * x⁻¹)) =
        wedgeMod q (Quotient.out x * Quotient.out x₁ * (Quotient.out x)⁻¹)
          (Quotient.out x * Quotient.out y * (Quotient.out x)⁻¹) :=
      wedgeMod_eq_of_mk_eq hA (by simp [hout]) (by simp [hout])
    rw [h1, h2, wedgeMod_mul_left]
  · have h1 : wedgeMod q (Quotient.out x) (Quotient.out (y * y₁)) =
        wedgeMod q (Quotient.out x) (Quotient.out y * Quotient.out y₁) :=
      wedgeMod_eq_of_mk_eq hA rfl (by simp [hout])
    have h2 : wedgeMod q (Quotient.out (y * x * y⁻¹)) (Quotient.out (y * y₁ * y⁻¹)) =
        wedgeMod q (Quotient.out y * Quotient.out x * (Quotient.out y)⁻¹)
          (Quotient.out y * Quotient.out y₁ * (Quotient.out y)⁻¹) :=
      wedgeMod_eq_of_mk_eq hA (by simp [hout]) (by simp [hout])
    rw [h1, h2, wedgeMod_mul_right]
  · have h1 : wedgeMod q (Quotient.out (x ^ q * x₁ * (x ^ q)⁻¹))
        (Quotient.out (x ^ q * y₁ * (x ^ q)⁻¹)) =
        wedgeMod q ((Quotient.out x) ^ q * Quotient.out x₁ * ((Quotient.out x) ^ q)⁻¹)
          ((Quotient.out x) ^ q * Quotient.out y₁ * ((Quotient.out x) ^ q)⁻¹) :=
      wedgeMod_eq_of_mk_eq hA (by simp [hout]) (by simp [hout])
    rw [h1, diagWedgeMod_conj_wedgeMod]
  · have h1 : diagWedgeMod q (Quotient.out (x * x₁)) =
        diagWedgeMod q (Quotient.out x * Quotient.out x₁) :=
      diagWedgeMod_eq_of_mk_eq hA (by simp [hout])
    rw [h1, diagWedgeMod_mul]
    congr 2
    refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
    exact wedgeMod_eq_of_mk_eq hA (by simp [hout]) (by simp [hout])
  · have h1 : wedgeMod q (Quotient.out (x ^ q)) (Quotient.out (x₁ ^ q)) =
        wedgeMod q ((Quotient.out x) ^ q) ((Quotient.out x₁) ^ q) :=
      wedgeMod_eq_of_mk_eq hA (by simp [hout]) (by simp [hout])
    rw [h1, commutatorElement_diagWedgeMod]
  · have h1 : diagWedgeMod q (Quotient.out ⁅x, y⁆) =
        diagWedgeMod q ⁅Quotient.out x, Quotient.out y⁆ :=
      diagWedgeMod_eq_of_mk_eq hA (by simp [hout])
    rw [h1, diagWedgeMod_commutator]

/-- Quotient invariance of the non-abelian $q$-exterior square: if
$A \le E^{\wedge, q}(G)$, then $G \wedge^q G \simeq_* (G / A) \wedge^q (G / A)$
canonically via the projection $G \to_* G / A$. -/
noncomputable def exteriorSquareModQuotientMulEquiv (q : ℕ) {G : Type*} [Group G]
    {A : Subgroup G} [A.Normal] (hA : A ≤ exteriorQPowerCenter q G) :
    NonabelianExteriorSquareMod q G ≃* NonabelianExteriorSquareMod q (G ⧸ A) where
  toFun := mapExteriorMod q (QuotientGroup.mk' A)
  invFun := liftExteriorMod q
    (fun x y : G ⧸ A ↦ wedgeMod q (Quotient.out x) (Quotient.out y))
    (fun x : G ⧸ A ↦ diagWedgeMod q (Quotient.out x))
    (isExteriorModHom_quotientOut q hA)
  left_inv x := by
    have hL : (liftExteriorMod q (fun x y : G ⧸ A ↦ wedgeMod q (Quotient.out x) (Quotient.out y))
          (fun x : G ⧸ A ↦ diagWedgeMod q (Quotient.out x))
          (isExteriorModHom_quotientOut q hA)).comp
        (mapExteriorMod q (QuotientGroup.mk' A)) = MonoidHom.id _ :=
      exteriorMod_hom_ext
        (fun g h ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, mapExteriorMod_wedgeMod,
            liftExteriorMod_wedgeMod]
          exact wedgeMod_eq_of_mk_eq hA (Quotient.out_eq _) (Quotient.out_eq _))
        (fun g ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, mapExteriorMod_diagWedgeMod,
            liftExteriorMod_diagWedgeMod]
          exact diagWedgeMod_eq_of_mk_eq hA (Quotient.out_eq _))
    exact DFunLike.congr_fun hL x
  right_inv y := by
    have hR : (mapExteriorMod q (QuotientGroup.mk' A)).comp
        (liftExteriorMod q (fun x y : G ⧸ A ↦ wedgeMod q (Quotient.out x) (Quotient.out y))
          (fun x : G ⧸ A ↦ diagWedgeMod q (Quotient.out x))
          (isExteriorModHom_quotientOut q hA)) = MonoidHom.id _ :=
      exteriorMod_hom_ext
        (fun x x₁ ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, liftExteriorMod_wedgeMod,
            mapExteriorMod_wedgeMod, QuotientGroup.mk'_apply, Quotient.out_eq])
        (fun x ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, liftExteriorMod_diagWedgeMod,
            mapExteriorMod_diagWedgeMod, QuotientGroup.mk'_apply, Quotient.out_eq])
    exact DFunLike.congr_fun hR y
  map_mul' := map_mul _

section
variable {q : ℕ} {G : Type*} [Group G]

@[simp, grind =]
theorem exteriorSquareModQuotientMulEquiv_wedgeMod {A : Subgroup G} [A.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (g h : G) :
    exteriorSquareModQuotientMulEquiv q hA (wedgeMod q g h) =
      wedgeMod q (g : G ⧸ A) (h : G ⧸ A) := by
  simp [exteriorSquareModQuotientMulEquiv]

@[simp, grind =]
theorem exteriorSquareModQuotientMulEquiv_diagWedgeMod {A : Subgroup G} [A.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (g : G) :
    exteriorSquareModQuotientMulEquiv q hA (diagWedgeMod q g) = diagWedgeMod q (g : G ⧸ A) := by
  simp [exteriorSquareModQuotientMulEquiv]

@[simp, grind =]
theorem exteriorSquareModQuotientMulEquiv_symm_wedgeMod {A : Subgroup G} [A.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (g h : G) :
    (exteriorSquareModQuotientMulEquiv q hA).symm (wedgeMod q (g : G ⧸ A) (h : G ⧸ A)) =
      wedgeMod q g h :=
  (exteriorSquareModQuotientMulEquiv q hA).symm_apply_eq.mpr
    (exteriorSquareModQuotientMulEquiv_wedgeMod hA g h).symm

@[simp, grind =]
theorem exteriorSquareModQuotientMulEquiv_symm_diagWedgeMod {A : Subgroup G} [A.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (g : G) :
    (exteriorSquareModQuotientMulEquiv q hA).symm (diagWedgeMod q (g : G ⧸ A)) =
      diagWedgeMod q g :=
  (exteriorSquareModQuotientMulEquiv q hA).symm_apply_eq.mpr
    (exteriorSquareModQuotientMulEquiv_diagWedgeMod hA g).symm

/-- The underlying homomorphism of `exteriorSquareModQuotientMulEquiv` is `mapExteriorMod`. -/
theorem exteriorSquareModQuotientMulEquiv_toMonoidHom {A : Subgroup G} [A.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) :
    (exteriorSquareModQuotientMulEquiv q hA).toMonoidHom =
      mapExteriorMod q (QuotientGroup.mk' A) := by
  ext <;> simp [exteriorSquareModQuotientMulEquiv]

end

end QuotientInvariance

section Abelian

variable {q : ℕ} {A : Type*} [CommGroup A]

private lemma tensorMod_mul_left_rev_of_commGroup (a₁ a₂ b : A) :
    tensorMod q (a₁ * a₂) b = tensorMod q a₂ b * tensorMod q a₁ b := by
  rw [tensorMod_mul_left, mul_inv_cancel_comm, mul_inv_cancel_comm]

private lemma tensorMod_mul_right_of_commGroup (a b₁ b₂ : A) :
    tensorMod q a (b₁ * b₂) = tensorMod q a b₁ * tensorMod q a b₂ := by
  rw [tensorMod_mul_right, mul_inv_cancel_comm, mul_inv_cancel_comm]

/-- When $A$ is a commutative group, any two pure tensors commute in $A \otimes^q A$. -/
theorem commute_tensorMod_of_commGroup (a₁ b₁ a₂ b₂ : A) :
    Commute (tensorMod q a₁ b₁) (tensorMod q a₂ b₂) := by
  have hdouble :
      tensorMod q a₂ b₁ * (tensorMod q a₁ b₁ * tensorMod q a₂ b₂) * tensorMod q a₁ b₂ =
        tensorMod q a₂ b₁ * (tensorMod q a₂ b₂ * tensorMod q a₁ b₁) * tensorMod q a₁ b₂ := by
    calc tensorMod q a₂ b₁ * (tensorMod q a₁ b₁ * tensorMod q a₂ b₂) * tensorMod q a₁ b₂
        = (tensorMod q a₂ b₁ * tensorMod q a₁ b₁) * (tensorMod q a₂ b₂ * tensorMod q a₁ b₂) := by
          group
      _ = tensorMod q (a₁ * a₂) b₁ * tensorMod q (a₁ * a₂) b₂ := by
          rw [← tensorMod_mul_left_rev_of_commGroup, ← tensorMod_mul_left_rev_of_commGroup]
      _ = tensorMod q (a₁ * a₂) (b₁ * b₂) := (tensorMod_mul_right_of_commGroup _ _ _).symm
      _ = tensorMod q a₂ (b₁ * b₂) * tensorMod q a₁ (b₁ * b₂) :=
          tensorMod_mul_left_rev_of_commGroup _ _ _
      _ = (tensorMod q a₂ b₁ * tensorMod q a₂ b₂) * (tensorMod q a₁ b₁ * tensorMod q a₁ b₂) := by
          rw [tensorMod_mul_right_of_commGroup, tensorMod_mul_right_of_commGroup]
      _ = tensorMod q a₂ b₁ * (tensorMod q a₂ b₂ * tensorMod q a₁ b₁) * tensorMod q a₁ b₂ := by
          group
  exact mul_left_cancel (mul_right_cancel hdouble)

private lemma tensorMod_mem_center_of_commGroup (a b : A) :
    tensorMod q a b ∈ Subgroup.center (NonabelianTensorSquareMod q A) := by
  have hcent : Subgroup.centralizer {(tensorMod q a b)} = ⊤ := by
    refine tensorSquareMod_subgroup_eq_top (fun g h ↦ ?_) (fun g ↦ ?_)
    · rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      exact (commute_tensorMod_of_commGroup g h a b).eq.symm
    · rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      have hc := diagMod_conj_tensorMod (q := q) g a b
      rw [mul_inv_cancel_comm, mul_inv_cancel_comm] at hc
      exact (mul_inv_eq_iff_eq_mul.mp hc).symm
  rw [Subgroup.mem_center_iff]; intro g
  have hg : g ∈ Subgroup.centralizer {(tensorMod q a b)} := by rw [hcent]; exact Subgroup.mem_top g
  exact (Subgroup.mem_centralizer_iff.mp hg _ rfl).symm

private lemma diagMod_mem_center_of_commGroup (a : A) :
    diagMod q a ∈ Subgroup.center (NonabelianTensorSquareMod q A) := by
  have hcent : Subgroup.centralizer {(diagMod q a)} = ⊤ := by
    refine tensorSquareMod_subgroup_eq_top (fun g h ↦ ?_) (fun g ↦ ?_)
    · rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      exact Subgroup.mem_center_iff.mp
        (tensorMod_mem_center_of_commGroup (q := q) g h) (diagMod q a)
    · rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      have hcomm : diagMod q g * diagMod q a = diagMod q a * diagMod q g := by
        rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_diagMod,
          ← zpow_natCast g q, tensorMod_zpow_left_of_commute (Commute.all g (a ^ q)),
          ← zpow_natCast a q, tensorMod_zpow_right_of_commute (Commute.all g a),
          ← zpow_mul, mul_comm (q : ℤ), zpow_mul, zpow_natCast, zpow_natCast, ← diagMod_commutator,
          commutatorElement_eq_one_iff_mul_comm.mpr (Commute.all g a).eq, diagMod_one, one_pow]
      exact hcomm.symm
  rw [Subgroup.mem_center_iff]; intro g
  have hg : g ∈ Subgroup.centralizer {(diagMod q a)} := by rw [hcent]; exact Subgroup.mem_top g
  exact (Subgroup.mem_centralizer_iff.mp hg _ rfl).symm

/-- When $A$ is a commutative group, `NonabelianTensorSquareMod q A` is commutative. -/
theorem mul_comm_tensorSquareMod_of_commGroup (x y : NonabelianTensorSquareMod q A) :
    x * y = y * x := by
  have hcent : Subgroup.center (NonabelianTensorSquareMod q A) = ⊤ :=
    tensorSquareMod_subgroup_eq_top
      tensorMod_mem_center_of_commGroup diagMod_mem_center_of_commGroup
  have hx : x ∈ Subgroup.center (NonabelianTensorSquareMod q A) := by
    rw [hcent]; exact Subgroup.mem_top x
  exact (Subgroup.mem_center_iff.mp hx y).symm

/-- When $A$ is a commutative group, `NonabelianTensorSquareMod q A` is multiplicatively
commutative. -/
instance instIsMulCommutative_tensorSquareMod_of_commGroup :
    IsMulCommutative (NonabelianTensorSquareMod q A) :=
  ⟨⟨mul_comm_tensorSquareMod_of_commGroup⟩⟩

/-- Canonical `CommGroup` structure on `NonabelianTensorSquareMod q A` when `A` is commutative. -/
instance instCommGroupTensorSquareModOfCommGroup :
    CommGroup (NonabelianTensorSquareMod q A) :=
  { (inferInstance : Group (NonabelianTensorSquareMod q A)) with
    mul_comm := mul_comm_tensorSquareMod_of_commGroup }

/-- When $A$ is a finitely generated commutative group, `NonabelianTensorSquareMod q A` is
finitely generated. -/
instance instFG_tensorSquareMod_of_commGroup_of_fg [Group.FG A] :
    Group.FG (NonabelianTensorSquareMod q A) := by
  obtain ⟨S, hS_closure, hS_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  let T : Set (NonabelianTensorSquareMod q A) :=
    (fun p : A × A ↦ tensorMod q p.1 p.2) '' (S ×ˢ S) ∪ (fun x : A ↦ diagMod q x) '' S
  have hT_fin : T.Finite := ((hS_fin.prod hS_fin).image _).union (hS_fin.image _)
  let K : Subgroup (NonabelianTensorSquareMod q A) := Subgroup.closure T
  have hS_tensor : ∀ x ∈ S, ∀ b : A, tensorMod q x b ∈ K := by
    intro x hx
    let H₁ : Subgroup A :=
      { carrier := {b : A | tensorMod q x b ∈ K}
        one_mem' := by change tensorMod q x 1 ∈ K; rw [tensorMod_one_right]; exact K.one_mem
        mul_mem' := fun {b₁ b₂} hb₁ hb₂ ↦ by
          change tensorMod q x (b₁ * b₂) ∈ K
          rw [tensorMod_mul_right_of_commGroup]; exact K.mul_mem hb₁ hb₂
        inv_mem' := fun {b} hb ↦ by
          change tensorMod q x b⁻¹ ∈ K
          rw [← zpow_neg_one, tensorMod_zpow_right_of_commute (Commute.all x b), zpow_neg_one]
          exact K.inv_mem hb }
    have hH₁ : H₁ = ⊤ := by
      rw [eq_top_iff, ← hS_closure, Subgroup.closure_le]
      intro y hy
      exact Subgroup.subset_closure (Or.inl ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    intro b
    change b ∈ H₁
    rw [hH₁]; exact Subgroup.mem_top b
  have hall_tensor : ∀ a b : A, tensorMod q a b ∈ K := by
    let H₂ : Subgroup A :=
      { carrier := {a : A | ∀ b : A, tensorMod q a b ∈ K}
        one_mem' := fun b ↦ by rw [tensorMod_one_left]; exact K.one_mem
        mul_mem' := fun {a₁ a₂} ha₁ ha₂ b ↦ by
          rw [tensorMod_mul_left_rev_of_commGroup]; exact K.mul_mem (ha₂ b) (ha₁ b)
        inv_mem' := fun {a} ha b ↦ by
          change tensorMod q a⁻¹ b ∈ K
          rw [← zpow_neg_one, tensorMod_zpow_left_of_commute (Commute.all a b), zpow_neg_one]
          exact K.inv_mem (ha b) }
    have hH₂ : H₂ = ⊤ := by
      rw [eq_top_iff, ← hS_closure, Subgroup.closure_le]
      intro x hx b
      exact hS_tensor x hx b
    intro a b
    have ha : a ∈ H₂ := by rw [hH₂]; exact Subgroup.mem_top a
    exact ha b
  have hall_diag : ∀ a : A, diagMod q a ∈ K := by
    let H₃ : Subgroup A :=
      { carrier := {a : A | diagMod q a ∈ K}
        one_mem' := by change diagMod q 1 ∈ K; rw [diagMod_one]; exact K.one_mem
        mul_mem' := fun {a₁ a₂} ha₁ ha₂ ↦ by
          change diagMod q (a₁ * a₂) ∈ K
          rw [diagMod_mul]
          refine K.mul_mem (K.mul_mem ha₁ (K.list_prod_mem fun z hz ↦ ?_)) ha₂
          rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
          exact hall_tensor _ _
        inv_mem' := fun {a} ha ↦ by
          change diagMod q a⁻¹ ∈ K
          have h := diagMod_mul (q := q) a a⁻¹
          rw [mul_inv_cancel, diagMod_one] at h
          have hprod : ((List.range (q - 1)).map fun j : ℕ ↦
              tensorMod q a⁻¹ ((a ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * a⁻¹ *
                (a ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod ∈ K :=
            K.list_prod_mem fun z hz ↦ by
              rcases List.mem_map.mp hz with ⟨j, _, rfl⟩; exact hall_tensor _ _
          have heq : diagMod q a⁻¹ =
              (diagMod q a * ((List.range (q - 1)).map fun j : ℕ ↦
                tensorMod q a⁻¹ ((a ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * a⁻¹ *
                  (a ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod)⁻¹ :=
            eq_inv_of_mul_eq_one_right h.symm
          rw [heq]
          exact K.inv_mem (K.mul_mem ha hprod) }
    have hH₃ : H₃ = ⊤ := by
      rw [eq_top_iff, ← hS_closure, Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (Or.inr ⟨x, hx, rfl⟩)
    intro a
    change a ∈ H₃
    rw [hH₃]; exact Subgroup.mem_top a
  exact Group.fg_iff.mpr ⟨T, tensorSquareMod_subgroup_eq_top hall_tensor hall_diag, hT_fin⟩

end Abelian

section Witnesses

/-- Positive satisfiability witness for `IsTensorModHom` via commutators and $q$-th powers on
$\mathrm{Perm}(\mathrm{Fin}\, 3)$. -/
theorem exists_isTensorModHom (q : ℕ) :
    ∃ (f : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3))
      (d : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)), IsTensorModHom q f d :=
  ⟨fun g h ↦ ⁅g, h⁆, fun g ↦ g ^ q, isTensorModHom_commutator_pow q _⟩

/-- Non-tautology witness for `IsTensorModHom`: a constant non-identity map fails at `q = 0`. -/
theorem exists_not_isTensorModHom {G Q : Type*} [Group G] [Group Q] [Nontrivial Q] :
    ∃ (f : G → G → Q) (d : G → Q), ¬ IsTensorModHom 0 f d :=
  let ⟨x, hx⟩ := exists_ne (1 : Q)
  ⟨fun _ _ ↦ 1, fun _ ↦ x, fun h ↦ hx (h.diag_zero_eq_one 1)⟩

/-- For every $q \in \mathbb{N}$, `wedgeMod q (Equiv.swap 0 1) (Equiv.swap 1 2) ≠ 1` in
`NonabelianExteriorSquareMod q (Equiv.Perm (Fin 3))`. -/
theorem wedgeMod_swap_fin3_ne_one (q : ℕ) :
    wedgeMod q (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) ≠ 1 := by
  intro h
  apply NonabelianExteriorSquare.commutator_swap_fin3_ne_one
  rw [← etaHom_wedgeMod (q := q), h, map_one]

/-- `NonabelianExteriorSquareMod q (Equiv.Perm (Fin 3))` is nontrivial for every
$q \in \mathbb{N}$. -/
instance instNontrivialExteriorSquareModPermFin3 (q : ℕ) :
    Nontrivial (NonabelianExteriorSquareMod q (Equiv.Perm (Fin 3))) :=
  ⟨⟨wedgeMod q (Equiv.swap 0 1) (Equiv.swap 1 2), 1, wedgeMod_swap_fin3_ne_one q⟩⟩

/-- `NonabelianTensorSquareMod q (Equiv.Perm (Fin 3))` is nontrivial for every
$q \in \mathbb{N}$. -/
instance instNontrivialTensorSquareModPermFin3 (q : ℕ) :
    Nontrivial (NonabelianTensorSquareMod q (Equiv.Perm (Fin 3))) :=
  ⟨⟨tensorMod q (Equiv.swap 0 1) (Equiv.swap 1 2), 1, fun h ↦
    wedgeMod_swap_fin3_ne_one q (by rw [wedgeMod_def, h, map_one])⟩⟩

/-- At $q = 2$ on `Multiplicative (ZMod 4)`, `diagWedgeMod 2 (ofAdd 1) ≠ 1`. -/
theorem diagWedgeMod_two_ofAdd_one_ne_one :
    diagWedgeMod 2 (Multiplicative.ofAdd (1 : ZMod 4)) ≠ 1 := by
  intro h
  have h1 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 := by
    simpa only [etaHom_diagWedgeMod, map_one] using
      congrArg (etaHom 2 (Multiplicative (ZMod 4))) h
  have h2 := congrArg Multiplicative.toAdd h1
  simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h2
  revert h2; decide

/-- `NonabelianExteriorSquareMod 2 (Multiplicative (ZMod 4))` is nontrivial. -/
instance instNontrivialExteriorSquareModTwoZMod4 :
    Nontrivial (NonabelianExteriorSquareMod 2 (Multiplicative (ZMod 4))) :=
  ⟨⟨diagWedgeMod 2 (Multiplicative.ofAdd (1 : ZMod 4)), 1, diagWedgeMod_two_ofAdd_one_ne_one⟩⟩

/-- For any cyclic group $G$, `NonabelianExteriorSquareMod 0 G` is trivial (`Subsingleton`). -/
theorem subsingleton_exteriorSquareMod_zero_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    Subsingleton (NonabelianExteriorSquareMod 0 G) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  have htop : (⊥ : Subgroup (NonabelianExteriorSquareMod 0 G)) = ⊤ :=
    exteriorSquareMod_subgroup_eq_top (fun g h ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha g)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha h)
      rw [Subgroup.mem_bot, wedgeMod_zpow_left_of_commute ((Commute.refl a).zpow_right n),
        wedgeMod_zpow_right_of_commute (Commute.refl a), wedgeMod_self, one_zpow, one_zpow])
      (fun g ↦ by rw [Subgroup.mem_bot, diagWedgeMod_zero_eq_one])
  refine ⟨fun x y ↦ ?_⟩
  have hx : x ∈ (⊥ : Subgroup (NonabelianExteriorSquareMod 0 G)) := by
    rw [htop]; exact Subgroup.mem_top x
  have hy : y ∈ (⊥ : Subgroup (NonabelianExteriorSquareMod 0 G)) := by
    rw [htop]; exact Subgroup.mem_top y
  rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]

/-- `NonabelianExteriorSquareMod 0 (Multiplicative (ZMod 4))` is trivial, separating $q = 0$ from
$q = 2$. -/
instance instSubsingletonExteriorSquareModZeroZMod4 :
    Subsingleton (NonabelianExteriorSquareMod 0 (Multiplicative (ZMod 4))) :=
  subsingleton_exteriorSquareMod_zero_of_isCyclic _

/-- At $q = 2$ on `Multiplicative (ZMod 4)`, `exteriorQCenter 2 = ⊤`. -/
theorem exteriorQCenter_two_zmod4_eq_top :
    exteriorQCenter 2 (Multiplicative (ZMod 4)) = ⊤ := by
  rw [eq_top_iff]
  intro g _ h
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := Multiplicative (ZMod 4))
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha g)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha h)
  rw [wedgeMod_zpow_left_of_commute ((Commute.refl a).zpow_right n),
    wedgeMod_zpow_right_of_commute (Commute.refl a), wedgeMod_self, one_zpow, one_zpow]

/-- At $q = 2$ on `Multiplicative (ZMod 4)`, `exteriorQPowerCenter 2 ≠ ⊤`, separating it from
`exteriorQCenter 2`. -/
theorem exteriorQPowerCenter_two_zmod4_ne_top :
    exteriorQPowerCenter 2 (Multiplicative (ZMod 4)) ≠ ⊤ := by
  intro htop
  have hmem : Multiplicative.ofAdd (1 : ZMod 4) ∈
      exteriorQPowerCenter 2 (Multiplicative (ZMod 4)) := by
    rw [htop]; exact Subgroup.mem_top _
  exact diagWedgeMod_two_ofAdd_one_ne_one hmem.2

end Witnesses

end Group.NonabelianTensorMod
