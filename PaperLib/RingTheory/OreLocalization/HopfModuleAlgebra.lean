module

public import PaperLib.RingTheory.OreLocalization.SelfAdjointSubmonoid
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Coalgebra.Primitive
public import TauCeti.Algebra.HopfAlgebra.Star

import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Left Hopf Module Algebras, Module $*$-Algebras, and Ore Localization

This module develops left $H$-module algebras (`Bialgebra.LeftModuleAlgebra`), $H$-invariant
subalgebras (`Bialgebra.invariantSubalgebra`), left $H$-module $*$-algebras
(`HopfAlgebra.LeftModuleStarAlgebra`), unit and Ore-fraction action formulas for group-like and
skew-primitive elements, and canonical left $H$-module algebra and module $*$-algebra structures on
central $H$-invariant Ore localizations $A[S^{-1}]$.

## Main declarations

- `Bialgebra.LeftModuleAlgebra`, `Bialgebra.invariantSubalgebra`,
  `HopfAlgebra.LeftModuleStarAlgebra`: left $H$-module ($*$-)algebras and invariants $A^H$.
- `IsGroupLikeElem.smul_inv_eq`, `Coalgebra.IsSkewPrimitiveElem.smul_inv_eq`,
  `OreLocalization.smul_oreDiv_of_isSkewPrimitive`: unit and Ore-fraction action formulas.
- `OreLocalization.instModuleOfCentralInvariant`,
  `OreLocalization.instLeftModuleAlgebraOfCentralInvariant`,
  `OreLocalization.instLeftModuleStarAlgebraOfCentralInvariant`: localization at central
  $H$-invariant (and self-adjoint) Ore submonoids, with `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Coalgebra TensorProduct


private lemma smul_comm_of_tower {k H A : Type*} [CommSemiring k] [Semiring H] [Algebra k H]
    [AddCommMonoid A] [Module k A] [Module H A] [IsScalarTower k H A]
    (c : k) (h : H) (a : A) : h • (c • a) = c • (h • a) := by
  have h1 : ∀ x : A, c • x = algebraMap k H c • x := fun x ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  rw [h1 a, ← mul_smul, ← Algebra.commutes, mul_smul, ← h1 (h • a)]

namespace Bialgebra

section ActMul

variable (k H A : Type*) [CommSemiring k] [Semiring H] [Algebra k H]
  [Semiring A] [Algebra k A] [Module H A] [IsScalarTower k H A]

/-- The $k$-linear map $(H \otimes_k H) \to_k A \to_k A \to_k A$ sending $h_1 \otimes h_2$ to
$(a, b) \mapsto (h_1 \cdot a)(h_2 \cdot b)$. -/
noncomputable def actMulLinearMap : (H ⊗[k] H) →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun h₁ h₂ ↦ LinearMap.mk₂ k (fun a b ↦ (h₁ • a) * (h₂ • b))
      (fun _ _ _ ↦ by rw [smul_add, add_mul])
      (fun _ _ _ ↦ by rw [smul_comm_of_tower, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [smul_add, mul_add])
      (fun _ _ _ ↦ by rw [smul_comm_of_tower, mul_smul_comm]))
    (fun _ _ _ ↦ by ext; simp [add_smul, add_mul]) (fun _ _ _ ↦ by ext; simp [smul_assoc])
    (fun _ _ _ ↦ by ext; simp [add_smul, mul_add]) (fun _ _ _ ↦ by ext; simp [smul_assoc])

variable {k H A} in
/-- On pure tensors, `actMulLinearMap` sends `h₁ ⊗ₜ h₂` and `(a, b)` to `(h₁ • a) * (h₂ • b)`. -/
@[simp, grind =]
theorem actMulLinearMap_tmul (h₁ h₂ : H) (a b : A) :
    actMulLinearMap k H A (h₁ ⊗ₜ[k] h₂) a b = (h₁ • a) * (h₂ • b) := by simp [actMulLinearMap]

end ActMul

/-- A $k$-algebra $A$ equipped with a compatible left $H$-module structure over a $k$-bialgebra $H$
is a **left $H$-module algebra** (`Bialgebra.LeftModuleAlgebra`) if
$h \cdot (a b) = \sum_{(h)} (h_{(1)} \cdot a)(h_{(2)} \cdot b)$ and
$h \cdot 1_A = \varepsilon(h) \cdot 1_A$. -/
class LeftModuleAlgebra (k H A : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]
    [Semiring A] [Algebra k A] [Module H A] [IsScalarTower k H A] : Prop where
  /-- Measuring of multiplication via comultiplication. -/
  smul_mul_eq : ∀ (h : H) (a b : A), h • (a * b) = actMulLinearMap k H A (Coalgebra.comul h) a b
  /-- Measuring of the multiplicative identity via the counit. -/
  smul_one_eq : ∀ h : H, h • (1 : A) = Coalgebra.counit (R := k) h • (1 : A)

section DefIff

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [Module H A] [IsScalarTower k H A]

variable (k H A) in
/-- Propositional equality unfolding `Bialgebra.LeftModuleAlgebra`. -/
theorem leftModuleAlgebra_def :
    LeftModuleAlgebra k H A =
      ((∀ (h : H) (a b : A), h • (a * b) = actMulLinearMap k H A (Coalgebra.comul h) a b) ∧
        ∀ h : H, h • (1 : A) = Coalgebra.counit (R := k) h • (1 : A)) :=
  propext ⟨fun h ↦ ⟨h.smul_mul_eq, h.smul_one_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Characterization of `Bialgebra.LeftModuleAlgebra` via comultiplication and counit axioms. -/
@[grind =]
theorem leftModuleAlgebra_iff :
    LeftModuleAlgebra k H A ↔
      (∀ (h : H) (a b : A), h • (a * b) = actMulLinearMap k H A (Coalgebra.comul h) a b) ∧
        ∀ h : H, h • (1 : A) = Coalgebra.counit (R := k) h • (1 : A) :=
  ⟨fun h ↦ ⟨h.smul_mul_eq, h.smul_one_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

end DefIff

section LeftModuleAlgebraAPI

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [Module H A] [IsScalarTower k H A] [LeftModuleAlgebra k H A]

/-- Measuring of a product `a * b` under `h • (a * b)` via `Coalgebra.comul h`. -/
theorem LeftModuleAlgebra.smul_mul (h : H) (a b : A) :
    h • (a * b) = actMulLinearMap k H A (Coalgebra.comul h) a b := smul_mul_eq h a b

/-- Sweedler sum expansion $h \cdot (a b) = \sum_i (h_{(1), i} \cdot a)(h_{(2), i} \cdot b)$ for any
coproduct representation `𝓡` of $\Delta(h)$. -/
theorem LeftModuleAlgebra.smul_mul_eq_sum {ι : Type*} {h : H} (𝓡 : Coalgebra.Repr k h ι)
    (a b : A) : h • (a * b) = ∑ i ∈ 𝓡.index, (𝓡.left i • a) * (𝓡.right i • b) := by
  rw [LeftModuleAlgebra.smul_mul (k := k), ← 𝓡.eq, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ actMulLinearMap_tmul _ _ _ _

/-- Measuring of the multiplicative identity `1 : A` via `Coalgebra.counit`. -/
theorem LeftModuleAlgebra.smul_one (h : H) :
    h • (1 : A) = Coalgebra.counit (R := k) h • (1 : A) := smul_one_eq h

private lemma smul_mul_of_forall_counit_left {s : A}
    (hs : ∀ h : H, h • s = Coalgebra.counit (R := k) h • s) (h : H) (a : A) :
    h • (s * a) = s * (h • a) := by
  rw [LeftModuleAlgebra.smul_mul_eq_sum (ℛ k h) s a]
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ k h), Finset.sum_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [hs, Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, smul_assoc]

variable (k H A) in
/-- The **$H$-invariant subalgebra** $A^H = \{a \in A \mid \forall h \in H,\; h \cdot a =
\varepsilon(h) \cdot a\}$ of a left $H$-module algebra $A$. -/
def invariantSubalgebra : Subalgebra k A where
  carrier := {a : A | ∀ h : H, h • a = Coalgebra.counit (R := k) h • a}
  mul_mem' ha hb h := by rw [smul_mul_of_forall_counit_left ha h, hb h, Algebra.mul_smul_comm]
  one_mem' h := LeftModuleAlgebra.smul_one (k := k) h
  add_mem' ha hb h := by rw [smul_add, ha h, hb h, smul_add]
  zero_mem' h := by rw [smul_zero, smul_zero]
  algebraMap_mem' c h := by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm_of_tower, LeftModuleAlgebra.smul_one (k := k),
      smul_comm]

variable (k H A) in
/-- Carrier characterization of `Bialgebra.invariantSubalgebra`. -/
theorem invariantSubalgebra_def :
    (invariantSubalgebra k H A : Set A) =
      {a : A | ∀ h : H, h • a = Coalgebra.counit (R := k) h • a} := rfl

/-- Membership in `Bialgebra.invariantSubalgebra` holds iff `h • a = ε(h) • a` for all `h : H`. -/
@[grind =]
theorem mem_invariantSubalgebra_iff {a : A} :
    a ∈ invariantSubalgebra k H A ↔ ∀ h : H, h • a = Coalgebra.counit (R := k) h • a := Iff.rfl

/-- Left linearity over $A^H$: if $s \in A^H$, then $h \cdot (s a) = s (h \cdot a)$. -/
theorem smul_mul_of_mem_invariantSubalgebra_left {s : A} (hs : s ∈ invariantSubalgebra k H A)
    (h : H) (a : A) : h • (s * a) = s * (h • a) := smul_mul_of_forall_counit_left hs h a

/-- Right linearity over $A^H$: if $s \in A^H$, then $h \cdot (a s) = (h \cdot a) s$. -/
theorem smul_mul_of_mem_invariantSubalgebra_right {s : A} (hs : s ∈ invariantSubalgebra k H A)
    (h : H) (a : A) : h • (a * s) = (h • a) * s := by
  rw [LeftModuleAlgebra.smul_mul_eq_sum (ℛ k h) a s]
  conv_rhs => rw [← Coalgebra.sum_smul_counit (ℛ k h), Finset.sum_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [hs, Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, smul_assoc]

end LeftModuleAlgebraAPI

end Bialgebra

/-- Generator criterion for `Bialgebra.LeftModuleAlgebra` over a monoid bialgebra $k[G]$: if each
group-like basis element $\delta_g$ acts multiplicatively on products and fixes $1_A$, then $A$ is a
left $k[G]$-module algebra. -/
theorem MonoidAlgebra.leftModuleAlgebra_of_single {k G A : Type*} [CommSemiring k] [Monoid G]
    [Semiring A] [Algebra k A] [Module (MonoidAlgebra k G) A]
    [IsScalarTower k (MonoidAlgebra k G) A]
    (hmul : ∀ (g : G) (a b : A), MonoidAlgebra.single g (1 : k) • (a * b) =
      (MonoidAlgebra.single g (1 : k) • a) * (MonoidAlgebra.single g (1 : k) • b))
    (hone : ∀ g : G, MonoidAlgebra.single g (1 : k) • (1 : A) = 1) :
    Bialgebra.LeftModuleAlgebra k (MonoidAlgebra k G) A where
  smul_mul_eq h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ =>
      rw [add_smul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ih₁, ih₂]
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      rw [hsc, smul_assoc, hmul, map_smul, map_smul, MonoidAlgebra.comul_single]; simp
  smul_one_eq h := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [add_smul, map_add, add_smul, ih₁, ih₂]
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      rw [hsc, smul_assoc, hone, map_smul, MonoidAlgebra.counit_single, Bialgebra.counit_one,
        smul_eq_mul, mul_one]

/-- A **left $H$-module $*$-algebra** (`HopfAlgebra.LeftModuleStarAlgebra`) over a Hopf $*$-algebra
$H$ (`TauCeti.StarCoalgebra k H`) is a left $H$-module algebra $A$ satisfying
$(h \cdot a)^* = (S_H(h))^* \cdot a^*$ for all $h \in H$ and $a \in A$. -/
class HopfAlgebra.LeftModuleStarAlgebra (k H A : Type*) [CommSemiring k] [StarRing k]
    [Semiring H] [StarRing H] [HopfAlgebra k H] [StarModule k H] [TauCeti.StarCoalgebra k H]
    [Semiring A] [StarRing A] [Algebra k A] [StarModule k A] [Module H A]
    [IsScalarTower k H A] : Prop extends Bialgebra.LeftModuleAlgebra k H A where
  /-- Compatibility of the $H$-action with $*$-involutions via the star-antipode. -/
  star_smul_eq : ∀ (h : H) (a : A), star (h • a) = star (HopfAlgebra.antipode k h) • star a

section StarDefIff

variable {k H A : Type*} [CommSemiring k] [StarRing k] [Semiring H] [StarRing H]
  [HopfAlgebra k H] [StarModule k H] [TauCeti.StarCoalgebra k H]
  [Semiring A] [StarRing A] [Algebra k A] [StarModule k A] [Module H A] [IsScalarTower k H A]

variable (k H A) in
/-- Propositional equality unfolding `HopfAlgebra.LeftModuleStarAlgebra`. -/
theorem HopfAlgebra.leftModuleStarAlgebra_def :
    HopfAlgebra.LeftModuleStarAlgebra k H A =
      (Bialgebra.LeftModuleAlgebra k H A ∧
        ∀ (h : H) (a : A), star (h • a) = star (HopfAlgebra.antipode k h) • star a) :=
  propext ⟨fun h ↦ ⟨h.toLeftModuleAlgebra, h.star_smul_eq⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with star_smul_eq := h₂ }⟩

/-- Characterization of `HopfAlgebra.LeftModuleStarAlgebra` via star-antipode compatibility. -/
@[grind =]
theorem HopfAlgebra.leftModuleStarAlgebra_iff :
    HopfAlgebra.LeftModuleStarAlgebra k H A ↔
      Bialgebra.LeftModuleAlgebra k H A ∧
        ∀ (h : H) (a : A), star (h • a) = star (HopfAlgebra.antipode k h) • star a :=
  ⟨fun h ↦ ⟨h.toLeftModuleAlgebra, h.star_smul_eq⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with star_smul_eq := h₂ }⟩

end StarDefIff



section SemiringUnits

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [Module H A] [IsScalarTower k H A] [Bialgebra.LeftModuleAlgebra k H A]

/-- Multiplicativity of a group-like element: $g \cdot (a b) = (g \cdot a)(g \cdot b)$. -/
theorem IsGroupLikeElem.smul_mul {g : H} (hg : IsGroupLikeElem k g) (a b : A) :
    g • (a * b) = (g • a) * (g • b) := by
  rw [Bialgebra.LeftModuleAlgebra.smul_mul (k := k), hg.comul_eq_tmul_self,
    Bialgebra.actMulLinearMap_tmul]

/-- Unitality of a group-like element: $g \cdot 1_A = 1_A$. -/
theorem IsGroupLikeElem.smul_one {g : H} (hg : IsGroupLikeElem k g) : g • (1 : A) = 1 := by
  rw [Bialgebra.LeftModuleAlgebra.smul_one (k := k), hg.counit_eq_one, one_smul]

/-- Action of a group-like element on a unit: $g \cdot u = v \implies g \cdot u^{-1} = v^{-1}$. -/
theorem IsGroupLikeElem.smul_inv_eq {g : H} (hg : IsGroupLikeElem k g) (u v : Aˣ)
    (hu : g • (u : A) = v) : g • (↑u⁻¹ : A) = ↑v⁻¹ := by
  symm
  apply Units.inv_eq_of_mul_eq_one_right
  rw [← hu, ← hg.smul_mul (k := k), Units.mul_inv, hg.smul_one (k := k)]

/-- Twisted Leibniz rule for a $(g_1, g_2)$-skew-primitive element $x \in H$:
$x \cdot (a b) = (g_1 \cdot a)(x \cdot b) + (x \cdot a)(g_2 \cdot b)$. -/
theorem Coalgebra.IsSkewPrimitiveElem.smul_mul {g₁ g₂ x : H}
    (hx : Coalgebra.IsSkewPrimitiveElem k g₁ g₂ x) (a b : A) :
    x • (a * b) = (g₁ • a) * (x • b) + (x • a) * (g₂ • b) := by
  rw [Bialgebra.LeftModuleAlgebra.smul_mul (k := k), hx.comul_eq_tmul_add_tmul, map_add,
    LinearMap.add_apply, LinearMap.add_apply, Bialgebra.actMulLinearMap_tmul,
    Bialgebra.actMulLinearMap_tmul]

end SemiringUnits

/-- Action of a $(g_1, g_2)$-skew-primitive element $x \in H$ on a unit: if $g_2$ is group-like and
$g_i \cdot u = v_i \in A^\times$, then $x \cdot u^{-1} = -v_1^{-1} (x \cdot u) v_2^{-1}$. -/
theorem Coalgebra.IsSkewPrimitiveElem.smul_inv_eq {k H A : Type*} [CommRing k] [Ring H]
    [Bialgebra k H] [Ring A] [Algebra k A] [Module H A] [IsScalarTower k H A]
    [Bialgebra.LeftModuleAlgebra k H A] {g₁ g₂ x : H}
    (hx : Coalgebra.IsSkewPrimitiveElem k g₁ g₂ x) (hg₂ : IsGroupLikeElem k g₂) (u v₁ v₂ : Aˣ)
    (hu₁ : g₁ • (u : A) = v₁) (hu₂ : g₂ • (u : A) = v₂) :
    x • (↑u⁻¹ : A) = -(↑v₁⁻¹ : A) * (x • (u : A)) * (↑v₂⁻¹ : A) := by
  have h1 : x • ((u : A) * (↑u⁻¹ : A)) = 0 := by
    rw [Units.mul_inv, Bialgebra.LeftModuleAlgebra.smul_one (k := k), hx.counit_eq_zero, zero_smul]
  rw [hx.smul_mul, hu₁, hg₂.smul_inv_eq u v₂ hu₂] at h1
  simpa [mul_assoc] using congr_arg (fun z : A ↦ (↑v₁⁻¹ : A) * z) (eq_neg_of_add_eq_zero_left h1)

namespace OreLocalization

section GroupLikeFractions

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] {S : Submonoid A} [OreSet S] [Module H A]
  [Module H (A[S⁻¹])] [IsScalarTower k H (A[S⁻¹])] [Bialgebra.LeftModuleAlgebra k H (A[S⁻¹])]

/-- Action of a group-like element $g \in H$ on $1 /_{\mathrm{o}} s$: if $g \cdot s = t \in S$,
then $g \cdot (1 /_{\mathrm{o}} s) = 1 /_{\mathrm{o}} t$. -/
theorem smul_one_oreDiv_of_isGroupLikeElem
    (hcompat : ∀ (h : H) (a : A), h • (a /ₒ (1 : S)) = (h • a) /ₒ (1 : S))
    {g : H} (hg : IsGroupLikeElem k g) (s t : S) (hs : g • (s : A) = t) :
    g • ((1 : A) /ₒ s) = (1 : A) /ₒ t :=
  hg.smul_inv_eq (numeratorUnit s) (numeratorUnit t)
    ((hcompat g s).trans (congrArg (· /ₒ (1 : S)) hs))

/-- Action of a group-like element $g \in H$ on $a /_{\mathrm{o}} s$: if $g \cdot s = t \in S$,
then $g \cdot (a /_{\mathrm{o}} s) = (g \cdot a) /_{\mathrm{o}} t$. -/
theorem smul_oreDiv_of_isGroupLikeElem
    (hcompat : ∀ (h : H) (a : A), h • (a /ₒ (1 : S)) = (h • a) /ₒ (1 : S))
    {g : H} (hg : IsGroupLikeElem k g) (a : A) (s t : S) (hs : g • (s : A) = t) :
    g • (a /ₒ s) = (g • a) /ₒ t := by
  have hfrac : a /ₒ s = ((1 : A) /ₒ s) * (a /ₒ 1) := by rw [mul_div_one, one_mul]
  rw [hfrac, hg.smul_mul (k := k), smul_one_oreDiv_of_isGroupLikeElem hcompat hg s t hs, hcompat,
    mul_div_one, one_mul]

end GroupLikeFractions

section SkewPrimitiveFractions

variable {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H]
  [Ring A] [Algebra k A] {S : Submonoid A} [OreSet S] [Module H A]
  [Module H (A[S⁻¹])] [IsScalarTower k H (A[S⁻¹])] [Bialgebra.LeftModuleAlgebra k H (A[S⁻¹])]

/-- Action of a $(g_1, g_2)$-skew-primitive element $x \in H$ on $1 /_{\mathrm{o}} s$:
$x \cdot (1 /_{\mathrm{o}} s) = -(1 /_{\mathrm{o}} t_1)((x \cdot s) /_{\mathrm{o}} 1)
(1 /_{\mathrm{o}} t_2)$. -/
theorem smul_one_oreDiv_of_isSkewPrimitive
    (hcompat : ∀ (h : H) (a : A), h • (a /ₒ (1 : S)) = (h • a) /ₒ (1 : S))
    {g₁ g₂ x : H} (hg₂ : IsGroupLikeElem k g₂) (hx : Coalgebra.IsSkewPrimitiveElem k g₁ g₂ x)
    (s t₁ t₂ : S) (hs₁ : g₁ • (s : A) = t₁) (hs₂ : g₂ • (s : A) = t₂) :
    x • ((1 : A) /ₒ s) = -((1 : A) /ₒ t₁) * ((x • (s : A)) /ₒ 1) * ((1 : A) /ₒ t₂) :=
  (hx.smul_inv_eq hg₂ (numeratorUnit s) (numeratorUnit t₁) (numeratorUnit t₂)
    ((hcompat g₁ s).trans (congrArg (· /ₒ (1 : S)) hs₁))
    ((hcompat g₂ s).trans (congrArg (· /ₒ (1 : S)) hs₂))).trans
    (by dsimp [numeratorUnit]; rw [hcompat])

/-- Action of a $(g_1, g_2)$-skew-primitive element $x \in H$ on $a /_{\mathrm{o}} s$:
$x \cdot (a /_{\mathrm{o}} s) = (x \cdot a) /_{\mathrm{o}} t_1 -
(1 /_{\mathrm{o}} t_1)((x \cdot s) /_{\mathrm{o}} 1)((g_2 \cdot a) /_{\mathrm{o}} t_2)$. -/
theorem smul_oreDiv_of_isSkewPrimitive
    (hcompat : ∀ (h : H) (a : A), h • (a /ₒ (1 : S)) = (h • a) /ₒ (1 : S))
    {g₁ g₂ x : H} (hg₁ : IsGroupLikeElem k g₁) (hg₂ : IsGroupLikeElem k g₂)
    (hx : Coalgebra.IsSkewPrimitiveElem k g₁ g₂ x) (a : A) (s t₁ t₂ : S)
    (hs₁ : g₁ • (s : A) = t₁) (hs₂ : g₂ • (s : A) = t₂) :
    x • (a /ₒ s) =
      (x • a) /ₒ t₁ - ((1 : A) /ₒ t₁) * ((x • (s : A)) /ₒ 1) * ((g₂ • a) /ₒ t₂) := by
  have hfrac : a /ₒ s = ((1 : A) /ₒ s) * (a /ₒ 1) := by rw [mul_div_one, one_mul]
  rw [hfrac, hx.smul_mul, smul_one_oreDiv_of_isGroupLikeElem hcompat hg₁ s t₁ hs₁,
    smul_one_oreDiv_of_isSkewPrimitive hcompat hg₂ hx s t₁ t₂ hs₁ hs₂, hcompat, hcompat,
    mul_div_one, one_mul, mul_assoc (-((1 : A) /ₒ t₁) * ((x • (s : A)) /ₒ 1)), mul_div_one,
    one_mul, neg_mul, neg_mul, sub_eq_add_neg]

end SkewPrimitiveFractions

private lemma mul_comm_of_le_center {M : Type*} [Monoid M] {T : Submonoid M}
    (hcenter : T ≤ Submonoid.center M) (s : T) (a : M) : (s : M) * a = a * (s : M) :=
  (Submonoid.mem_center_iff.mp (hcenter s.property) a).symm

private lemma algebra_smul_oreDiv {R₀ B : Type*} [CommSemiring R₀] [Semiring B] [Algebra R₀ B]
    {T : Submonoid B} [OreSet T] (c : R₀) (a : B) (s : T) : c • (a /ₒ s) = (c • a) /ₒ s := by
  rw [← smul_one_oreDiv_one_smul, smul_eq_mul,
    oreDiv_mul_char (c • 1) a 1 s (c • 1) s
      (by rw [← Algebra.algebraMap_eq_smul_one]; exact (Algebra.commutes c (s : B)).symm),
    mul_one, Algebra.smul_mul_assoc, one_mul]

section CentralInvariant

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] {S : Submonoid A} [OreSet S] [Module H A] [IsScalarTower k H A]
  [Bialgebra.LeftModuleAlgebra k H A]

/-- Well-defined left $H$-action $h \cdot (a /_{\mathrm{o}} s) = (h \cdot a) /_{\mathrm{o}} s$ on
$A[S^{-1}]$ for a central $H$-invariant Ore submonoid $S \subseteq Z(A) \cap A^H$. -/
def smulOfCentralInvariant (hcenter : S ≤ Submonoid.center A)
    (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A) (h : H) : A[S⁻¹] → A[S⁻¹] :=
  liftExpand (fun a s ↦ (h • a) /ₒ s) fun r t s ht ↦ by
    refine oreDiv_eq_iff.mpr ⟨s, t * (s : A), ?_, mul_comm_of_le_center hcenter s (t * s)⟩
    simp only [Submonoid.smul_def, smul_eq_mul]
    rw [mul_comm_of_le_center hcenter s,
      ← Bialgebra.smul_mul_of_mem_invariantSubalgebra_right (hinv s),
      ← Bialgebra.smul_mul_of_mem_invariantSubalgebra_left (hinv ⟨t * s, ht⟩),
      mul_assoc, ← mul_comm_of_le_center hcenter s r, ← mul_assoc]

/-- Definitional unfolding of `OreLocalization.smulOfCentralInvariant`. -/
theorem smulOfCentralInvariant_def (hcenter : S ≤ Submonoid.center A)
    (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A) (h : H) :
    smulOfCentralInvariant hcenter hinv h =
      liftExpand (fun a s ↦ (h • a) /ₒ s) (fun r t s ht ↦ by
        refine oreDiv_eq_iff.mpr ⟨s, t * (s : A), ?_, mul_comm_of_le_center hcenter s (t * s)⟩
        simp only [Submonoid.smul_def, smul_eq_mul]
        rw [mul_comm_of_le_center hcenter s,
          ← Bialgebra.smul_mul_of_mem_invariantSubalgebra_right (hinv s),
          ← Bialgebra.smul_mul_of_mem_invariantSubalgebra_left (hinv ⟨t * s, ht⟩),
          mul_assoc, ← mul_comm_of_le_center hcenter s r, ← mul_assoc]) := rfl

/-- Action of `OreLocalization.smulOfCentralInvariant` on an Ore fraction `a /ₒ s`. -/
@[simp, grind =]
theorem smulOfCentralInvariant_oreDiv (hcenter : S ≤ Submonoid.center A)
    (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A) (h : H) (a : A) (s : S) :
    smulOfCentralInvariant hcenter hinv h (a /ₒ s) = (h • a) /ₒ s := rfl

/-- `Module H A[S⁻¹]` structure for a central $H$-invariant Ore submonoid $S \subseteq A$. -/
@[instance_reducible]
def instModuleOfCentralInvariant (hcenter : S ≤ Submonoid.center A)
    (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A) : Module H (A[S⁻¹]) where
  smul := smulOfCentralInvariant hcenter hinv
  one_smul := OreLocalization.ind fun a s ↦ congrArg (· /ₒ s) (one_smul H a)
  mul_smul h₁ h₂ := OreLocalization.ind fun a s ↦ congrArg (· /ₒ s) (mul_smul h₁ h₂ a)
  smul_zero h := by rw [OreLocalization.zero_def]; exact congrArg (· /ₒ (1 : S)) (smul_zero h)
  smul_add h := OreLocalization.ind fun r₁ s₁ ↦ OreLocalization.ind fun r₂ s₂ ↦ by
    have hc := mul_comm_of_le_center hcenter s₂ s₁
    have hadd := oreDiv_add_char (r := r₁) (r' := r₂) s₁ s₂ (s₁ : A) s₂ hc
    have hadd' := oreDiv_add_char (r := h • r₁) (r' := h • r₂) s₁ s₂ (s₁ : A) s₂ hc
    dsimp only [Submonoid.smul_def, smul_eq_mul] at hadd hadd'
    rw [hadd]
    exact (congrArg (· /ₒ (s₂ * s₁))
      ((smul_add h _ _).trans (congrArg₂ (· + ·)
        (Bialgebra.smul_mul_of_mem_invariantSubalgebra_left (hinv s₂) h r₁)
        (Bialgebra.smul_mul_of_mem_invariantSubalgebra_left (hinv s₁) h r₂)))).trans hadd'.symm
  add_smul h₁ h₂ := OreLocalization.ind fun a s ↦
    (congrArg (· /ₒ s) (add_smul h₁ h₂ a)).trans add_oreDiv.symm
  zero_smul := OreLocalization.ind fun a s ↦
    (congrArg (· /ₒ s) (zero_smul H a)).trans (zero_oreDiv s)

/-- Scalar action formula `h • (a /ₒ s) = (h • a) /ₒ s` for `instModuleOfCentralInvariant`. -/
theorem smul_oreDiv_eq_of_mem_invariantSubalgebra (hcenter : S ≤ Submonoid.center A)
    (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A) (h : H) (a : A) (s : S) :
    @HSMul.hSMul H _ _ (@instHSMul _ _ (instModuleOfCentralInvariant hcenter hinv).toSMul)
      h (a /ₒ s) = (h • a) /ₒ s := rfl

/-- `IsScalarTower k H A[S⁻¹]` compatibility for a central $H$-invariant Ore submonoid. -/
theorem instIsScalarTowerOfCentralInvariant (hcenter : S ≤ Submonoid.center A)
    (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A) :
    @IsScalarTower k H (A[S⁻¹]) _ (instModuleOfCentralInvariant hcenter hinv).toSMul _ := by
  let : Module H (A[S⁻¹]) := instModuleOfCentralInvariant hcenter hinv
  refine ⟨fun c h x ↦ ?_⟩
  induction x using OreLocalization.ind with | _ a s
  rw [smul_oreDiv_eq_of_mem_invariantSubalgebra hcenter hinv,
    smul_oreDiv_eq_of_mem_invariantSubalgebra hcenter hinv, smul_assoc, algebra_smul_oreDiv]

/-- `Bialgebra.LeftModuleAlgebra k H A[S⁻¹]` structure for a central $H$-invariant Ore submonoid
$S \subseteq A$. -/
theorem instLeftModuleAlgebraOfCentralInvariant (hcenter : S ≤ Submonoid.center A)
    (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A) :
    @Bialgebra.LeftModuleAlgebra k H (A[S⁻¹]) _ _ _ _ _
      (instModuleOfCentralInvariant hcenter hinv)
      (instIsScalarTowerOfCentralInvariant hcenter hinv) := by
  let : Module H (A[S⁻¹]) := instModuleOfCentralInvariant hcenter hinv
  let : IsScalarTower k H (A[S⁻¹]) := instIsScalarTowerOfCentralInvariant hcenter hinv
  constructor
  · intro h x y
    induction x using OreLocalization.ind with | _ r₁ s₁
    induction y using OreLocalization.ind with | _ r₂ s₂
    rw [oreDiv_mul_char r₁ r₂ s₁ s₂ r₁ s₂ (mul_comm_of_le_center hcenter s₂ r₁),
      smul_oreDiv_eq_of_mem_invariantSubalgebra hcenter hinv,
      Bialgebra.LeftModuleAlgebra.smul_mul_eq_sum (ℛ k h) r₁ r₂,
      ← (ℛ k h).eq, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    have hsum : ∀ (I : Finset (H × H)) (f : H × H → A),
        (∑ i ∈ I, f i) /ₒ (s₂ * s₁) = ∑ i ∈ I, f i /ₒ (s₂ * s₁) := fun I f ↦ by
      induction I using Finset.cons_induction with
      | empty => simp
      | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← add_oreDiv, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Bialgebra.actMulLinearMap_tmul, smul_oreDiv_eq_of_mem_invariantSubalgebra hcenter hinv,
      smul_oreDiv_eq_of_mem_invariantSubalgebra hcenter hinv,
      oreDiv_mul_char _ _ s₁ s₂ _ s₂ (mul_comm_of_le_center hcenter s₂ _)]
  · intro h
    rw [OreLocalization.one_def, smul_oreDiv_eq_of_mem_invariantSubalgebra hcenter hinv,
      Bialgebra.LeftModuleAlgebra.smul_one (k := k), algebra_smul_oreDiv]

end CentralInvariant

/-- `HopfAlgebra.LeftModuleStarAlgebra k H A[S⁻¹]` structure for a central, self-adjoint,
$H$-invariant Ore submonoid $S \subseteq A$. -/
theorem instLeftModuleStarAlgebraOfCentralInvariant {k H A : Type*} [CommSemiring k] [StarRing k]
    [Semiring H] [StarRing H] [HopfAlgebra k H] [StarModule k H] [TauCeti.StarCoalgebra k H]
    [Semiring A] [StarRing A] [Algebra k A] [StarModule k A] {S : Submonoid A} [OreSet S]
    [Module H A] [IsScalarTower k H A] [HopfAlgebra.LeftModuleStarAlgebra k H A]
    (hS : IsSelfAdjointSubmonoid S) (hcenter : S ≤ Submonoid.center A)
    (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A) :
    @HopfAlgebra.LeftModuleStarAlgebra k H (A[S⁻¹]) _ _ _ _ _ _ _ _
      (instStarRingOfSelfAdjoint hS) _ (instStarModuleOfSelfAdjoint hS hcenter)
      (instModuleOfCentralInvariant hcenter hinv)
      (instIsScalarTowerOfCentralInvariant hcenter hinv) := by
  let : StarRing (A[S⁻¹]) := instStarRingOfSelfAdjoint hS
  let : StarModule k (A[S⁻¹]) := instStarModuleOfSelfAdjoint hS hcenter
  let : Module H (A[S⁻¹]) := instModuleOfCentralInvariant hcenter hinv
  let : IsScalarTower k H (A[S⁻¹]) := instIsScalarTowerOfCentralInvariant hcenter hinv
  refine { toLeftModuleAlgebra := instLeftModuleAlgebraOfCentralInvariant hcenter hinv
           star_smul_eq := fun h x ↦ ?_ }
  induction x using OreLocalization.ind with | _ a s
  rw [smul_oreDiv_eq_of_mem_invariantSubalgebra hcenter hinv]
  change starOfSelfAdjoint hS ((h • a) /ₒ s) =
    star (HopfAlgebra.antipode k h) • starOfSelfAdjoint hS (a /ₒ s)
  rw [starOfSelfAdjoint_oreDiv_of_central hS hcenter,
    starOfSelfAdjoint_oreDiv_of_central hS hcenter,
    smul_oreDiv_eq_of_mem_invariantSubalgebra hcenter hinv,
    HopfAlgebra.LeftModuleStarAlgebra.star_smul_eq (k := k)]

end OreLocalization



private abbrev ParityHopf := MonoidAlgebra ℤ ℤˣ

@[instance_reducible]
private def commTrivialStarRing (B : Type*) [CommSemiring B] : StarRing B where
  star := id; star_involutive _ := rfl; star_mul := mul_comm; star_add _ _ := rfl

private lemma commTrivialStarModule (B : Type*) [CommSemiring B] [Algebra ℤ B] :
    @StarModule ℤ B _ (commTrivialStarRing B).toStar _ :=
  @StarModule.mk ℤ B _ (commTrivialStarRing B).toStar _ fun _ _ ↦ rfl

private lemma commTrivialStarCoalgebra {G : Type*} [CommGroup G] :
    @TauCeti.StarCoalgebra ℤ (MonoidAlgebra ℤ G) _ _ _
      (commTrivialStarRing _).toStarAddMonoid _ (commTrivialStarModule _) _ := by
  let _ : StarRing (MonoidAlgebra ℤ G) := commTrivialStarRing _
  have _ : StarModule ℤ (MonoidAlgebra ℤ G) := commTrivialStarModule _
  refine ⟨fun a ↦ ?_⟩
  change Coalgebra.comul (R := ℤ) a = star (Coalgebra.comul (R := ℤ) a)
  rw [← (ℛ ℤ a).eq, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (TensorProduct.star_tmul _ _).symm

section AlgHomRep

variable {G A : Type*} [Monoid G] [Semiring A] [Algebra ℤ A] (φ : G → A →ₐ[ℤ] A)
  (h1 : φ 1 = AlgHom.id ℤ A) (hm : ∀ g₁ g₂, φ (g₁ * g₂) = (φ g₁).comp (φ g₂))

@[instance_reducible]
private noncomputable def algHomRepModule : Module (MonoidAlgebra ℤ G) A :=
  Module.compHom A (MonoidAlgebra.lift ℤ (Module.End ℤ A) G
    { toFun := fun g ↦ (φ g).toLinearMap
      map_one' := LinearMap.ext fun a ↦ DFunLike.congr_fun h1 a
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun a ↦ DFunLike.congr_fun (hm g₁ g₂) a }).toRingHom

private lemma algHomRepIsScalarTower :
    @IsScalarTower ℤ (MonoidAlgebra ℤ G) A _ (algHomRepModule φ h1 hm).toSMul _ := by
  let _ := algHomRepModule φ h1 hm
  refine IsScalarTower.of_algebraMap_smul fun c a ↦ ?_
  change (MonoidAlgebra.lift ℤ (Module.End ℤ A) G _) (algebraMap ℤ _ c) a = c • a
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl

private lemma algHomRep_single_smul (g : G) (a : A) :
    @HSMul.hSMul (MonoidAlgebra ℤ G) A A (@instHSMul _ _ (algHomRepModule φ h1 hm).toSMul)
      (MonoidAlgebra.single g (1 : ℤ)) a = φ g a := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ A) G _) (MonoidAlgebra.single g (1 : ℤ)) a = φ g a
  rw [MonoidAlgebra.lift_single, one_smul]; rfl

private lemma algHomRep_leftModuleAlgebra :
    @Bialgebra.LeftModuleAlgebra ℤ (MonoidAlgebra ℤ G) A _ _ _ _ _
      (algHomRepModule φ h1 hm) (algHomRepIsScalarTower φ h1 hm) := by
  let _ := algHomRepModule φ h1 hm; have _ := algHomRepIsScalarTower φ h1 hm
  exact MonoidAlgebra.leftModuleAlgebra_of_single
    (fun g a b ↦ by
      rw [algHomRep_single_smul, algHomRep_single_smul, algHomRep_single_smul, map_mul])
    (fun g ↦ by rw [algHomRep_single_smul, map_one])

end AlgHomRep

private noncomputable def parityPolyAlgHom (g : ℤˣ) : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ :=
  Polynomial.aeval ((g : ℤ) • (Polynomial.X : Polynomial ℤ))

private lemma parityPoly_one : parityPolyAlgHom 1 = AlgHom.id ℤ (Polynomial ℤ) :=
  Polynomial.algHom_ext (by simp [parityPolyAlgHom])

private lemma parityPoly_mul (g₁ g₂ : ℤˣ) :
    parityPolyAlgHom (g₁ * g₂) = (parityPolyAlgHom g₁).comp (parityPolyAlgHom g₂) :=
  Polynomial.algHom_ext <| by simp [parityPolyAlgHom]; ring

private noncomputable abbrev parityMod : Module ParityHopf (Polynomial ℤ) :=
  algHomRepModule parityPolyAlgHom parityPoly_one parityPoly_mul

private lemma parityTower : @IsScalarTower ℤ ParityHopf (Polynomial ℤ) _ parityMod.toSMul _ :=
  algHomRepIsScalarTower parityPolyAlgHom parityPoly_one parityPoly_mul

private lemma parityLMA :
    @Bialgebra.LeftModuleAlgebra ℤ ParityHopf (Polynomial ℤ) _ _ _ _ _ parityMod parityTower :=
  algHomRep_leftModuleAlgebra parityPolyAlgHom parityPoly_one parityPoly_mul

private lemma leftModuleStarAlgebra_parityPoly :
    @HopfAlgebra.LeftModuleStarAlgebra ℤ ParityHopf (Polynomial ℤ) _ _ _
      (commTrivialStarRing _) _ (commTrivialStarModule _) commTrivialStarCoalgebra _
      (commTrivialStarRing _) _ (commTrivialStarModule _)
      parityMod parityTower := by
  let _ : StarRing ParityHopf := commTrivialStarRing _
  let _ : StarRing (Polynomial ℤ) := commTrivialStarRing _
  have _ : StarModule ℤ ParityHopf := commTrivialStarModule _
  have _ : StarModule ℤ (Polynomial ℤ) := commTrivialStarModule _
  let _ := parityMod; have _ := parityTower; have _ := commTrivialStarCoalgebra (G := ℤˣ)
  refine { toLeftModuleAlgebra := parityLMA, star_smul_eq := fun h p ↦ ?_ }
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [add_smul, star_add, map_add, star_add, add_smul, ih₁, ih₂]
  | single g c =>
    have hc : HopfAlgebra.antipode ℤ c = c := by
      rw [← mul_one c, ← smul_eq_mul, map_smul, HopfAlgebra.antipode_one, smul_eq_mul]
    have hginv : g⁻¹ = g := by rcases Int.units_eq_one_or g with rfl | rfl <;> rfl
    change MonoidAlgebra.single g c • p = HopfAlgebra.antipode ℤ (MonoidAlgebra.single g c) • p
    rw [MonoidAlgebra.antipode_single, hginv, hc]

/-- Positive non-vacuity witness for `Bialgebra.LeftModuleAlgebra` on $\mathbb{Z}[X]$ over
$\mathbb{Z}[\mathbb{Z}^\times]$. -/
theorem Bialgebra.exists_leftModuleAlgebra :
    ∃ (k H A : Type) (_ : CommRing k) (_ : Ring H) (_ : Bialgebra k H) (_ : Ring A)
      (_ : Nontrivial A) (_ : Algebra k A) (_ : Module H A) (_ : IsScalarTower k H A),
      Bialgebra.LeftModuleAlgebra k H A :=
  ⟨ℤ, ParityHopf, Polynomial ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, parityMod, parityTower, parityLMA⟩

/-- Negative non-tautology witness for `Bialgebra.LeftModuleAlgebra`: the sign representation of
$\mathbb{Z}[\mathbb{Z}^\times]$ on $\mathbb{Z}$ fails $h \cdot 1 = \varepsilon(h) \cdot 1$. -/
theorem Bialgebra.exists_not_leftModuleAlgebra :
    ∃ (k H A : Type) (_ : CommRing k) (_ : Ring H) (_ : Bialgebra k H) (_ : Ring A)
      (_ : Nontrivial A) (_ : Algebra k A) (_ : Module H A) (_ : IsScalarTower k H A),
      ¬ Bialgebra.LeftModuleAlgebra k H A := by
  let signRep : ParityHopf →ₐ[ℤ] Module.End ℤ ℤ :=
    MonoidAlgebra.lift ℤ (Module.End ℤ ℤ) ℤˣ
      { toFun := fun g ↦ (g : ℤ) • LinearMap.id
        map_one' := by simp; rfl
        map_mul' := fun _ _ ↦ by ext; simp }
  let m : Module ParityHopf ℤ := Module.compHom ℤ signRep.toRingHom
  have ht : @IsScalarTower ℤ ParityHopf ℤ _ m.toSMul _ := by
    let _ := m
    refine IsScalarTower.of_algebraMap_smul fun c x ↦ ?_
    change signRep (algebraMap ℤ ParityHopf c) x = c • x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl
  refine ⟨ℤ, ParityHopf, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, m, ht, fun hLMA ↦ ?_⟩
  let _ := m
  let u := MonoidAlgebra.single (-1 : ℤˣ) (1 : ℤ)
  have h1 := hLMA.smul_one_eq u
  have hlhs : u • (1 : ℤ) = -1 := by
    change signRep u 1 = -1; rw [MonoidAlgebra.lift_single]; rfl
  have hrhs : Coalgebra.counit (R := ℤ) u • (1 : ℤ) = 1 := by simp [u]
  rw [hlhs, hrhs] at h1; omega

/-- Positive non-vacuity witness for `HopfAlgebra.LeftModuleStarAlgebra` on $\mathbb{Z}[X]$ over
$\mathbb{Z}[\mathbb{Z}^\times]$. -/
theorem HopfAlgebra.exists_leftModuleStarAlgebra :
    ∃ (k H A : Type) (_ : CommRing k) (_ : StarRing k) (_ : Ring H) (_ : StarRing H)
      (_ : HopfAlgebra k H) (_ : StarModule k H) (_ : TauCeti.StarCoalgebra k H) (_ : Ring A)
      (_ : Nontrivial A) (_ : StarRing A) (_ : Algebra k A) (_ : StarModule k A)
      (_ : Module H A) (_ : IsScalarTower k H A), HopfAlgebra.LeftModuleStarAlgebra k H A :=
  ⟨ℤ, ParityHopf, Polynomial ℤ, inferInstance, inferInstance, inferInstance,
    commTrivialStarRing _, inferInstance, commTrivialStarModule _, commTrivialStarCoalgebra,
    inferInstance, inferInstance, commTrivialStarRing _, inferInstance, commTrivialStarModule _,
    parityMod, parityTower, leftModuleStarAlgebra_parityPoly⟩

/-- Negative non-tautology witness for `HopfAlgebra.LeftModuleStarAlgebra`: polynomial shift by
$\mathbb{Z}[\mathbb{Z}]$ on $\mathbb{Z}[X]$ with trivial $*$-involutions is a left module algebra
violating $(h \cdot X)^* = (S(h))^* \cdot X^*$. -/
theorem HopfAlgebra.exists_not_leftModuleStarAlgebra :
    ∃ (k H A : Type) (_ : CommRing k) (_ : StarRing k) (_ : Ring H) (_ : StarRing H)
      (_ : HopfAlgebra k H) (_ : StarModule k H) (_ : TauCeti.StarCoalgebra k H) (_ : Ring A)
      (_ : Nontrivial A) (_ : StarRing A) (_ : Algebra k A) (_ : StarModule k A)
      (_ : Module H A) (_ : IsScalarTower k H A) (_ : Bialgebra.LeftModuleAlgebra k H A),
      ¬ HopfAlgebra.LeftModuleStarAlgebra k H A := by
  let shiftAlgHom (g : Multiplicative ℤ) : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ :=
    Polynomial.aeval (Polynomial.X + Polynomial.C (Multiplicative.toAdd g))
  have hs1 : shiftAlgHom 1 = AlgHom.id ℤ (Polynomial ℤ) :=
    Polynomial.algHom_ext (by simp [shiftAlgHom])
  have hsm : ∀ g₁ g₂, shiftAlgHom (g₁ * g₂) = (shiftAlgHom g₁).comp (shiftAlgHom g₂) :=
    fun _ _ ↦ Polynomial.algHom_ext (by simp [shiftAlgHom, add_assoc])
  let m := algHomRepModule shiftAlgHom hs1 hsm
  have ht := algHomRepIsScalarTower shiftAlgHom hs1 hsm
  refine ⟨ℤ, MonoidAlgebra ℤ (Multiplicative ℤ), Polynomial ℤ, inferInstance, inferInstance,
    inferInstance, commTrivialStarRing _, inferInstance, commTrivialStarModule _,
    commTrivialStarCoalgebra, inferInstance, inferInstance, commTrivialStarRing _, inferInstance,
    commTrivialStarModule _, m, ht, algHomRep_leftModuleAlgebra shiftAlgHom hs1 hsm, fun hStar ↦ ?_⟩
  let _ := m
  let _ : StarRing (MonoidAlgebra ℤ (Multiplicative ℤ)) := commTrivialStarRing _
  let _ : StarRing (Polynomial ℤ) := commTrivialStarRing _
  let g₁ := Multiplicative.ofAdd (1 : ℤ)
  have heq := hStar.star_smul_eq (MonoidAlgebra.single g₁ (1 : ℤ)) Polynomial.X
  change MonoidAlgebra.single g₁ (1 : ℤ) • (Polynomial.X : Polynomial ℤ) =
    HopfAlgebra.antipode ℤ (MonoidAlgebra.single g₁ (1 : ℤ)) • (Polynomial.X : Polynomial ℤ) at heq
  rw [MonoidAlgebra.antipode_single, ← ofAdd_neg, HopfAlgebra.antipode_one,
    algHomRep_single_smul, algHomRep_single_smul] at heq
  have hc0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) heq
  simp [shiftAlgHom, g₁] at hc0

/-- Concrete localized witness: $\mathbb{Z}[X][(X^2)^{-1}]$ is a nontrivial localized algebra at the
central, self-adjoint, $\mathbb{Z}[\mathbb{Z}^\times]$-invariant submonoid of powers of the non-unit
$X^2$, carrying `HopfAlgebra.LeftModuleStarAlgebra` via
`instLeftModuleStarAlgebraOfCentralInvariant`. -/
theorem OreLocalization.exists_localized_leftModuleStarAlgebra :
    ∃ (k H A : Type) (_ : CommRing k) (_ : StarRing k) (_ : Ring H) (_ : StarRing H)
      (_ : HopfAlgebra k H) (_ : StarModule k H) (_ : TauCeti.StarCoalgebra k H)
      (_ : Ring A) (_ : StarRing A) (_ : Algebra k A) (_ : StarModule k A)
      (_ : Module H A) (_ : IsScalarTower k H A) (_ : HopfAlgebra.LeftModuleStarAlgebra k H A)
      (S : Submonoid A) (_ : OreSet S) (hS : IsSelfAdjointSubmonoid S)
      (hcenter : S ≤ Submonoid.center A)
      (hinv : ∀ s : S, (s : A) ∈ Bialgebra.invariantSubalgebra k H A),
      (∃ s : S, ¬ IsUnit (s : A)) ∧ Nontrivial (A[S⁻¹]) ∧
        @HopfAlgebra.LeftModuleStarAlgebra k H (A[S⁻¹]) _ _ _ _ _ _ _ _
          (instStarRingOfSelfAdjoint hS) _ (instStarModuleOfSelfAdjoint hS hcenter)
          (instModuleOfCentralInvariant hcenter hinv)
          (instIsScalarTowerOfCentralInvariant hcenter hinv) := by
  let _ : StarRing (Polynomial ℤ) := commTrivialStarRing _
  let _ : StarRing ParityHopf := commTrivialStarRing _
  have _ : StarModule ℤ (Polynomial ℤ) := commTrivialStarModule _
  have _ : StarModule ℤ ParityHopf := commTrivialStarModule _
  have _ : TauCeti.StarCoalgebra ℤ ParityHopf := commTrivialStarCoalgebra
  let _ := parityMod; have _ := parityTower; have _ := leftModuleStarAlgebra_parityPoly
  let S : Submonoid (Polynomial ℤ) := Submonoid.powers ((Polynomial.X : Polynomial ℤ) ^ 2)
  have hreg : IsRegular ((Polynomial.X : Polynomial ℤ) ^ 2) :=
    isRegular_iff_ne_zero.mpr (pow_ne_zero 2 Polynomial.X_ne_zero)
  have hqc : IsQuasicommutingVia id ((Polynomial.X : Polynomial ℤ) ^ 2) := fun a ↦ mul_comm _ a
  let _ : OreSet S := oreSetPowersOfQuasicommuting hqc hreg.right
  have hS : IsSelfAdjointSubmonoid S := IsSelfAdjointSubmonoid.powers rfl
  have hcenter : S ≤ Submonoid.center _ := fun _ _ ↦ Submonoid.mem_center_iff.mpr (mul_comm · _)
  have hX2_inv : ((Polynomial.X : Polynomial ℤ) ^ 2) ∈
      Bialgebra.invariantSubalgebra ℤ ParityHopf _ := by
    rw [Bialgebra.mem_invariantSubalgebra_iff]
    intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [add_smul, map_add, add_smul, ih₁, ih₂]
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℤ) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      rw [hsc, smul_assoc, algHomRep_single_smul, map_smul, MonoidAlgebra.counit_single,
        Bialgebra.counit_one, smul_eq_mul, mul_one]
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp [parityPolyAlgHom]
  have hinv : ∀ s : S, (s : Polynomial ℤ) ∈ Bialgebra.invariantSubalgebra ℤ ParityHopf _ :=
    fun ⟨_, n, hn⟩ ↦ hn ▸ Subalgebra.pow_mem _ hX2_inv n
  have hnonunit : ∃ s : S, ¬ IsUnit (s : Polynomial ℤ) := by
    refine ⟨⟨(Polynomial.X : Polynomial ℤ) ^ 2, Submonoid.mem_powers _⟩, fun hu ↦ ?_⟩
    have h0 := hu.map (Polynomial.evalRingHom (0 : ℤ)); simp at h0
  have hnt := (numeratorRingHom_injective_of_quasicommuting hqc hreg).nontrivial
  exact ⟨ℤ, ParityHopf, Polynomial ℤ, inferInstance, inferInstance, inferInstance,
    commTrivialStarRing _, inferInstance, commTrivialStarModule _, commTrivialStarCoalgebra,
    inferInstance, commTrivialStarRing _, inferInstance, commTrivialStarModule _, parityMod,
    parityTower, leftModuleStarAlgebra_parityPoly, S, inferInstance, hS, hcenter, hinv, hnonunit,
    hnt, instLeftModuleStarAlgebraOfCentralInvariant hS hcenter hinv⟩

