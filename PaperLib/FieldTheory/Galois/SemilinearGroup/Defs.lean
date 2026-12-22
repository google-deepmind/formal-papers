/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# One-Dimensional General Semilinear Groups

This module defines the $1$-dimensional general semilinear group
$\Gamma(R) \le (R \simeq_{\mathbb{Z}} R)$ of a ring $R$ as the range of the canonical
semidirect-product representation
$R^\times \rtimes \mathrm{RingAut}(R) \to (R \simeq_{\mathbb{Z}} R)$ sending $(a, \sigma)$ to the
$\mathbb{Z}$-linear automorphism $x \mapsto a \cdot \sigma(x)$, together with its Singer
multiplication subgroup $\Gamma_0(R)$, its ring-automorphism subgroup $\Gamma_{\mathrm{Gal}}(R)$,
and the Galois projection $\pi_R : \Gamma(R) \to \mathrm{RingAut}(R)$ with normal kernel
$\Gamma_0(R)$. Over rings without zero divisors, $\Gamma_0(R)$ acts regularly on nonzero elements;
over finite division rings and finite fields of prime characteristic $p$, we establish the exact
cardinality formulas $|\Gamma(F)| = (|F| - 1) |\mathrm{RingAut}(F)|$ and
$|\Gamma(F)| = (p^n - 1) n$ for $n = \dim_{\mathbb{F}_p}(F)$, complemented by concrete witnesses on
$\mathbb{Z}/3\mathbb{Z}$ and $\mathrm{GF}(4)$. All results are proved unconditionally under
standard Lean axioms.

## Main declarations

- `PaperLib.SemilinearGroup.ringAutToMulAut`: canonical homomorphism
  $\mathrm{RingAut}(R) \to* \mathrm{MulAut}(R^\times)$.
- `PaperLib.SemilinearGroup.semilinearAddAut`: additive automorphism $x \mapsto a \cdot \sigma(x)$
  in $R \simeq_{\mathbb{Z}} R$.
- `PaperLib.SemilinearGroup.semilinearHom`, `PaperLib.SemilinearGroup.semilinearHom_injective`:
  faithful semidirect-product representation
  $R^\times \rtimes \mathrm{RingAut}(R) \to* (R \simeq_{\mathbb{Z}} R)$.
- `PaperLib.SemilinearGroup.semilinearGroup`,
  `PaperLib.SemilinearGroup.instFiniteSemilinearGroup`,
  `PaperLib.SemilinearGroup.semilinearEquivSemidirect`: the $1$-dimensional general semilinear
  subgroup $\Gamma(R) \le (R \simeq_{\mathbb{Z}} R)$, its finiteness over finite rings, and
  isomorphism $(R^\times \rtimes \mathrm{RingAut}(R)) \simeq* \Gamma(R)$.
- `PaperLib.SemilinearGroup.semilinearMulHom`, `PaperLib.SemilinearGroup.semilinearMulSubgroup`,
  `PaperLib.SemilinearGroup.instFiniteSemilinearMulSubgroup`,
  `PaperLib.SemilinearGroup.mulSubgroupInSemilinear`: the Singer multiplication homomorphism and
  subgroup $\Gamma_0(R)$ in $R \simeq_{\mathbb{Z}} R$ and inside $\Gamma(R)$.
- `PaperLib.SemilinearGroup.semilinearGalHom`, `PaperLib.SemilinearGroup.semilinearGalSubgroup`,
  `PaperLib.SemilinearGroup.instFiniteSemilinearGalSubgroup`: the ring-automorphism homomorphism and
  subgroup $\Gamma_{\mathrm{Gal}}(R) \le \Gamma(R)$.
- `PaperLib.SemilinearGroup.stabilizerSubgroup`, `PaperLib.SemilinearGroup.stabilizerSubgroup_le`:
  point-stabilizer subgroup $\{g \in G \mid g(v) = v\} \le G$ in $V \simeq_{\mathbb{Z}} V$.
- `PaperLib.SemilinearGroup.semilinearProjRingAut`,
  `PaperLib.SemilinearGroup.semilinearProjRingAut_surjective`,
  `PaperLib.SemilinearGroup.ker_semilinearProjRingAut`,
  `PaperLib.SemilinearGroup.normal_mulSubgroupInSemilinear`: surjective projection
  $\Gamma(R) \to* \mathrm{RingAut}(R)$ and normality of its kernel $\Gamma_0(R)$ in $\Gamma(R)$.
- `PaperLib.SemilinearGroup.apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroup`: regular action
  of $\Gamma_0(R)$ on nonzero elements when $R$ has no zero divisors.
- `PaperLib.SemilinearGroup.ringAutEquivGalZMod`, `PaperLib.SemilinearGroup.card_ringAut`,
  `PaperLib.SemilinearGroup.card_semilinearGroup_eq_mul`,
  `PaperLib.SemilinearGroup.card_semilinearGroup`: identification
  $\mathrm{RingAut}(F) \simeq* \mathrm{Gal}(F / \mathbb{F}_p)$ and cardinality formulas for
  $\mathrm{RingAut}(F)$ and $\Gamma(F)$.
- `PaperLib.SemilinearGroup.semilinearMulSubgroup_eq_semilinearGroup_zmod_three`,
  `PaperLib.SemilinearGroup.semilinearMulSubgroup_lt_semilinearGroup_galoisField_two_two`:
  nontrivial equality and strict-inclusion witnesses on $\mathbb{Z}/3\mathbb{Z}$ and
  $\mathrm{GF}(4)$.

## References

* [B. Huppert, *Endliche Gruppen I*][huppert_1967_endliche_gruppen_i] (1967), Springer,
  doi:10.1007/978-3-642-64981-3.
* [J. D. Dixon and B. Mortimer, *Permutation Groups*][dixon_mortimer_1996_permutation_groups]
  (1996), Graduate Texts in Mathematics, Springer, doi:10.1007/978-1-4612-0731-3.

## Tags

semilinear group, semidirect product, Singer cycle, Galois group, finite field
-/

public section

namespace PaperLib.SemilinearGroup

section StabilizerSubgroup

variable {V : Type*} [AddCommGroup V]

/-- For a subgroup $G \le (V \simeq_{\mathbb{Z}} V)$ and $v \in V$, the point-stabilizer subgroup
$\{g \in G \mid g(v) = v\} \le (V \simeq_{\mathbb{Z}} V)$. -/
def stabilizerSubgroup (G : Subgroup (V ≃ₗ[ℤ] V)) (v : V) : Subgroup (V ≃ₗ[ℤ] V) where
  carrier := {g | g ∈ G ∧ g v = v}
  mul_mem' {g h} hg hh := ⟨G.mul_mem hg.1 hh.1, by simp [hg.2, hh.2]⟩
  one_mem' := ⟨G.one_mem, rfl⟩
  inv_mem' {g} hg := ⟨G.inv_mem hg.1, by
    change g.symm v = v
    simpa using congrArg g.symm hg.2.symm⟩

/-- Definitional carrier of `PaperLib.SemilinearGroup.stabilizerSubgroup`. -/
lemma stabilizerSubgroup_def (G : Subgroup (V ≃ₗ[ℤ] V)) (v : V) :
    (stabilizerSubgroup G v : Set (V ≃ₗ[ℤ] V)) = {g | g ∈ G ∧ g v = v} := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.stabilizerSubgroup` $G\ v$ holds if and only if
$g \in G$ and $g(v) = v$. -/
@[grind =] theorem mem_stabilizerSubgroup_iff {G : Subgroup (V ≃ₗ[ℤ] V)} {v : V}
    {g : V ≃ₗ[ℤ] V} :
    g ∈ stabilizerSubgroup G v ↔ g ∈ G ∧ g v = v :=
  Iff.rfl

/-- For any subgroup $G \le (V \simeq_{\mathbb{Z}} V)$ and $v \in V$, the point-stabilizer subgroup
`PaperLib.SemilinearGroup.stabilizerSubgroup` $G\ v$ is contained in $G$. -/
theorem stabilizerSubgroup_le (G : Subgroup (V ≃ₗ[ℤ] V)) (v : V) :
    stabilizerSubgroup G v ≤ G :=
  fun _ h ↦ h.1

end StabilizerSubgroup

section Ring

variable {R : Type*} [Ring R]

variable (R) in
/-- The canonical group homomorphism $\mathrm{RingAut}(R) \to* \mathrm{MulAut}(R^\times)$ induced by
restricting each ring automorphism of $R$ to its group of units $R^\times$. -/
def ringAutToMulAut : RingAut R →* MulAut Rˣ where
  toFun σ := Units.mapEquiv σ.toMulEquiv
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.ringAutToMulAut`. -/
lemma ringAutToMulAut_def (σ : RingAut R) :
    ringAutToMulAut R σ = Units.mapEquiv σ.toMulEquiv := by
  rfl

/-- Coercing `PaperLib.SemilinearGroup.ringAutToMulAut` at $\sigma$ applied to a unit
$a \in R^\times$ into $R$ yields $\sigma(a)$. -/
@[simp, grind =] theorem coe_ringAutToMulAut_apply (σ : RingAut R) (a : Rˣ) :
    ((ringAutToMulAut R σ a : Rˣ) : R) = σ a := by
  rfl

/-- Coercing the inverse of `PaperLib.SemilinearGroup.ringAutToMulAut` at $\sigma$ applied to
$a \in R^\times$ into $R$ yields $\sigma^{-1}(a)$. -/
@[simp, grind =] theorem coe_ringAutToMulAut_symm_apply (σ : RingAut R) (a : Rˣ) :
    (((ringAutToMulAut R σ).symm a : Rˣ) : R) = σ.symm a := by
  rfl

/-- For $a \in R^\times$ and $\sigma \in \mathrm{RingAut}(R)$, the $\mathbb{Z}$-linear automorphism
$x \mapsto a \cdot \sigma(x)$ of $R$, with explicit inverse
$y \mapsto \sigma^{-1}(a^{-1} \cdot y)$. -/
def semilinearAddAut (a : Rˣ) (σ : RingAut R) : R ≃ₗ[ℤ] R where
  toFun x := (a : R) * σ x
  invFun y := σ.symm ((a⁻¹ : Rˣ) * y)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp [mul_add]
  map_smul' n x := by rw [RingHom.id_apply, map_zsmul, mul_smul_comm]

/-- Definitional underlying function of `PaperLib.SemilinearGroup.semilinearAddAut`. -/
lemma semilinearAddAut_def (a : Rˣ) (σ : RingAut R) :
    (semilinearAddAut a σ : R → R) = fun x ↦ (a : R) * σ x := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.semilinearAddAut` at $(a, \sigma)$ on $x \in R$ yields
$a \cdot \sigma(x)$. -/
@[simp, grind =] theorem semilinearAddAut_apply (a : Rˣ) (σ : RingAut R) (x : R) :
    semilinearAddAut a σ x = (a : R) * σ x := by
  rfl

/-- Evaluating the inverse of `PaperLib.SemilinearGroup.semilinearAddAut` at $(a, \sigma)$ on
$y \in R$ yields $\sigma^{-1}(a^{-1} \cdot y)$. -/
@[simp, grind =] theorem semilinearAddAut_symm_apply (a : Rˣ) (σ : RingAut R) (y : R) :
    (semilinearAddAut a σ).symm y = σ.symm ((a⁻¹ : Rˣ) * y) := by
  rfl

/-- Applying `PaperLib.SemilinearGroup.semilinearAddAut` to $(1, 1)$ gives the identity
automorphism. -/
@[simp, grind =] theorem semilinearAddAut_one_one :
    semilinearAddAut (1 : Rˣ) (1 : RingAut R) = 1 := by
  ext x
  simp

/-- Semidirect multiplication law for `PaperLib.SemilinearGroup.semilinearAddAut`: composing
$(a, \sigma)$ with $(b, \tau)$ yields $(a \cdot \sigma(b), \sigma \tau)$. -/
theorem semilinearAddAut_mul (a b : Rˣ) (σ τ : RingAut R) :
    semilinearAddAut a σ * semilinearAddAut b τ =
      semilinearAddAut (a * ringAutToMulAut R σ b) (σ * τ) := by
  ext x
  simp [mul_assoc]

/-- Inversion law for `PaperLib.SemilinearGroup.semilinearAddAut`: the inverse of $(a, \sigma)$ is
$(\sigma^{-1}(a^{-1}), \sigma^{-1})$. -/
theorem semilinearAddAut_inv (a : Rˣ) (σ : RingAut R) :
    (semilinearAddAut a σ)⁻¹ = semilinearAddAut (ringAutToMulAut R σ⁻¹ a⁻¹) σ⁻¹ := by
  refine mul_eq_one_iff_inv_eq.mp ?_
  rw [semilinearAddAut_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    MulAut.one_apply, mul_inv_cancel, semilinearAddAut_one_one]

variable (R) in
/-- The canonical group homomorphism from the semidirect product
$R^\times \rtimes \mathrm{RingAut}(R)$ to $R \simeq_{\mathbb{Z}} R$ sending $(a, \sigma)$ to
`PaperLib.SemilinearGroup.semilinearAddAut` $a\ \sigma$. -/
def semilinearHom : Rˣ ⋊[ringAutToMulAut R] RingAut R →* (R ≃ₗ[ℤ] R) where
  toFun g := semilinearAddAut g.left g.right
  map_one' := semilinearAddAut_one_one
  map_mul' g₁ g₂ := (semilinearAddAut_mul g₁.left g₂.left g₁.right g₂.right).symm

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearHom`. -/
lemma semilinearHom_def (g : Rˣ ⋊[ringAutToMulAut R] RingAut R) :
    semilinearHom R g = semilinearAddAut g.left g.right := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.semilinearHom` at $g = (a, \sigma)$ on $x \in R$ yields
$a \cdot \sigma(x)$. -/
@[simp, grind =] theorem semilinearHom_apply (g : Rˣ ⋊[ringAutToMulAut R] RingAut R) (x : R) :
    semilinearHom R g x = (g.left : R) * g.right x := by
  rfl

variable (R) in
/-- For every ring $R$, the semilinear representation `PaperLib.SemilinearGroup.semilinearHom` is
injective. -/
theorem semilinearHom_injective : Function.Injective (semilinearHom R) := by
  intro g₁ g₂ h
  have h1 : (g₁.left : R) = (g₂.left : R) := by
    simpa using DFunLike.congr_fun h 1
  have hleft : g₁.left = g₂.left := Units.ext h1
  have hright : g₁.right = g₂.right := by
    ext x
    have hx := DFunLike.congr_fun h x
    simp only [semilinearHom_apply, hleft] at hx
    simpa [← mul_assoc] using congrArg ((g₂.left⁻¹ : Rˣ) * · : R → R) hx
  exact SemidirectProduct.ext hleft hright

variable (R) in
/-- The $1$-dimensional general semilinear group $\Gamma(R) \le (R \simeq_{\mathbb{Z}} R)$ of a ring
$R$, defined as the range of `PaperLib.SemilinearGroup.semilinearHom`. -/
def semilinearGroup : Subgroup (R ≃ₗ[ℤ] R) :=
  (semilinearHom R).range

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearGroup`. -/
lemma semilinearGroup_def :
    semilinearGroup R = (semilinearHom R).range := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.semilinearGroup` $R$ holds if and only if $g$ lies in
the range of `PaperLib.SemilinearGroup.semilinearHom` $R$. -/
@[grind =] theorem mem_semilinearGroup_iff {g : R ≃ₗ[ℤ] R} :
    g ∈ semilinearGroup R ↔ ∃ x : Rˣ ⋊[ringAutToMulAut R] RingAut R, semilinearHom R x = g :=
  Iff.rfl

/-- Every semilinear automorphism `PaperLib.SemilinearGroup.semilinearAddAut` $a\ \sigma$ belongs to
`PaperLib.SemilinearGroup.semilinearGroup` $R$. -/
theorem semilinearAddAut_mem_semilinearGroup (a : Rˣ) (σ : RingAut R) :
    semilinearAddAut a σ ∈ semilinearGroup R :=
  ⟨⟨a, σ⟩, rfl⟩

/-- Over any finite ring $R$, the $1$-dimensional general semilinear group
`PaperLib.SemilinearGroup.semilinearGroup` $R$ is finite. -/
instance instFiniteSemilinearGroup [Finite R] : Finite (semilinearGroup R) :=
  have : Finite (R ≃ₗ[ℤ] R) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Subtype.finite

variable (R) in
/-- The left-multiplication group homomorphism $R^\times \to* (R \simeq_{\mathbb{Z}} R)$ sending a
unit $a \in R^\times$ to $x \mapsto a \cdot x$. -/
def semilinearMulHom : Rˣ →* (R ≃ₗ[ℤ] R) where
  toFun a := semilinearAddAut a 1
  map_one' := semilinearAddAut_one_one
  map_mul' a b := by
    rw [semilinearAddAut_mul, map_one, MulAut.one_apply, mul_one]

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearMulHom`. -/
lemma semilinearMulHom_def (a : Rˣ) :
    semilinearMulHom R a = semilinearAddAut a 1 := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.semilinearMulHom` at a unit $a \in R^\times$ on $x \in R$
yields $a \cdot x$. -/
@[simp, grind =] theorem semilinearMulHom_apply (a : Rˣ) (x : R) :
    semilinearMulHom R a x = (a : R) * x := by
  rfl

/-- The left-multiplication homomorphism `PaperLib.SemilinearGroup.semilinearMulHom` is injective
over any ring $R$. -/
theorem semilinearMulHom_injective : Function.Injective (semilinearMulHom R) := by
  intro a b h
  exact Units.ext (by simpa using DFunLike.congr_fun h 1)

variable (R) in
/-- The Singer multiplication subgroup $\Gamma_0(R) \le (R \simeq_{\mathbb{Z}} R)$, defined as the
range of `PaperLib.SemilinearGroup.semilinearMulHom`. -/
def semilinearMulSubgroup : Subgroup (R ≃ₗ[ℤ] R) :=
  (semilinearMulHom R).range

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearMulSubgroup`. -/
lemma semilinearMulSubgroup_def :
    semilinearMulSubgroup R = (semilinearMulHom R).range := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.semilinearMulSubgroup` $R$ holds if and only if $g$ is
left multiplication by some unit $a \in R^\times$. -/
@[grind =] theorem mem_semilinearMulSubgroup_iff {g : R ≃ₗ[ℤ] R} :
    g ∈ semilinearMulSubgroup R ↔ ∃ a : Rˣ, semilinearMulHom R a = g :=
  Iff.rfl

/-- Every left-multiplication automorphism `PaperLib.SemilinearGroup.semilinearMulHom` $R\ a$
belongs to `PaperLib.SemilinearGroup.semilinearMulSubgroup` $R$. -/
theorem semilinearMulHom_mem_semilinearMulSubgroup (a : Rˣ) :
    semilinearMulHom R a ∈ semilinearMulSubgroup R :=
  ⟨a, rfl⟩

/-- The Singer multiplication subgroup $\Gamma_0(R)$ is contained in the semilinear group
$\Gamma(R)$. -/
theorem semilinearMulSubgroup_le_semilinearGroup :
    semilinearMulSubgroup R ≤ semilinearGroup R := by
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a, 1⟩, rfl⟩

/-- Over any finite ring $R$, the Singer multiplication subgroup
`PaperLib.SemilinearGroup.semilinearMulSubgroup` $R$ is finite. -/
instance instFiniteSemilinearMulSubgroup [Finite R] : Finite (semilinearMulSubgroup R) :=
  have : Finite (R ≃ₗ[ℤ] R) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Subtype.finite

variable (R) in
/-- The canonical embedding $\mathrm{RingAut}(R) \to* (R \simeq_{\mathbb{Z}} R)$ sending a ring
automorphism $\sigma$ to `PaperLib.SemilinearGroup.semilinearAddAut` $1\ \sigma$. -/
def semilinearGalHom : RingAut R →* (R ≃ₗ[ℤ] R) where
  toFun σ := semilinearAddAut 1 σ
  map_one' := semilinearAddAut_one_one
  map_mul' σ τ := by
    rw [semilinearAddAut_mul, map_one, mul_one]

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearGalHom`. -/
lemma semilinearGalHom_def (σ : RingAut R) :
    semilinearGalHom R σ = semilinearAddAut 1 σ := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.semilinearGalHom` at $\sigma \in \mathrm{RingAut}(R)$ on
$x \in R$ yields $\sigma(x)$. -/
@[simp, grind =] theorem semilinearGalHom_apply (σ : RingAut R) (x : R) :
    semilinearGalHom R σ x = σ x := by
  simp [semilinearGalHom_def]

/-- The ring-automorphism embedding `PaperLib.SemilinearGroup.semilinearGalHom` is injective over
any ring $R$. -/
theorem semilinearGalHom_injective : Function.Injective (semilinearGalHom R) := by
  intro σ τ h
  ext x
  simpa using DFunLike.congr_fun h x

variable (R) in
/-- The Galois (ring-automorphism) subgroup
$\Gamma_{\mathrm{Gal}}(R) \le (R \simeq_{\mathbb{Z}} R)$, defined as the range of
`PaperLib.SemilinearGroup.semilinearGalHom`. -/
def semilinearGalSubgroup : Subgroup (R ≃ₗ[ℤ] R) :=
  (semilinearGalHom R).range

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearGalSubgroup`. -/
lemma semilinearGalSubgroup_def :
    semilinearGalSubgroup R = (semilinearGalHom R).range := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.semilinearGalSubgroup` $R$ holds if and only if $g$ is
induced by some ring automorphism $\sigma \in \mathrm{RingAut}(R)$. -/
@[grind =] theorem mem_semilinearGalSubgroup_iff {g : R ≃ₗ[ℤ] R} :
    g ∈ semilinearGalSubgroup R ↔ ∃ σ : RingAut R, semilinearGalHom R σ = g :=
  Iff.rfl

/-- The Galois subgroup $\Gamma_{\mathrm{Gal}}(R)$ is contained in the semilinear group
$\Gamma(R)$. -/
theorem semilinearGalSubgroup_le_semilinearGroup :
    semilinearGalSubgroup R ≤ semilinearGroup R := by
  rintro _ ⟨σ, rfl⟩
  exact ⟨⟨1, σ⟩, rfl⟩

/-- Over any finite ring $R$, the Galois subgroup `PaperLib.SemilinearGroup.semilinearGalSubgroup`
$R$ is finite. -/
instance instFiniteSemilinearGalSubgroup [Finite R] : Finite (semilinearGalSubgroup R) :=
  have : Finite (R ≃ₗ[ℤ] R) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Subtype.finite

variable (R) in
/-- The canonical group isomorphism $(R^\times \rtimes \mathrm{RingAut}(R)) \simeq* \Gamma(R)$
induced by `PaperLib.SemilinearGroup.semilinearHom`. -/
noncomputable def semilinearEquivSemidirect :
    (Rˣ ⋊[ringAutToMulAut R] RingAut R) ≃* semilinearGroup R :=
  (MonoidHom.ofInjective (semilinearHom_injective R)).trans
    (MulEquiv.subgroupCongr (semilinearGroup_def R).symm)

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearEquivSemidirect`. -/
lemma semilinearEquivSemidirect_def :
    semilinearEquivSemidirect R =
      (MonoidHom.ofInjective (semilinearHom_injective R)).trans
        (MulEquiv.subgroupCongr (semilinearGroup_def R).symm) := by
  rfl

/-- Coercing `PaperLib.SemilinearGroup.semilinearEquivSemidirect` $R\ g$ to
$R \simeq_{\mathbb{Z}} R$ yields `PaperLib.SemilinearGroup.semilinearHom` $R\ g$. -/
@[simp, grind =] theorem coe_semilinearEquivSemidirect_apply
    (g : Rˣ ⋊[ringAutToMulAut R] RingAut R) :
    (semilinearEquivSemidirect R g : R ≃ₗ[ℤ] R) = semilinearHom R g := by
  rfl

variable (R) in
/-- The canonical Galois projection $\pi_R : \Gamma(R) \to* \mathrm{RingAut}(R)$ extracting the
ring-automorphism component of an element of `PaperLib.SemilinearGroup.semilinearGroup` $R$. -/
noncomputable def semilinearProjRingAut : semilinearGroup R →* RingAut R :=
  SemidirectProduct.rightHom.comp (semilinearEquivSemidirect R).symm.toMonoidHom

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.semilinearProjRingAut`. -/
lemma semilinearProjRingAut_def :
    semilinearProjRingAut R =
      SemidirectProduct.rightHom.comp (semilinearEquivSemidirect R).symm.toMonoidHom := by
  rfl

/-- Applying `PaperLib.SemilinearGroup.semilinearProjRingAut` to
`PaperLib.SemilinearGroup.semilinearAddAut` $a\ \sigma$ extracts the ring automorphism $\sigma$. -/
@[simp, grind =] theorem semilinearProjRingAut_semilinearAddAut (a : Rˣ) (σ : RingAut R) :
    semilinearProjRingAut R ⟨semilinearAddAut a σ, semilinearAddAut_mem_semilinearGroup a σ⟩ =
      σ := by
  have h : (⟨semilinearAddAut a σ, semilinearAddAut_mem_semilinearGroup a σ⟩ : semilinearGroup R) =
      semilinearEquivSemidirect R ⟨a, σ⟩ := rfl
  rw [h, semilinearProjRingAut_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, SemidirectProduct.rightHom_eq_right]

variable (R) in
/-- Over any ring $R$, the Galois projection `PaperLib.SemilinearGroup.semilinearProjRingAut` $R$ is
surjective. -/
theorem semilinearProjRingAut_surjective : Function.Surjective (semilinearProjRingAut R) :=
  fun σ ↦
    ⟨⟨semilinearAddAut 1 σ, semilinearAddAut_mem_semilinearGroup 1 σ⟩,
      semilinearProjRingAut_semilinearAddAut 1 σ⟩

variable (R) in
/-- The Singer multiplication subgroup viewed inside `PaperLib.SemilinearGroup.semilinearGroup` $R$
via `Subgroup.subgroupOf`. -/
def mulSubgroupInSemilinear : Subgroup (semilinearGroup R) :=
  (semilinearMulSubgroup R).subgroupOf (semilinearGroup R)

variable (R) in
/-- Definitional unfolding of `PaperLib.SemilinearGroup.mulSubgroupInSemilinear`. -/
lemma mulSubgroupInSemilinear_def :
    mulSubgroupInSemilinear R = (semilinearMulSubgroup R).subgroupOf (semilinearGroup R) := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.mulSubgroupInSemilinear` $R$ holds if and only if the
underlying automorphism lies in `PaperLib.SemilinearGroup.semilinearMulSubgroup` $R$. -/
@[simp, grind =] theorem mem_mulSubgroupInSemilinear_iff {g : semilinearGroup R} :
    g ∈ mulSubgroupInSemilinear R ↔ (g : R ≃ₗ[ℤ] R) ∈ semilinearMulSubgroup R :=
  Iff.rfl

variable (R) in
/-- The kernel of the Galois projection `PaperLib.SemilinearGroup.semilinearProjRingAut` $R$ is the
Singer multiplication subgroup `PaperLib.SemilinearGroup.mulSubgroupInSemilinear` $R$. -/
theorem ker_semilinearProjRingAut :
    (semilinearProjRingAut R).ker = mulSubgroupInSemilinear R := by
  ext g
  obtain ⟨⟨a, σ⟩, hg⟩ := g.property
  have hsub : g = ⟨semilinearAddAut a σ, semilinearAddAut_mem_semilinearGroup a σ⟩ :=
    Subtype.ext hg.symm
  subst hsub
  rw [MonoidHom.mem_ker, semilinearProjRingAut_semilinearAddAut, mem_mulSubgroupInSemilinear_iff]
  constructor
  · rintro rfl
    exact ⟨a, rfl⟩
  · rintro ⟨b, hb⟩
    have hinj := @semilinearHom_injective R _ ⟨b, 1⟩ ⟨a, σ⟩ hb
    exact (congrArg SemidirectProduct.right hinj).symm

variable (R) in
/-- The Singer multiplication subgroup `PaperLib.SemilinearGroup.mulSubgroupInSemilinear` $R$ is
normal in `PaperLib.SemilinearGroup.semilinearGroup` $R$. -/
instance normal_mulSubgroupInSemilinear : (mulSubgroupInSemilinear R).Normal := by
  rw [← ker_semilinearProjRingAut]
  infer_instance

end Ring

section NoZeroDivisors

variable {R : Type*} [Ring R] [NoZeroDivisors R]

/-- Over a ring $R$ with no zero divisors, the Singer multiplication subgroup $\Gamma_0(R)$ acts
regularly on nonzero elements: for $g \in \Gamma_0(R)$ and $v \ne 0$, $g(v) = v \iff g = 1$. -/
theorem apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroup {g : R ≃ₗ[ℤ] R}
    (hg : g ∈ semilinearMulSubgroup R) {v : R} (hv : v ≠ 0) :
    g v = v ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := hg
    rw [semilinearMulHom_apply] at h
    have hsub : ((a : R) - 1) * v = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact h
    have ha1 : (a : R) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hv)
    have hau : a = 1 := Units.ext ha1
    rw [hau, map_one]
  · rintro rfl
    rfl

end NoZeroDivisors

section DivisionRingAndFiniteField

/-- For a prime $p$ and a field $F$ that is a $\mathrm{ZMod}\ p$-algebra, every ring automorphism of
$F$ is automatically $\mathbb{F}_p$-linear, giving a canonical group isomorphism
$\mathrm{RingAut}(F) \simeq* \mathrm{Gal}(F / \mathrm{ZMod}\ p)$. -/
def ringAutEquivGalZMod (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] :
    RingAut F ≃* Gal(F/ZMod p) where
  toFun σ := AlgEquiv.ofCommutes (e := σ) fun x ↦ by
    have hhom : (σ : F →+* F).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F :=
      Subsingleton.elim _ _
    exact RingHom.congr_fun hhom x
  invFun τ := τ.toRingEquiv
  left_inv _ := rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Definitional unfolding of `PaperLib.SemilinearGroup.ringAutEquivGalZMod`. -/
lemma ringAutEquivGalZMod_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (σ : RingAut F) :
    ringAutEquivGalZMod p F σ =
      AlgEquiv.ofCommutes (e := σ) (fun x ↦
        RingHom.congr_fun (Subsingleton.elim ((σ : F →+* F).comp (algebraMap (ZMod p) F))
          (algebraMap (ZMod p) F)) x) := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.ringAutEquivGalZMod` at $\sigma$ on $x \in F$ yields
$\sigma(x)$. -/
@[simp, grind =] theorem ringAutEquivGalZMod_apply (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (σ : RingAut F) (x : F) :
    ringAutEquivGalZMod p F σ x = σ x := by
  rfl

/-- Applying the inverse of `PaperLib.SemilinearGroup.ringAutEquivGalZMod` to a Galois automorphism
$\tau$ forgets $\mathbb{F}_p$-linearity to yield $\tau.\mathrm{toRingEquiv}$. -/
@[simp, grind =] theorem ringAutEquivGalZMod_symm_apply (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (ZMod p) F] (τ : Gal(F/ZMod p)) :
    (ringAutEquivGalZMod p F).symm τ = τ.toRingEquiv := by
  rfl

/-- For a finite field $F$ over $\mathrm{ZMod}\ p$ ($p$ prime), the cardinality of
$\mathrm{RingAut}(F)$ equals the degree $\dim_{\mathbb{F}_p}(F)$. -/
theorem card_ringAut {F : Type*} [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] :
    Nat.card (RingAut F) = Module.finrank (ZMod p) F := by
  rw [Nat.card_congr (ringAutEquivGalZMod p F).toEquiv, IsGalois.card_aut_eq_finrank]

/-- Over any finite division ring $F$, the cardinality of the $1$-dimensional semilinear group
$\Gamma(F)$ is $(|F| - 1) \cdot |\mathrm{RingAut}(F)|$. -/
theorem card_semilinearGroup_eq_mul {F : Type*} [DivisionRing F] [Finite F] :
    Nat.card (semilinearGroup F) = (Nat.card F - 1) * Nat.card (RingAut F) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [← Nat.card_congr (semilinearEquivSemidirect F).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := F), Fintype.card_units]

/-- For a finite field $F$ over $\mathrm{ZMod}\ p$ ($p$ prime), the $1$-dimensional general
semilinear group $\Gamma(F)$ has cardinality $(p^n - 1) \cdot n$, where
$n = \dim_{\mathbb{F}_p}(F)$. -/
theorem card_semilinearGroup {F : Type*} [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] :
    Nat.card (semilinearGroup F) =
      (p ^ Module.finrank (ZMod p) F - 1) * Module.finrank (ZMod p) F := by
  rw [card_semilinearGroup_eq_mul, FiniteField.pow_finrank_eq_natCard p F, card_ringAut p]

/-- Concrete witness over the prime field $\mathbb{Z}/3\mathbb{Z}$: since
$\mathrm{RingAut}(\mathbb{Z}/3\mathbb{Z})$ is trivial, the Singer multiplication subgroup coincides
with the full semilinear group $\Gamma(\mathbb{Z}/3\mathbb{Z})$. -/
theorem semilinearMulSubgroup_eq_semilinearGroup_zmod_three :
    semilinearMulSubgroup (ZMod 3) = semilinearGroup (ZMod 3) := by
  refine le_antisymm semilinearMulSubgroup_le_semilinearGroup ?_
  rintro g ⟨⟨a, σ⟩, rfl⟩
  have hσ : σ = 1 := Subsingleton.elim σ 1
  rw [semilinearHom_def, hσ]
  exact ⟨a, rfl⟩

/-- Concrete witness over $\mathrm{GF}(4)$: the Singer multiplication subgroup of order $3$ is
strictly contained in the semilinear group $\Gamma(\mathrm{GF}(4))$ of order $6$. -/
theorem semilinearMulSubgroup_lt_semilinearGroup_galoisField_two_two :
    semilinearMulSubgroup (GaloisField 2 2) < semilinearGroup (GaloisField 2 2) := by
  refine lt_of_le_of_ne semilinearMulSubgroup_le_semilinearGroup fun heq ↦ ?_
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hcard_semi : Nat.card (semilinearGroup (GaloisField 2 2)) = 6 := by
    rw [card_semilinearGroup 2, hfinrank]
    rfl
  have hcard_mul : Nat.card (semilinearMulSubgroup (GaloisField 2 2)) = 3 := by
    rw [semilinearMulSubgroup_def, MonoidHom.range_eq_map,
      Subgroup.card_map_of_injective semilinearMulHom_injective, Subgroup.card_top,
      Nat.card_units, GaloisField.card 2 2 (by decide)]
    rfl
  rw [heq, hcard_semi] at hcard_mul
  omega

end DivisionRingAndFiniteField

end PaperLib.SemilinearGroup
