module

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.CrossedCocycle
public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.CrossedDirectSum
public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.ExtendedFrobenius

import Mathlib.Data.ZMod.Basic

/-!
# Cohomological Crossed $G$-Algebras $K_\theta[G]$ and the Principal-$G$-Bundle Verlinde Formula

This module equips `TauCeti.twistedMonoidAlgebra K G θ` ($K_\theta[G]$) with Turaev's cohomological
crossed $G$-algebra structure over any commutative ring $K$ and group $G$ via the inner-conjugation
action $\varphi_\beta(x) = u_\beta x u_\beta^*$ for **every** normalized factor set
`TauCeti.IsFactorSet θ` (proved under standard Lean axioms), establishes unconditional two-sided
Frobenius nondegeneracy and untwisted compatibility with
`PaperLib.CrossedGroupAlgebra.monoidAlgebra` ($K[G]$) along
`TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv`, develops dual-basis Kronecker pairings and the
inner-conjugation multi-handle commutator calculus, and proves the twisted HQFT
principal-$G$-bundle Verlinde formula together with untwisted, trivial-holonomy, commuting-torus,
symmetric, and abelian (`[CommGroup G]`) specializations.

## Main definitions

* `PaperLib.TwistedMonoidAlgebra.coeff`, `PaperLib.TwistedMonoidAlgebra.sectorGrade`,
  `PaperLib.TwistedMonoidAlgebra.sectorLinearEquiv`, `PaperLib.TwistedMonoidAlgebra.crossedEta`,
  `PaperLib.TwistedMonoidAlgebra.dualOf`, `PaperLib.TwistedMonoidAlgebra.conjAct`: coordinate
  extraction, rank-$1$ homogeneous sectors $(K_\theta[G])_\alpha = K u_\alpha$ with
  $K \simeq_K (K_\theta[G])_\alpha$, Frobenius form $\eta^\theta(x, y) = (x y)_1$, dual basis
  $u_\alpha^*$, and inner-conjugation $G$-action $\varphi_\beta(x) = u_\beta x u_\beta^*$.
* `PaperLib.TwistedMonoidAlgebra.handleFactor`, `PaperLib.TwistedMonoidAlgebra.surfaceCocycle`,
  `PaperLib.TwistedMonoidAlgebra.handleElem`, `PaperLib.TwistedMonoidAlgebra.multiHandleElem`:
  inner handle cocycle factor
  $h_\theta(\alpha, \beta) = \theta(\alpha, \beta)\,\theta(\beta, \alpha)^{-1}\,\theta([\alpha,
  \beta], \beta\alpha)^{-1}$, accumulated surface cocycle $\langle \theta, u \rangle$,
  single-handle element $H_\theta(\alpha, \beta)$, and multi-handle element $W_\theta(u)$.
* `PaperLib.CrossedGroupAlgebra.twistedGroupAlgebra`,
  `PaperLib.CrossedGroupAlgebra.untwistedTwistedGroupAlgebra`: bundled cohomological crossed
  $G$-algebras $K_\theta[G]$ and $K_1[G]$ for every normalized factor set `TauCeti.IsFactorSet θ`.
* `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition`: principal-$G$-bundle HQFT Verlinde
  partition function $Z_{\mathrm{HQFT}}(\theta, \lambda, u)$.

## Main results

* `PaperLib.TwistedMonoidAlgebra.iSup_sectorGrade`,
  `PaperLib.TwistedMonoidAlgebra.nondegenerate_crossedEta`,
  `PaperLib.TwistedMonoidAlgebra.isSymmetricFrobeniusFunctional_crossedTrace_crossedEta`,
  `PaperLib.TwistedMonoidAlgebra.conjAct_of`,
  `PaperLib.TwistedMonoidAlgebra.instIsCrossed`,
  `PaperLib.CrossedGroupAlgebra.instIsNondegenerateTwistedGroupAlgebra`: unconditional modular
  crossed $G$-algebra instances and Frobenius nondegeneracy for every `TauCeti.IsFactorSet θ`.
* `PaperLib.TwistedMonoidAlgebra.map_sectorGrade_monoidAlgebraEquiv`,
  `PaperLib.TwistedMonoidAlgebra.monoidAlgebra_crossedEta_monoidAlgebraEquiv`,
  `PaperLib.TwistedMonoidAlgebra.monoidAlgebraEquiv_conjAct`,
  `PaperLib.CrossedGroupAlgebra.not_isNondegenerate_untwistedTwistedGroupAlgebra_prod_zero`:
  untwisted compatibility between $K_1[G]$ and $K[G]$, and degenerate $(0, 0)$-rescaled product.
* `PaperLib.TwistedMonoidAlgebra.handleFactor_eq_cohomologicalHandleFactor_of_isCrossedComm`,
  `PaperLib.TwistedMonoidAlgebra.surfaceCocycle_append_of_isFactorSet`,
  `PaperLib.TwistedMonoidAlgebra.surfaceCocycle_eq_surfaceCocyclePairing_of_isCrossedComm`,
  `PaperLib.TwistedMonoidAlgebra.handleElem_eq_smul_of`,
  `PaperLib.TwistedMonoidAlgebra.handleElem_of_commute`,
  `PaperLib.TwistedMonoidAlgebra.multiHandleElem_eq_smul_of`,
  `PaperLib.TwistedMonoidAlgebra.multiHandleElem_append`,
  `PaperLib.CrossedGroupAlgebra.twistedGroupAlgebra_trace_multiHandleElem`: handle cocycle calculus,
  concatenation multiplicativity, comparison under crossed commutativity, and monodromy selection.
* `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_eq`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_of_eq_one`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_of_ne_one`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_replicate_one`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_singleton_of_commute`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_singleton_of_commute_of_symm`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_singleton_of_commGroup`: monodromy
  selection closed form, recovery of `PaperLib.ExtendedFrobeniusAlgebra.verlindePartition`, and
  commuting-torus / abelian phase evaluations.

## References

* Vladimir Turaev, *Homotopy field theory in dimension 2 and group-algebras*, 1999,
  `arXiv:math/9910010`, DOI `10.48550/arXiv.math/9910010`.
* Vladimir Turaev, *Homotopy Quantum Field Theory*, EMS Tracts in Mathematics, Vol. 10,
  European Mathematical Society, 2010, DOI `10.4171/086`.
* Robbert Dijkgraaf and Edward Witten, *Topological gauge theories and group cohomology*,
  Comm. Math. Phys. 129 (1990), no. 2, 393–429, DOI `10.1007/BF02096988`.
* Joachim Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Cambridge
  University Press, 2003, DOI `10.1017/cbo9780511615443`.
* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped commutatorElement groupCohomology

namespace TwistedMonoidAlgebra

open TauCeti
open TauCeti.TwistedMonoidAlgebra

section CoordinatesImplicit

variable {K G : Type*} [CommSemiring K] [Monoid G] {θ : G → G → Kˣ} [IsFactorSet θ]

/-- The degree-$\alpha$ basis coordinate $x_\alpha \in K$ of $x \in K_\theta[G]$ with respect to
`TauCeti.TwistedMonoidAlgebra.basis`. -/
noncomputable def coeff (x : twistedMonoidAlgebra K G θ) (α : G) : K := (basis K G θ).repr x α

/-- Defining formula for `PaperLib.TwistedMonoidAlgebra.coeff`. -/
theorem coeff_def (x : twistedMonoidAlgebra K G θ) (α : G) : coeff x α = (basis K G θ).repr x α :=
  by rfl

/-- Coordinate extraction vanishes on $0 \in K_\theta[G]$. -/
@[simp, grind =] theorem coeff_zero (α : G) : coeff (0 : twistedMonoidAlgebra K G θ) α = 0 := by
  simp [coeff_def]

/-- Coordinate extraction is additive on $K_\theta[G]$. -/
@[simp, grind =] theorem coeff_add (x y : twistedMonoidAlgebra K G θ) (α : G) :
    coeff (x + y) α = coeff x α + coeff y α := by simp [coeff_def]

/-- Coordinate extraction is $K$-homogeneous on $K_\theta[G]$. -/
@[simp, grind =] theorem coeff_smul (c : K) (x : twistedMonoidAlgebra K G θ) (α : G) :
    coeff (c • x) α = c * coeff x α := by simp [coeff_def]

/-- Diagonal coordinate of a basis element $u_\alpha$ equals $1$. -/
@[simp, grind =] theorem coeff_of_self (α : G) :
    coeff (of α : twistedMonoidAlgebra K G θ) α = 1 := by
  rw [coeff_def, ← basis_apply K G θ α, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- Neutral coordinate of $1 \in K_\theta[G]$ equals $1$. -/
@[simp, grind =] theorem coeff_one_self : coeff (1 : twistedMonoidAlgebra K G θ) 1 = 1 := by
  have h := coeff_of_self (K := K) (G := G) (θ := θ) 1; rwa [of_one] at h

/-- Distinct basis elements have zero off-diagonal coordinate: $(u_\alpha)_\beta = 0$ for
$\alpha \ne \beta$. -/
theorem coeff_of_ne {α β : G} (h : α ≠ β) :
    coeff (of α : twistedMonoidAlgebra K G θ) β = 0 := by
  classical rw [coeff_def, ← basis_apply K G θ α, Module.Basis.repr_self]; simp [h]

/-- Coordinate formula for basis elements: $(u_\alpha)_\beta = \delta_{\alpha, \beta}$. -/
theorem coeff_of [DecidableEq G] (α β : G) :
    coeff (of α : twistedMonoidAlgebra K G θ) β = if α = β then 1 else 0 := by
  split_ifs with h
  · exact h ▸ coeff_of_self α
  · exact coeff_of_ne h

/-- Coordinate formula for scalar multiples of basis elements:
$(c u_\alpha)_\beta = c \delta_{\alpha, \beta}$. -/
theorem coeff_smul_of [DecidableEq G] (c : K) (α β : G) :
    coeff (c • (of α : twistedMonoidAlgebra K G θ)) β = if α = β then c else 0 := by
  rw [coeff_smul, coeff_of]; split_ifs <;> simp

/-- Elements of `TauCeti.twistedMonoidAlgebra` are determined by their basis coordinates `coeff`. -/
theorem ext_of_coeff {x y : twistedMonoidAlgebra K G θ}
    (h : ∀ α : G, coeff x α = coeff y α) : x = y :=
  (basis K G θ).repr.injective (Finsupp.ext h)

end CoordinatesImplicit

section CoordinatesExplicit

variable (K G : Type*) [CommSemiring K] [Monoid G] (θ : G → G → Kˣ) [IsFactorSet θ]

/-- Rank-$1$ homogeneous degree-$\alpha$ sector submodule $(K_\theta[G])_\alpha = K u_\alpha$. -/
noncomputable def sectorGrade (α : G) : Submodule K (twistedMonoidAlgebra K G θ) :=
  Submodule.span K {of α}

/-- Defining formula for `PaperLib.TwistedMonoidAlgebra.sectorGrade`. -/
theorem sectorGrade_def (α : G) : sectorGrade K G θ α = Submodule.span K {of α} := by rfl

end CoordinatesExplicit

section SectorGradeImplicit

variable {K G : Type*} [CommSemiring K] [Monoid G] {θ : G → G → Kˣ} [IsFactorSet θ]

/-- Membership characterization for `PaperLib.TwistedMonoidAlgebra.sectorGrade`. -/
@[grind =] theorem mem_sectorGrade_iff (α : G) (x : twistedMonoidAlgebra K G θ) :
    x ∈ sectorGrade K G θ α ↔ ∃ c : K, c • of α = x := Submodule.mem_span_singleton

/-- Every basis element $u_\alpha$ belongs to the degree-$\alpha$ sector
$(K_\theta[G])_\alpha$. -/
theorem of_mem_sectorGrade (α : G) :
    (of α : twistedMonoidAlgebra K G θ) ∈ sectorGrade K G θ α := Submodule.subset_span rfl

/-- Every scalar multiple $c u_\alpha$ belongs to the degree-$\alpha$ sector
$(K_\theta[G])_\alpha$. -/
theorem smul_of_mem_sectorGrade (c : K) (α : G) :
    c • (of α : twistedMonoidAlgebra K G θ) ∈ sectorGrade K G θ α :=
  (mem_sectorGrade_iff α _).mpr ⟨c, rfl⟩

end SectorGradeImplicit

section SectorEquivAndEta

variable (K G : Type*) [CommSemiring K] [Monoid G] (θ : G → G → Kˣ) [IsFactorSet θ]

/-- Canonical $K$-linear isomorphism $K \simeq_K (K_\theta[G])_\alpha$ ($c \mapsto c u_\alpha$,
inverse $x \mapsto x_\alpha$). -/
noncomputable def sectorLinearEquiv (α : G) : K ≃ₗ[K] sectorGrade K G θ α where
  toFun c := ⟨c • of α, smul_of_mem_sectorGrade c α⟩
  map_add' a b := Subtype.ext (add_smul a b (of α))
  map_smul' r c := Subtype.ext (mul_smul r c (of α))
  invFun x := coeff x.val α
  left_inv c := by simp
  right_inv := by
    rintro ⟨x, hx⟩; rcases (mem_sectorGrade_iff α x).mp hx with ⟨c, rfl⟩
    exact Subtype.ext (by simp)

/-- Forward evaluation formula for `PaperLib.TwistedMonoidAlgebra.sectorLinearEquiv`. -/
@[simp, grind =] theorem sectorLinearEquiv_apply (α : G) (c : K) :
    ((sectorLinearEquiv K G θ α c : sectorGrade K G θ α) : twistedMonoidAlgebra K G θ) =
      c • of α := by rfl

/-- Inverse evaluation formula for `PaperLib.TwistedMonoidAlgebra.sectorLinearEquiv`. -/
@[simp, grind =] theorem sectorLinearEquiv_symm_apply (α : G) (x : sectorGrade K G θ α) :
    (sectorLinearEquiv K G θ α).symm x = coeff x.val α := by rfl

/-- Defining formula for `PaperLib.TwistedMonoidAlgebra.sectorLinearEquiv`. -/
theorem sectorLinearEquiv_def (α : G) (c : K) :
    sectorLinearEquiv K G θ α c = ⟨c • of α, smul_of_mem_sectorGrade c α⟩ := by rfl

/-- Neutral-coefficient Frobenius $K$-bilinear form $\eta^\theta(x, y) = (x y)_1$. -/
noncomputable def crossedEta :
    twistedMonoidAlgebra K G θ →ₗ[K] twistedMonoidAlgebra K G θ →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ coeff (x * y) 1)
    (fun x y z ↦ by simp [add_mul]) (fun r x y ↦ by simp)
    (fun x y z ↦ by simp [mul_add]) (fun r x y ↦ by simp)

/-- Pointwise evaluation formula for `PaperLib.TwistedMonoidAlgebra.crossedEta`. -/
@[simp, grind =] theorem crossedEta_apply (x y : twistedMonoidAlgebra K G θ) :
    crossedEta K G θ x y = coeff (x * y) 1 := by rfl

/-- The Frobenius trace associated with `crossedEta K G θ` extracts the neutral coordinate $x_1$. -/
theorem crossedTrace_crossedEta_apply (x : twistedMonoidAlgebra K G θ) :
    CrossedGroupAlgebra.crossedTrace (crossedEta K G θ) x = coeff x 1 := by simp

/-- The homogeneous sectors $\{(K_\theta[G])_\alpha\}_{\alpha \in G}$ span $K_\theta[G]$. -/
theorem iSup_sectorGrade : ⨆ α : G, sectorGrade K G θ α = ⊤ :=
  top_unique <| (basis K G θ).span_eq ▸ Submodule.span_le.mpr fun _ ⟨α, hα⟩ ↦ by
    rw [← hα, basis_apply]; exact Submodule.mem_iSup_of_mem α (of_mem_sectorGrade α)

/-- Multiplicative $G$-grading instance on `PaperLib.TwistedMonoidAlgebra.sectorGrade`. -/
instance instIsMulGradedSubmoduleSectorGrade :
    CrossedGroupAlgebra.IsMulGradedSubmodule (sectorGrade K G θ) where
  one_mem := by have h := of_mem_sectorGrade (K := K) (G := G) (θ := θ) 1; rwa [of_one] at h
  mul_mem {α β x y} hx hy := by
    rcases (mem_sectorGrade_iff α x).mp hx with ⟨a, rfl⟩
    rcases (mem_sectorGrade_iff β y).mp hy with ⟨b, rfl⟩
    exact (mem_sectorGrade_iff _ _).mpr ⟨a * b * (θ α β : K), by
      rw [smul_mul_assoc, mul_smul_comm, of_mul_of, smul_smul, smul_smul, mul_assoc]⟩

end SectorEquivAndEta

/-- Basis-element evaluation of `crossedEta`: $\eta^\theta(u_\alpha, u_\beta) = \theta(\alpha,
\beta)$ if $\alpha \beta = 1$, and $0$ otherwise. -/
theorem crossedEta_of {K G : Type*} [CommSemiring K] [Monoid G] [DecidableEq G]
    (θ : G → G → Kˣ) [IsFactorSet θ] (α β : G) :
    crossedEta K G θ (of α) (of β) = if α * β = 1 then (θ α β : K) else 0 := by
  rw [crossedEta_apply, of_mul_of, coeff_smul, coeff_of]; split_ifs <;> simp

section CoordinatesRing

variable {K G : Type*} [CommRing K] [Monoid G] {θ : G → G → Kˣ} [IsFactorSet θ]

/-- Coordinate extraction respects negation on $K_\theta[G]$. -/
@[simp, grind =] theorem coeff_neg (x : twistedMonoidAlgebra K G θ) (α : G) :
    coeff (-x) α = -coeff x α := by rw [← neg_one_smul K x, coeff_smul, neg_one_mul]

/-- Coordinate extraction respects subtraction on $K_\theta[G]$. -/
@[simp, grind =] theorem coeff_sub (x y : twistedMonoidAlgebra K G θ) (α : G) :
    coeff (x - y) α = coeff x α - coeff y α := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

end CoordinatesRing

section FrobeniusFormExplicit

variable (K G : Type*) [CommSemiring K] [Group G] (θ : G → G → Kˣ) [IsFactorSet θ]

private lemma crossedEta_eq_flip : crossedEta K G θ = (crossedEta K G θ).flip :=
  (basis K G θ).ext fun α ↦ (basis K G θ).ext fun β ↦ by
    simp only [basis_apply, LinearMap.flip_apply, crossedEta_apply, of_mul_of, coeff_smul]
    by_cases h : α * β = 1
    · have hβ : β = α⁻¹ := eq_inv_of_mul_eq_one_right h
      subst hβ
      rw [mul_inv_cancel, inv_mul_cancel, of_one, coeff_one_self, mul_one, mul_one,
        IsFactorSet.apply_inv_eq_inv_apply θ α]
    · rw [coeff_of_ne h, coeff_of_ne (fun hba ↦ h (mul_eq_one_comm.mp hba)), mul_zero, mul_zero]

/-- Crossed Frobenius bilinear form instance on `sectorGrade` and `crossedEta`. -/
instance instIsCrossedFrobeniusFormSectorGradeCrossedEta :
    CrossedGroupAlgebra.IsCrossedFrobeniusForm (sectorGrade K G θ) (crossedEta K G θ) where
  eta_ortho {α β x y} hx hy hne := by
    rcases (mem_sectorGrade_iff α x).mp hx with ⟨a, rfl⟩
    rcases (mem_sectorGrade_iff β y).mp hy with ⟨b, rfl⟩
    rw [crossedEta_apply, smul_mul_assoc, mul_smul_comm, of_mul_of, coeff_smul, coeff_smul,
      coeff_smul, coeff_of_ne hne, mul_zero, mul_zero, mul_zero]
  eta_symm x y := LinearMap.congr_fun (LinearMap.congr_fun (crossedEta_eq_flip K G θ) x) y
  eta_mul_assoc x y z := by simp [mul_assoc]

end FrobeniusFormExplicit

/-- Right basis-inverse pairing $\eta^\theta(z, u_{\alpha^{-1}}) = z_\alpha \theta(\alpha,
\alpha^{-1})$ for any factor set $\theta$. -/
theorem crossedEta_of_inv_right {K G : Type*} [CommSemiring K] [Group G]
    (θ : G → G → Kˣ) [IsFactorSet θ] (z : twistedMonoidAlgebra K G θ) (α : G) :
    crossedEta K G θ z (of α⁻¹) = coeff z α * (θ α α⁻¹ : K) := by
  have hlin : (crossedEta K G θ).flip (of α⁻¹) = (θ α α⁻¹ : K) • (basis K G θ).coord α :=
    (basis K G θ).ext fun γ ↦ by
      change crossedEta K G θ (basis K G θ γ) (of α⁻¹) =
        (θ α α⁻¹ : K) * coeff (basis K G θ γ) α
      rw [basis_apply, crossedEta_apply, of_mul_of, coeff_smul]
      by_cases h : γ = α
      · subst h; simp
      · rw [coeff_of_ne (fun hc ↦ h (mul_inv_eq_one.mp hc)), coeff_of_ne h, mul_zero, mul_zero]
  simp [coeff_def, mul_comm]

section NondegeneracyExplicit

variable (K G : Type*) [CommSemiring K] [Group G] (θ : G → G → Kˣ) [IsFactorSet θ]

/-- Unconditional two-sided nondegeneracy of `crossedEta K G θ` for every `IsFactorSet θ`. -/
theorem nondegenerate_crossedEta : (crossedEta K G θ).Nondegenerate := by
  refine ⟨fun x hx ↦ ext_of_coeff fun α ↦ ?_, fun y hy ↦ ext_of_coeff fun α ↦ ?_⟩
  · have h0 := hx (of α⁻¹); rw [crossedEta_of_inv_right] at h0
    simpa using (Units.mul_left_eq_zero (θ α α⁻¹)).mp h0
  · have h0 := hy (of α⁻¹)
    rw [CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_symm (grade := sectorGrade K G θ),
      crossedEta_of_inv_right] at h0
    simpa using (Units.mul_left_eq_zero (θ α α⁻¹)).mp h0

/-- Unconditional Frobenius-functional property of $x \mapsto x_1$ for every `IsFactorSet θ`. -/
theorem isFrobeniusFunctional_crossedTrace_crossedEta :
    (CrossedGroupAlgebra.crossedTrace (crossedEta K G θ)).IsFrobeniusFunctional := by
  rw [LinearMap.isFrobeniusFunctional_iff]
  have hnd := nondegenerate_crossedEta K G θ
  exact ⟨fun a ha ↦ hnd.1 a fun b ↦ by simpa using ha b,
    fun b hb ↦ hnd.2 b fun a ↦ by simpa using hb a⟩

/-- Unconditional symmetric Frobenius-functional property of $x \mapsto x_1$ for every
`TauCeti.IsFactorSet θ`. -/
theorem isSymmetricFrobeniusFunctional_crossedTrace_crossedEta :
    (CrossedGroupAlgebra.crossedTrace (crossedEta K G θ)).IsSymmetricFrobeniusFunctional :=
  ⟨isFrobeniusFunctional_crossedTrace_crossedEta K G θ,
    CrossedGroupAlgebra.IsCrossedFrobeniusForm.crossedTrace_mul_comm (sectorGrade K G θ)
      (crossedEta K G θ)⟩

end NondegeneracyExplicit

section DualBasisImplicit

variable {K G : Type*} [CommSemiring K] [Group G] (θ : G → G → Kˣ) [IsFactorSet θ]

/-- Dual basis element $u_\alpha^* = \theta(\alpha, \alpha^{-1})^{-1} u_{\alpha^{-1}} \in
K_\theta[G]$. -/
noncomputable def dualOf (α : G) : twistedMonoidAlgebra K G θ :=
  (((θ α α⁻¹)⁻¹ : Kˣ) : K) • of α⁻¹

/-- Definitional unfolding of `dualOf`. -/
theorem dualOf_def (α : G) : dualOf θ α = (((θ α α⁻¹)⁻¹ : Kˣ) : K) • of α⁻¹ := by rfl

/-- The dual basis element $u_\alpha^*$ belongs to the inverse-degree sector
$(K_\theta[G])_{\alpha^{-1}}$. -/
theorem dualOf_mem_sectorGrade (α : G) : dualOf θ α ∈ sectorGrade K G θ α⁻¹ :=
  smul_of_mem_sectorGrade _ α⁻¹

/-- The dual basis element at the identity $1 \in G$ equals $1 \in K_\theta[G]$: $u_1^* = 1$. -/
@[simp, grind =] theorem dualOf_one : (dualOf θ (1 : G) : twistedMonoidAlgebra K G θ) = 1 := by
  have h1 : θ 1 1 = 1 := IsFactorSet.one_left 1
  rw [dualOf_def, inv_one, h1, inv_one, Units.val_one, one_smul, of_one]

/-- Right multiplicative inverse identity $u_\alpha u_\alpha^* = 1$ in $K_\theta[G]$. -/
@[simp, grind =] theorem of_mul_dualOf_self (α : G) :
    (of α : twistedMonoidAlgebra K G θ) * dualOf θ α = 1 := by
  rw [dualOf_def, mul_smul_comm, of_mul_of, mul_inv_cancel, of_one, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

/-- Left multiplicative inverse identity $u_\alpha^* u_\alpha = 1$ in $K_\theta[G]$. -/
@[simp, grind =] theorem dualOf_mul_of_self (α : G) : dualOf θ α * of α = 1 := by
  rw [dualOf_def, smul_mul_assoc, of_mul_of, inv_mul_cancel, of_one, smul_smul, ← Units.val_mul,
    ← IsFactorSet.apply_inv_eq_inv_apply θ α, inv_mul_cancel, Units.val_one, one_smul]

/-- Right dual-basis coordinate extraction $\eta^\theta(z, u_\alpha^*) = z_\alpha$. -/
theorem crossedEta_dualOf_right (z : twistedMonoidAlgebra K G θ) (α : G) :
    crossedEta K G θ z (dualOf θ α) = coeff z α := by
  rw [dualOf_def, map_smul, crossedEta_of_inv_right, smul_eq_mul,
    mul_comm (coeff z α) (θ α α⁻¹ : K), ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

/-- Left dual-basis coordinate extraction $\eta^\theta(u_\alpha^*, z) = z_\alpha$. -/
theorem crossedEta_dualOf_left (α : G) (z : twistedMonoidAlgebra K G θ) :
    crossedEta K G θ (dualOf θ α) z = coeff z α := by
  rw [CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_symm (grade := sectorGrade K G θ),
    crossedEta_dualOf_right]

/-- Diagonal Kronecker pairing $\eta^\theta(u_\alpha, u_\alpha^*) = 1_K$. -/
@[grind =] theorem crossedEta_of_dualOf_self (α : G) :
    crossedEta K G θ (of α) (dualOf θ α) = 1 := by simp

/-- Symmetric diagonal Kronecker pairing $\eta^\theta(u_\alpha^*, u_\alpha) = 1_K$. -/
@[grind =] theorem crossedEta_dualOf_of_self (α : G) :
    crossedEta K G θ (dualOf θ α) (of α) = 1 := by simp

/-- Off-diagonal Kronecker orthogonality $\eta^\theta(u_\alpha, u_\beta^*) = 0$ ($\alpha \ne
\beta$). -/
theorem crossedEta_of_dualOf_of_ne {α β : G} (h : α ≠ β) :
    crossedEta K G θ (of α) (dualOf θ β) = 0 := by rw [crossedEta_dualOf_right, coeff_of_ne h]

/-- Symmetric off-diagonal orthogonality $\eta^\theta(u_\alpha^*, u_\beta) = 0$ ($\alpha \ne
\beta$). -/
theorem crossedEta_dualOf_of_of_ne {α β : G} (h : α ≠ β) :
    crossedEta K G θ (dualOf θ α) (of β) = 0 := by
  rw [crossedEta_dualOf_left, coeff_of_ne h.symm]

private lemma dualOf_mul_dualOf_aux (h₁ h₂ : G) :
    (dualOf θ h₂ : twistedMonoidAlgebra K G θ) * dualOf θ h₁ =
      (((θ h₁ h₂)⁻¹ : Kˣ) : K) • dualOf θ (h₁ * h₂) := by
  have hmul : (θ h₁ h₂ : K) •
      ((dualOf θ h₂ : twistedMonoidAlgebra K G θ) * dualOf θ h₁) = dualOf θ (h₁ * h₂) := by
    calc (θ h₁ h₂ : K) • ((dualOf θ h₂ : twistedMonoidAlgebra K G θ) * dualOf θ h₁)
        = dualOf θ h₂ * dualOf θ h₁ * (of h₁ * of h₂) * dualOf θ (h₁ * h₂) := by
          rw [of_mul_of, mul_smul_comm, smul_mul_assoc, mul_assoc (dualOf θ h₂ * dualOf θ h₁),
            of_mul_dualOf_self, mul_one]
      _ = dualOf θ (h₁ * h₂) := by
          simp only [mul_assoc]
          rw [← mul_assoc (dualOf θ h₁), dualOf_mul_of_self, one_mul,
            ← mul_assoc (dualOf θ h₂), dualOf_mul_of_self, one_mul]
  rw [← hmul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

end DualBasisImplicit

section GroupCrossedExplicit

variable (K G : Type*) [CommSemiring K] [Group G] (θ : G → G → Kˣ) [IsFactorSet θ]

/-- Turaev's inner-conjugation $K$-algebra endomorphism action
$\varphi : G \to \mathrm{End}_{K\text{-}\mathrm{alg}}(K_\theta[G])$ for any normalized factor set
$\theta$, sending $x \mapsto u_\beta x u_\beta^*$. -/
noncomputable def conjAct :
    G →* (twistedMonoidAlgebra K G θ →ₐ[K] twistedMonoidAlgebra K G θ) where
  toFun β :=
    { toFun := fun x ↦ of β * x * dualOf θ β
      map_one' := by rw [mul_one, of_mul_dualOf_self]
      map_mul' := fun x y ↦ by
        calc of β * (x * y) * dualOf θ β
            = of β * x * (1 * y) * dualOf θ β := by rw [one_mul, mul_assoc (of β) x y]
          _ = of β * x * ((dualOf θ β * of β) * y) * dualOf θ β := by rw [dualOf_mul_of_self]
          _ = (of β * x * dualOf θ β) * (of β * y * dualOf θ β) := by simp only [mul_assoc]
      map_zero' := by rw [mul_zero, zero_mul]
      map_add' := fun x y ↦ by rw [mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
          of_mul_dualOf_self] }
  map_one' := AlgHom.ext fun x ↦ by
    change of (1 : G) * x * dualOf θ 1 = x
    rw [of_one, dualOf_one, one_mul, mul_one]
  map_mul' γ β := AlgHom.ext fun x ↦ by
    change of (γ * β) * x * dualOf θ (γ * β) = of γ * (of β * x * dualOf θ β) * dualOf θ γ
    have hof : (of γ : twistedMonoidAlgebra K G θ) * of β = (θ γ β : K) • of (γ * β) :=
      of_mul_of γ β
    have hdual : (dualOf θ β : twistedMonoidAlgebra K G θ) * dualOf θ γ =
        (((θ γ β)⁻¹ : Kˣ) : K) • dualOf θ (γ * β) := dualOf_mul_dualOf_aux θ γ β
    calc (of (γ * β) : twistedMonoidAlgebra K G θ) * x * dualOf θ (γ * β)
        = ((θ γ β : K) * (((θ γ β)⁻¹ : Kˣ) : K)) •
            (of (γ * β) * x * dualOf θ (γ * β)) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      _ = ((θ γ β : K) • of (γ * β)) * x * ((((θ γ β)⁻¹ : Kˣ) : K) • dualOf θ (γ * β)) := by
          rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (of γ * of β) * x * (dualOf θ β * dualOf θ γ) := by rw [hof, hdual]
      _ = of γ * (of β * x * dualOf θ β) * dualOf θ γ := by simp only [mul_assoc]

/-- Pointwise evaluation formula for `PaperLib.TwistedMonoidAlgebra.conjAct`:
$\varphi_\beta(x) = u_\beta x u_\beta^*$. -/
theorem conjAct_apply (β : G) (x : twistedMonoidAlgebra K G θ) :
    conjAct K G θ β x = of β * x * dualOf θ β := by rfl

/-- Action of `PaperLib.TwistedMonoidAlgebra.conjAct` on basis elements $u_\alpha$:
$\varphi_\beta(u_\alpha) = \theta(\beta, \alpha)\,\theta(\beta\alpha\beta^{-1}, \beta)^{-1}\,
u_{\beta\alpha\beta^{-1}}$. -/
@[simp, grind =] theorem conjAct_of (β α : G) :
    conjAct K G θ β (of α) =
      (((θ β α * (θ (β * α * β⁻¹) β)⁻¹ : Kˣ) : K)) • of (β * α * β⁻¹) := by
  have hmul : (θ (β * α * β⁻¹) β : K) •
      ((of (β * α) : twistedMonoidAlgebra K G θ) * dualOf θ β) = of (β * α * β⁻¹) := by
    calc (θ (β * α * β⁻¹) β : K) •
          ((of (β * α) : twistedMonoidAlgebra K G θ) * dualOf θ β)
        = ((θ (β * α * β⁻¹) β : K) • of (β * α)) * dualOf θ β := (smul_mul_assoc ..).symm
      _ = (of (β * α * β⁻¹) * of β) * dualOf θ β := by rw [of_mul_of, inv_mul_cancel_right]
      _ = of (β * α * β⁻¹) := by rw [mul_assoc, of_mul_dualOf_self, mul_one]
  have hright : (of (β * α) : twistedMonoidAlgebra K G θ) * dualOf θ β =
      (((θ (β * α * β⁻¹) β)⁻¹ : Kˣ) : K) • of (β * α * β⁻¹) := by
    rw [← hmul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [conjAct_apply, of_mul_of, smul_mul_assoc, hright, smul_smul, ← Units.val_mul]

/-- Under `IsCrossedCommTwoCochain θ`, inner conjugation acts cleanly on basis elements by
$\varphi_\beta(u_\alpha) = u_{\beta\alpha\beta^{-1}}$. -/
theorem conjAct_of_of_isCrossedComm [groupCohomology.IsCrossedCommTwoCochain θ] (β α : G) :
    conjAct K G θ β (of α) = of (β * α * β⁻¹) := by
  rw [conjAct_of, groupCohomology.IsCrossedCommTwoCochain.crossed_comm (θ := θ) α β,
    mul_inv_cancel, Units.val_one, one_smul]

/-- Unconditional conjugation-graded $G$-action instance on `sectorGrade` and `conjAct`. -/
instance instIsConjGradedActionSectorGradeConjAct :
    CrossedGroupAlgebra.IsConjGradedAction (sectorGrade K G θ) (conjAct K G θ) where
  act_mem α β {x} hx := by
    rcases (mem_sectorGrade_iff α x).mp hx with ⟨a, rfl⟩
    exact (mem_sectorGrade_iff _ _).mpr
      ⟨a * ((θ β α * (θ (β * α * β⁻¹) β)⁻¹ : Kˣ) : K), by rw [map_smul, conjAct_of, smul_smul]⟩

/-- Unconditional action-invariant Frobenius form instance on `crossedEta` and `conjAct`. -/
instance instIsActionInvariantFormCrossedEtaConjAct :
    CrossedGroupAlgebra.IsActionInvariantForm (crossedEta K G θ) (conjAct K G θ) where
  eta_act β x y := by
    calc crossedEta K G θ (conjAct K G θ β x) (conjAct K G θ β y)
        = coeff (conjAct K G θ β (x * y)) 1 := by rw [crossedEta_apply, map_mul]
      _ = crossedEta K G θ (of β * (x * y)) (dualOf θ β) := by
          rw [conjAct_apply, crossedEta_apply]
      _ = crossedEta K G θ (of β) ((x * y) * dualOf θ β) :=
          CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_mul_assoc (grade := sectorGrade K G θ)
            (of β) (x * y) (dualOf θ β)
      _ = crossedEta K G θ ((x * y) * dualOf θ β) (of β) :=
          CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_symm (grade := sectorGrade K G θ) _ _
      _ = crossedEta K G θ (x * y) (dualOf θ β * of β) :=
          CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_mul_assoc (grade := sectorGrade K G θ)
            (x * y) (dualOf θ β) (of β)
      _ = crossedEta K G θ x y := by
          rw [dualOf_mul_of_self, crossedEta_apply, mul_one, crossedEta_apply]

/-- Unconditional self-action triviality and twisted commutativity instance on `sectorGrade` and
`conjAct`. -/
instance instIsTwistedCommutativeSectorGradeConjAct :
    CrossedGroupAlgebra.IsTwistedCommutative (sectorGrade K G θ) (conjAct K G θ) where
  act_self α {x} hx := by
    rcases (mem_sectorGrade_iff α x).mp hx with ⟨a, rfl⟩
    rw [map_smul, conjAct_apply, mul_assoc, of_mul_dualOf_self, mul_one]
  twisted_comm α β {x y} hx hy := by
    rcases (mem_sectorGrade_iff α x).mp hx with ⟨a, rfl⟩
    rcases (mem_sectorGrade_iff β y).mp hy with ⟨b, rfl⟩
    rw [conjAct_apply, mul_smul_comm, mul_assoc (of β * (a • of α)), dualOf_mul_of_self, mul_one]
    exact (smul_mul_assoc b (of β) (a • of α)).symm

/-- Combined `PaperLib.CrossedGroupAlgebra.IsCrossed` mixin instance on
`TauCeti.twistedMonoidAlgebra` for every normalized factor set `TauCeti.IsFactorSet θ`. -/
instance instIsCrossed :
    CrossedGroupAlgebra.IsCrossed (sectorGrade K G θ) (crossedEta K G θ) (conjAct K G θ) where

end GroupCrossedExplicit

section HandleCalculus

/-- Inner handle cocycle factor
$h_\theta(\alpha, \beta) = \theta(\alpha, \beta)\,\theta(\beta, \alpha)^{-1}\,\theta([\alpha,
\beta], \beta\alpha)^{-1} \in A$ measuring $u_\alpha u_\beta u_\alpha^* u_\beta^* =
h_\theta(\alpha, \beta)\,u_{[\alpha, \beta]}$. -/
@[expose]
def handleFactor {G A : Type*} [Group G] [Group A] (θ : G → G → A) (α β : G) : A :=
  θ α β * (θ β α)⁻¹ * (θ ⁅α, β⁆ (β * α))⁻¹

/-- Pointwise evaluation formula for `PaperLib.TwistedMonoidAlgebra.handleFactor`. -/
theorem handleFactor_apply {G A : Type*} [Group G] [Group A] (θ : G → G → A) (α β : G) :
    handleFactor θ α β = θ α β * (θ β α)⁻¹ * (θ ⁅α, β⁆ (β * α))⁻¹ := rfl

/-- Evaluating `handleFactor` at the trivial $2$-cochain $1 : G \to G \to A$ yields $1$. -/
@[simp, grind =] theorem handleFactor_one {G A : Type*} [Group G] [Group A] (α β : G) :
    handleFactor (1 : G → G → A) α β = 1 := by
  simp [handleFactor_apply]

/-- When $\alpha$ and $\beta$ commute (`Commute α β`) and $\theta(1, x) = 1$ for all $x \in G$,
$h_\theta(\alpha, \beta) = \theta(\alpha, \beta)\,\theta(\beta, \alpha)^{-1}$. -/
theorem handleFactor_of_commute {G A : Type*} [Group G] [Group A]
    {θ : G → G → A} (h1 : ∀ x : G, θ 1 x = 1) {α β : G} (hcomm : Commute α β) :
    handleFactor θ α β = θ α β * (θ β α)⁻¹ := by
  rw [handleFactor_apply, hcomm.commutator_eq, h1, inv_one, mul_one]

/-- When $\alpha$ and $\beta$ commute (`Commute α β`), $\theta(1, x) = 1$ for all $x \in G$, and
$\theta(\alpha, \beta) = \theta(\beta, \alpha)$, `handleFactor θ α β = 1`. -/
theorem handleFactor_eq_one_of_commute_of_symm {G A : Type*} [Group G] [Group A]
    {θ : G → G → A} (h1 : ∀ x : G, θ 1 x = 1) {α β : G} (hcomm : Commute α β)
    (hsymm : θ α β = θ β α) :
    handleFactor θ α β = 1 := by
  rw [handleFactor_of_commute h1 hcomm, hsymm, mul_inv_cancel]

/-- For a normalized multiplicative $2$-cocycle $\theta : G \to G \to A$ into a commutative
group $A$ satisfying `IsCrossedCommTwoCochain θ`, `handleFactor` agrees with
`PaperLib.groupCohomology.cohomologicalHandleFactor`. -/
theorem handleFactor_eq_cohomologicalHandleFactor_of_isCrossedComm {G A : Type*}
    [Group G] [CommGroup A] (θ : G → G → A) [hθ : groupCohomology.IsNormalizedTwoCocycle θ]
    [groupCohomology.IsCrossedCommTwoCochain θ] (α β : G) :
    handleFactor θ α β = groupCohomology.cohomologicalHandleFactor θ α β := by
  have hcomm1 : θ (β * α⁻¹ * β⁻¹) β = θ β α⁻¹ :=
    groupCohomology.IsCrossedCommTwoCochain.crossed_comm (θ := θ) α⁻¹ β
  have hcomm2 : θ (α * β * α⁻¹) α = θ α β :=
    groupCohomology.IsCrossedCommTwoCochain.crossed_comm (θ := θ) β α
  have hgrp1 : α * (β * α⁻¹ * β⁻¹) = ⁅α, β⁆ := by
    simp only [commutatorElement_def, mul_assoc]
  have hgrp2 : ⁅α, β⁆ * β = α * β * α⁻¹ := by
    rw [commutatorElement_def, inv_mul_cancel_right]
  have hcoc1 := hθ.mul_cocycle α (β * α⁻¹ * β⁻¹) β
  rw [hgrp1, inv_mul_cancel_right, hcomm1] at hcoc1
  have hcocA := hθ.mul_cocycle (α * β * α⁻¹) α α⁻¹
  rw [inv_mul_cancel_right, mul_inv_cancel, hθ.one_right, mul_one, hcomm2] at hcocA
  have hcocB := hθ.mul_cocycle α β α⁻¹
  rw [hcocA] at hcocB
  rw [← hcocB] at hcoc1
  have hcoc2 := hθ.mul_cocycle ⁅α, β⁆ β α
  rw [hgrp2, hcomm2] at hcoc2
  apply mul_right_cancel (b := θ ⁅α, β⁆ β)
  calc
    handleFactor θ α β * θ ⁅α, β⁆ β
        = θ ⁅α, β⁆ β * θ α β * (θ β α)⁻¹ * (θ ⁅α, β⁆ (β * α))⁻¹ := by
          rw [handleFactor_apply]; ac_rfl
    _ = θ β α * θ ⁅α, β⁆ (β * α) * (θ β α)⁻¹ * (θ ⁅α, β⁆ (β * α))⁻¹ := by rw [hcoc2]
    _ = 1 := by
          rw [mul_right_comm _ (θ ⁅α, β⁆ (β * α)) (θ β α)⁻¹, mul_inv_cancel, one_mul,
            mul_inv_cancel]
    _ = (θ α α⁻¹)⁻¹ * θ α α⁻¹ := (inv_mul_cancel _).symm
    _ = (θ α α⁻¹)⁻¹ * (θ α (β * α⁻¹ * β⁻¹) * θ ⁅α, β⁆ β) := by rw [← hcoc1]
    _ = groupCohomology.cohomologicalHandleFactor θ α β * θ ⁅α, β⁆ β := by
          rw [groupCohomology.cohomologicalHandleFactor_apply]; simp only [mul_assoc]

/-- Accumulated inner surface cocycle $\langle \theta, u \rangle \in A$ along a list of handle
holonomy pairs $u = [(\alpha_1, \beta_1), \dots, (\alpha_g, \beta_g)]$. -/
@[expose]
def surfaceCocycle {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) : List (G × G) → A
  | [] => 1
  | (α, β) :: rest =>
      handleFactor θ α β * surfaceCocycle θ rest *
        θ ⁅α, β⁆ (groupCohomology.totalCommutatorHolonomy rest)

/-- Empty handle list evaluates to $1$ under `surfaceCocycle`. -/
@[simp, grind =] theorem surfaceCocycle_nil {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) :
    surfaceCocycle θ [] = 1 := rfl

/-- Recursive step of `surfaceCocycle` when prepending a handle pair $(\alpha, \beta)$. -/
@[simp, grind =] theorem surfaceCocycle_cons {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) (α β : G) (rest : List (G × G)) :
    surfaceCocycle θ ((α, β) :: rest) =
      handleFactor θ α β * surfaceCocycle θ rest *
        θ ⁅α, β⁆ (groupCohomology.totalCommutatorHolonomy rest) := rfl

/-- Evaluating `surfaceCocycle` at the trivial $2$-cochain $1 : G \to G \to A$ yields $1$ for
every handle holonomy list. -/
@[simp, grind =] theorem surfaceCocycle_one {G A : Type*} [Group G] [CommGroup A]
    (hol : List (G × G)) :
    surfaceCocycle (1 : G → G → A) hol = 1 := by
  induction hol with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨α, β⟩; simp [ih]

/-- Along `List.replicate g (1, 1)`, any $2$-cochain $\theta : G \to G \to A$ with
$\theta(1, 1) = 1$ evaluates to $1$ under `surfaceCocycle`. -/
theorem surfaceCocycle_replicate_one_of_apply_one {G A : Type*} [Group G] [CommGroup A]
    {θ : G → G → A} (h11 : θ 1 1 = 1) (g : ℕ) :
    surfaceCocycle θ (List.replicate g ((1 : G), (1 : G))) = 1 := by
  induction g with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih, handleFactor_apply, h11]

/-- Along `List.replicate g (1, 1)`, any normalized multiplicative $2$-cocycle evaluates to $1$
under `surfaceCocycle`. -/
theorem surfaceCocycle_replicate_one {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) [hθ : groupCohomology.IsNormalizedTwoCocycle θ] (g : ℕ) :
    surfaceCocycle θ (List.replicate g ((1 : G), (1 : G))) = 1 :=
  surfaceCocycle_replicate_one_of_apply_one (hθ.one_left 1) g

/-- Along `List.replicate g (1, 1)`, any normalized factor set `TauCeti.IsFactorSet θ` evaluates
to $1$ under `surfaceCocycle`. -/
theorem surfaceCocycle_replicate_one_of_isFactorSet {K G : Type*} [CommSemiring K] [Group G]
    (θ : G → G → Kˣ) [IsFactorSet θ] (g : ℕ) :
    surfaceCocycle θ (List.replicate g ((1 : G), (1 : G))) = 1 :=
  surfaceCocycle_replicate_one_of_apply_one (IsFactorSet.one_left (α := θ) 1) g

/-- On a single commuting handle pair $[(\alpha, \beta)]$, any $2$-cochain $\theta : G \to G \to A$
with $\theta(1, x) = 1$ evaluates under `surfaceCocycle` to
$\theta(\alpha, \beta)\,\theta(\beta, \alpha)^{-1}$. -/
theorem surfaceCocycle_singleton_of_commute_of_one_left {G A : Type*} [Group G] [CommGroup A]
    {θ : G → G → A} (h1 : ∀ x : G, θ 1 x = 1) {α β : G} (hcomm : Commute α β) :
    surfaceCocycle θ [(α, β)] = θ α β * (θ β α)⁻¹ := by
  rw [surfaceCocycle_cons, surfaceCocycle_nil, groupCohomology.totalCommutatorHolonomy_nil,
    handleFactor_of_commute h1 hcomm, hcomm.commutator_eq, h1 1, mul_one, mul_one]

/-- On a single commuting handle pair $[(\alpha, \beta)]$, any normalized multiplicative $2$-cocycle
evaluates under `surfaceCocycle` to $\theta(\alpha, \beta)\,\theta(\beta, \alpha)^{-1}$. -/
theorem surfaceCocycle_singleton_of_commute {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) [hθ : groupCohomology.IsNormalizedTwoCocycle θ]
    {α β : G} (hcomm : Commute α β) :
    surfaceCocycle θ [(α, β)] = θ α β * (θ β α)⁻¹ :=
  surfaceCocycle_singleton_of_commute_of_one_left hθ.one_left hcomm

/-- On a single commuting handle pair $[(\alpha, \beta)]$, any normalized factor set
`TauCeti.IsFactorSet θ` evaluates under `surfaceCocycle` to
$\theta(\alpha, \beta)\,\theta(\beta, \alpha)^{-1}$. -/
theorem surfaceCocycle_singleton_of_commute_of_isFactorSet {K G : Type*} [CommSemiring K] [Group G]
    (θ : G → G → Kˣ) [IsFactorSet θ] {α β : G} (hcomm : Commute α β) :
    surfaceCocycle θ [(α, β)] = θ α β * (θ β α)⁻¹ :=
  surfaceCocycle_singleton_of_commute_of_one_left (IsFactorSet.one_left (α := θ)) hcomm

/-- Concatenation law for `surfaceCocycle` along any normalized multiplicative $2$-cocycle
$\theta : G \to G \to A$. -/
theorem surfaceCocycle_append {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) [hθ : groupCohomology.IsNormalizedTwoCocycle θ] (l₁ l₂ : List (G × G)) :
    surfaceCocycle θ (l₁ ++ l₂) =
      surfaceCocycle θ l₁ * surfaceCocycle θ l₂ *
        θ (groupCohomology.totalCommutatorHolonomy l₁)
          (groupCohomology.totalCommutatorHolonomy l₂) := by
  induction l₁ with
  | nil => simp [hθ.one_left]
  | cons p rest ih =>
    rcases p with ⟨α, β⟩
    simp only [List.cons_append, surfaceCocycle_cons,
      groupCohomology.totalCommutatorHolonomy_cons, ih,
      groupCohomology.totalCommutatorHolonomy_append]
    have hcoc := hθ.mul_cocycle ⁅α, β⁆ (groupCohomology.totalCommutatorHolonomy rest)
      (groupCohomology.totalCommutatorHolonomy l₂)
    calc
      handleFactor θ α β *
          (surfaceCocycle θ rest * surfaceCocycle θ l₂ *
            θ (groupCohomology.totalCommutatorHolonomy rest)
              (groupCohomology.totalCommutatorHolonomy l₂)) *
          θ ⁅α, β⁆
            (groupCohomology.totalCommutatorHolonomy rest *
              groupCohomology.totalCommutatorHolonomy l₂)
        = handleFactor θ α β * surfaceCocycle θ rest * surfaceCocycle θ l₂ *
            (θ (groupCohomology.totalCommutatorHolonomy rest)
                (groupCohomology.totalCommutatorHolonomy l₂) *
              θ ⁅α, β⁆
                (groupCohomology.totalCommutatorHolonomy rest *
                  groupCohomology.totalCommutatorHolonomy l₂)) := by
            ac_rfl
      _ = handleFactor θ α β * surfaceCocycle θ rest * surfaceCocycle θ l₂ *
            (θ ⁅α, β⁆ (groupCohomology.totalCommutatorHolonomy rest) *
              θ (⁅α, β⁆ * groupCohomology.totalCommutatorHolonomy rest)
                (groupCohomology.totalCommutatorHolonomy l₂)) := by
            rw [← hcoc]
      _ = handleFactor θ α β * surfaceCocycle θ rest *
            θ ⁅α, β⁆ (groupCohomology.totalCommutatorHolonomy rest) * surfaceCocycle θ l₂ *
            θ (⁅α, β⁆ * groupCohomology.totalCommutatorHolonomy rest)
              (groupCohomology.totalCommutatorHolonomy l₂) := by
            ac_rfl

/-- Concatenation formula for `surfaceCocycle` for any normalized factor set
`TauCeti.IsFactorSet θ`. -/
theorem surfaceCocycle_append_of_isFactorSet {K G : Type*} [CommSemiring K] [Group G]
    (θ : G → G → Kˣ) [IsFactorSet θ] (l₁ l₂ : List (G × G)) :
    surfaceCocycle θ (l₁ ++ l₂) =
      surfaceCocycle θ l₁ * surfaceCocycle θ l₂ *
        θ (groupCohomology.totalCommutatorHolonomy l₁)
          (groupCohomology.totalCommutatorHolonomy l₂) := by
  let _ : groupCohomology.IsNormalizedTwoCocycle θ :=
    (groupCohomology.isNormalizedTwoCocycle_iff_isFactorSet θ).mpr inferInstance
  exact surfaceCocycle_append θ l₁ l₂

/-- For a normalized multiplicative $2$-cocycle $\theta : G \to G \to A$ satisfying
`IsCrossedCommTwoCochain θ`, `surfaceCocycle θ u` agrees with
`PaperLib.groupCohomology.surfaceCocyclePairing θ u`. -/
theorem surfaceCocycle_eq_surfaceCocyclePairing_of_isCrossedComm {G A : Type*}
    [Group G] [CommGroup A] (θ : G → G → A) [groupCohomology.IsNormalizedTwoCocycle θ]
    [groupCohomology.IsCrossedCommTwoCochain θ] (u : List (G × G)) :
    surfaceCocycle θ u = groupCohomology.surfaceCocyclePairing θ u := by
  induction u with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨α, β⟩
    rw [surfaceCocycle_cons, groupCohomology.surfaceCocyclePairing_cons, ih,
      handleFactor_eq_cohomologicalHandleFactor_of_isCrossedComm]

variable (K G : Type*) [CommSemiring K] [Group G] (θ : G → G → Kˣ) [IsFactorSet θ]

/-- Single-handle element $H_\theta(\alpha, \beta) = u_\alpha \cdot \varphi_\beta(u_\alpha^*)$. -/
noncomputable def handleElem (α β : G) : twistedMonoidAlgebra K G θ :=
  of α * conjAct K G θ β (dualOf θ α)

/-- Definitional unfolding of `handleElem`. -/
theorem handleElem_def (α β : G) :
    handleElem K G θ α β = of α * conjAct K G θ β (dualOf θ α) := by rfl

/-- Multiplicative commutator form of the single-handle element:
$H_\theta(\alpha, \beta) = u_\alpha u_\beta u_\alpha^* u_\beta^*$. -/
theorem handleElem_eq_mul_dualOf (α β : G) :
    handleElem K G θ α β = of α * of β * dualOf θ α * dualOf θ β := by
  rw [handleElem_def, conjAct_apply, ← mul_assoc, ← mul_assoc]

/-- Single-handle commutator formula $H_\theta(\alpha, \beta) = h_\theta(\alpha, \beta)\,
u_{[\alpha, \beta]}$. -/
theorem handleElem_eq_smul_of (α β : G) :
    handleElem K G θ α β = ((handleFactor θ α β : Kˣ) : K) • of ⁅α, β⁆ := by
  have hcomm_mul : ⁅α, β⁆ * (β * α) = α * β := by
    rw [commutatorElement_def, mul_assoc (α * β * α⁻¹), inv_mul_cancel_left,
      inv_mul_cancel_right]
  have hX : handleElem K G θ α β * (of β * of α) = (θ α β : K) • of (α * β) := by
    rw [handleElem_eq_mul_dualOf]
    simp only [mul_assoc]
    rw [← mul_assoc (dualOf θ β), dualOf_mul_of_self, one_mul, dualOf_mul_of_self, mul_one,
      of_mul_of]
  have hY : ((handleFactor θ α β : Kˣ) : K) • (of ⁅α, β⁆ : twistedMonoidAlgebra K G θ) *
      (of β * of α) = (θ α β : K) • of (α * β) := by
    rw [smul_mul_assoc, of_mul_of, mul_smul_comm, of_mul_of, hcomm_mul, smul_smul, smul_smul,
      ← Units.val_mul, ← Units.val_mul, handleFactor_apply,
      mul_right_comm (θ α β * (θ β α)⁻¹), inv_mul_cancel_right, inv_mul_cancel_right]
  have hinv : (of β * of α : twistedMonoidAlgebra K G θ) * (dualOf θ α * dualOf θ β) = 1 := by
    rw [mul_assoc (of β), ← mul_assoc (of α), of_mul_dualOf_self, one_mul, of_mul_dualOf_self]
  calc handleElem K G θ α β
      = handleElem K G θ α β * ((of β * of α) * (dualOf θ α * dualOf θ β)) := by
        rw [hinv, mul_one]
    _ = (handleElem K G θ α β * (of β * of α)) * (dualOf θ α * dualOf θ β) := (mul_assoc ..).symm
    _ = (((handleFactor θ α β : Kˣ) : K) • of ⁅α, β⁆ * (of β * of α)) *
          (dualOf θ α * dualOf θ β) := by rw [hX, hY]
    _ = ((handleFactor θ α β : Kˣ) : K) • of ⁅α, β⁆ *
          ((of β * of α) * (dualOf θ α * dualOf θ β)) := mul_assoc ..
    _ = ((handleFactor θ α β : Kˣ) : K) • of ⁅α, β⁆ := by rw [hinv, mul_one]

/-- On commuting holonomy pairs ($\alpha\beta = \beta\alpha$), the single-handle element reduces
to $\theta(\alpha, \beta)\,\theta(\beta, \alpha)^{-1}\,1$. -/
theorem handleElem_of_commute {α β : G} (hcomm : Commute α β) :
    handleElem K G θ α β = ((θ α β * (θ β α)⁻¹ : Kˣ) : K) • 1 := by
  rw [handleElem_eq_smul_of, handleFactor_of_commute (IsFactorSet.one_left (α := θ)) hcomm,
    hcomm.commutator_eq, of_one]

/-- Inductive $g$-handle product element $W_\theta(u) \in K_\theta[G]$ along a handle holonomy list
$u = [(\alpha_1, \beta_1), \dots, (\alpha_g, \beta_g)]$. -/
noncomputable def multiHandleElem : List (G × G) → twistedMonoidAlgebra K G θ
  | [] => of 1
  | (α, β) :: v => handleElem K G θ α β * multiHandleElem v

/-- The multi-handle element of the empty handle list is $1$. -/
@[simp, grind =] theorem multiHandleElem_nil : multiHandleElem K G θ [] = 1 := by exact of_one

/-- Recursive expansion of `multiHandleElem` on a cons handle list. -/
@[simp, grind =] theorem multiHandleElem_cons (α β : G) (v : List (G × G)) :
    multiHandleElem K G θ ((α, β) :: v) =
      handleElem K G θ α β * multiHandleElem K G θ v := by rfl

/-- Multi-handle evaluation formula $W_\theta(u) = \langle \theta, u \rangle\,u_{\gamma(u)}$. -/
theorem multiHandleElem_eq_smul_of (u : List (G × G)) :
    multiHandleElem K G θ u =
      ((surfaceCocycle θ u : Kˣ) : K) •
        of (groupCohomology.totalCommutatorHolonomy u) := by
  induction u with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨α, β⟩
    rw [multiHandleElem_cons, handleElem_eq_smul_of, ih, smul_mul_assoc, mul_smul_comm, of_mul_of,
      smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, surfaceCocycle_cons,
      groupCohomology.totalCommutatorHolonomy_cons]

/-- Every multi-handle product $W_\theta(u)$ lies in the sector of degree $\gamma(u)$. -/
theorem multiHandleElem_mem_sectorGrade (u : List (G × G)) :
    multiHandleElem K G θ u ∈ sectorGrade K G θ (groupCohomology.totalCommutatorHolonomy u) := by
  rw [multiHandleElem_eq_smul_of]; exact smul_of_mem_sectorGrade _ _

/-- Concatenating handle lists multiplies multi-handle elements:
$W_\theta(u \mathbin{+\!\!+} v) = W_\theta(u) \cdot W_\theta(v)$. -/
@[simp, grind =] theorem multiHandleElem_append (u v : List (G × G)) :
    multiHandleElem K G θ (u ++ v) = multiHandleElem K G θ u * multiHandleElem K G θ v := by
  induction u with
  | nil => simp
  | cons p rest ih => rcases p with ⟨α, β⟩; simp [ih, mul_assoc]

end HandleCalculus

section UntwistedSemiring

variable (K G : Type*) [CommSemiring K] [Monoid G]

/-- `monoidAlgebraEquiv` preserves basis coordinates between $K_1[G]$ and `MonoidAlgebra K G`. -/
theorem coeff_eq_monoidAlgebraEquiv_coeff (x : twistedMonoidAlgebra K G 1) (α : G) :
    (monoidAlgebraEquiv K G x).coeff α = coeff x α := by
  have hlin :
      ((FunLike.evalLinearMap K (G →₀ K) α).comp
          (_root_.MonoidAlgebra.coeffLinearEquiv K).toLinearMap) ∘ₗ
        (monoidAlgebraEquiv K G).toLinearMap =
      (basis K G 1).coord α :=
    (basis K G 1).ext fun γ ↦ by
      classical
      change (monoidAlgebraEquiv K G (basis K G 1 γ)).coeff α = coeff (basis K G 1 γ) α
      rw [basis_apply, monoidAlgebraEquiv_of, coeff_of, _root_.MonoidAlgebra.coeff_single,
        Finsupp.single_apply, eq_comm (a := α)]
  exact LinearMap.congr_fun hlin x

/-- `monoidAlgebraEquiv` maps `(K₁[G])_α` onto `PaperLib.MonoidAlgebra.sectorGrade G K α`. -/
theorem map_sectorGrade_monoidAlgebraEquiv (α : G) :
    (sectorGrade K G 1 α).map (monoidAlgebraEquiv K G).toLinearMap =
      MonoidAlgebra.sectorGrade G K α := by
  ext y
  simp only [Submodule.mem_map, mem_sectorGrade_iff, AlgEquiv.toLinearMap_apply,
    MonoidAlgebra.mem_sectorGrade_iff]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, by
      rw [map_smul, monoidAlgebraEquiv_of, _root_.MonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c • of α, ⟨c, rfl⟩, by
      rw [map_smul, monoidAlgebraEquiv_of, _root_.MonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]⟩

end UntwistedSemiring

section UntwistedRingGroup

variable (K G : Type*) [CommRing K] [Group G]

/-- `monoidAlgebraEquiv` intertwines `crossedEta K G 1` with
`PaperLib.MonoidAlgebra.crossedEta`. -/
theorem monoidAlgebra_crossedEta_monoidAlgebraEquiv (x y : twistedMonoidAlgebra K G 1) :
    MonoidAlgebra.crossedEta G K (monoidAlgebraEquiv K G x) (monoidAlgebraEquiv K G y) =
      crossedEta K G 1 x y := by
  rw [MonoidAlgebra.crossedEta_apply, ← map_mul, coeff_eq_monoidAlgebraEquiv_coeff,
    crossedEta_apply]

/-- `monoidAlgebraEquiv` is equivariant with respect to `conjAct` and
`PaperLib.MonoidAlgebra.conjAct`. -/
theorem monoidAlgebraEquiv_conjAct (β : G) (x : twistedMonoidAlgebra K G 1) :
    monoidAlgebraEquiv K G (conjAct K G 1 β x) =
      MonoidAlgebra.conjAct G K β (monoidAlgebraEquiv K G x) :=
  AlgHom.congr_fun (algHom_ext fun α ↦ by simp :
    (monoidAlgebraEquiv K G).toAlgHom.comp (conjAct K G 1 β) =
      (MonoidAlgebra.conjAct G K β).comp (monoidAlgebraEquiv K G).toAlgHom) x

end UntwistedRingGroup

end TwistedMonoidAlgebra

namespace CrossedGroupAlgebra

section CohomologicalCrossedAlgebra

variable (K G : Type*) [CommRing K] [Group G]

/-- Turaev's cohomological crossed $G$-algebra $K_\theta[G]$ on `TauCeti.twistedMonoidAlgebra K G θ`
associated with any normalized factor set $\theta : G \to G \to K^\times$. -/
noncomputable def twistedGroupAlgebra (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ] :
    CrossedGroupAlgebra G K (TauCeti.twistedMonoidAlgebra K G θ) :=
  mkOfClass (TwistedMonoidAlgebra.sectorGrade K G θ)
    (TwistedMonoidAlgebra.crossedEta K G θ)
    (TwistedMonoidAlgebra.conjAct K G θ)

/-- The grading of `twistedGroupAlgebra K G θ` is `sectorGrade K G θ`. -/
@[simp, grind =] theorem twistedGroupAlgebra_grade (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ] :
    (twistedGroupAlgebra K G θ).grade = TwistedMonoidAlgebra.sectorGrade K G θ := by rfl

/-- The Frobenius form of `twistedGroupAlgebra K G θ` is `crossedEta K G θ`. -/
@[simp, grind =] theorem twistedGroupAlgebra_eta (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ] :
    (twistedGroupAlgebra K G θ).eta = TwistedMonoidAlgebra.crossedEta K G θ := by rfl

/-- The $G$-action of `twistedGroupAlgebra K G θ` is `conjAct K G θ`. -/
@[simp, grind =] theorem twistedGroupAlgebra_act (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ] :
    (twistedGroupAlgebra K G θ).act = TwistedMonoidAlgebra.conjAct K G θ := by rfl

/-- Definitional unfolding of `twistedGroupAlgebra`. -/
theorem twistedGroupAlgebra_def (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ] :
    twistedGroupAlgebra K G θ =
      mkOfClass (TwistedMonoidAlgebra.sectorGrade K G θ)
        (TwistedMonoidAlgebra.crossedEta K G θ)
        (TwistedMonoidAlgebra.conjAct K G θ) := by rfl

/-- The Frobenius trace of `twistedGroupAlgebra K G θ` extracts the neutral coordinate $x_1$. -/
theorem twistedGroupAlgebra_trace_apply (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ]
    (x : TauCeti.twistedMonoidAlgebra K G θ) :
    (twistedGroupAlgebra K G θ).trace x = TwistedMonoidAlgebra.coeff x 1 := by simp

/-- The homogeneous sectors of `twistedGroupAlgebra K G θ` span $K_\theta[G]$. -/
theorem iSup_twistedGroupAlgebra_grade (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ] :
    ⨆ α : G, (twistedGroupAlgebra K G θ).grade α = ⊤ := by
  rw [twistedGroupAlgebra_grade]
  exact TwistedMonoidAlgebra.iSup_sectorGrade K G θ

/-- Every cohomological crossed $G$-algebra `twistedGroupAlgebra K G θ` is nondegenerate. -/
instance instIsNondegenerateTwistedGroupAlgebra (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ] :
    (twistedGroupAlgebra K G θ).IsNondegenerate :=
  ⟨by rw [twistedGroupAlgebra_eta]; exact TwistedMonoidAlgebra.nondegenerate_crossedEta K G θ⟩

/-- Untwisted specialization $K_1[G]$ of `twistedGroupAlgebra` at $\theta \equiv 1$. -/
noncomputable abbrev untwistedTwistedGroupAlgebra :
    CrossedGroupAlgebra G K (TauCeti.twistedMonoidAlgebra K G 1) :=
  twistedGroupAlgebra K G 1

/-- `monoidAlgebraEquiv` maps sectors of $K_1[G]$ onto those of
`PaperLib.CrossedGroupAlgebra.monoidAlgebra`. -/
theorem untwistedTwistedGroupAlgebra_grade_map (α : G) :
    ((untwistedTwistedGroupAlgebra K G).grade α).map
        (TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv K G).toLinearMap =
      (monoidAlgebra G K).grade α := by
  rw [twistedGroupAlgebra_grade, monoidAlgebra_grade]
  exact TwistedMonoidAlgebra.map_sectorGrade_monoidAlgebraEquiv K G α

/-- `monoidAlgebraEquiv` identifies the Frobenius forms of $K_1[G]$ and $K[G]$. -/
theorem monoidAlgebra_eta_monoidAlgebraEquiv (x y : TauCeti.twistedMonoidAlgebra K G 1) :
    (monoidAlgebra G K).eta (TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv K G x)
        (TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv K G y) =
      (untwistedTwistedGroupAlgebra K G).eta x y := by
  rw [monoidAlgebra_eta, twistedGroupAlgebra_eta]
  exact TwistedMonoidAlgebra.monoidAlgebra_crossedEta_monoidAlgebraEquiv K G x y

/-- `monoidAlgebraEquiv` identifies the Frobenius traces of $K_1[G]$ and $K[G]$. -/
theorem monoidAlgebra_trace_monoidAlgebraEquiv (x : TauCeti.twistedMonoidAlgebra K G 1) :
    (monoidAlgebra G K).trace (TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv K G x) =
      (untwistedTwistedGroupAlgebra K G).trace x := by
  simpa using monoidAlgebra_eta_monoidAlgebraEquiv K G x 1

/-- `monoidAlgebraEquiv` intertwines the conjugation $G$-actions of $K_1[G]$ and $K[G]$. -/
theorem monoidAlgebraEquiv_untwistedTwistedGroupAlgebra_act (β : G)
    (x : TauCeti.twistedMonoidAlgebra K G 1) :
    TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv K G
        ((untwistedTwistedGroupAlgebra K G).act β x) =
      (monoidAlgebra G K).act β (TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv K G x) := by
  rw [twistedGroupAlgebra_act, monoidAlgebra_act]
  exact TwistedMonoidAlgebra.monoidAlgebraEquiv_conjAct K G β x

/-- Over any nontrivial commutative ring $K$, the $(0, 0)$-rescaled binary product
$K_1[G] \times K_1[G]$ fails `PaperLib.CrossedGroupAlgebra.IsNondegenerate`. -/
theorem not_isNondegenerate_untwistedTwistedGroupAlgebra_prod_zero [Nontrivial K] :
    ¬ ((untwistedTwistedGroupAlgebra K G).prod
      (untwistedTwistedGroupAlgebra K G) 0 0).IsNondegenerate :=
  not_isNondegenerate_prod_zero_left
    (untwistedTwistedGroupAlgebra K G) (untwistedTwistedGroupAlgebra K G) 0

end CohomologicalCrossedAlgebra

section MonodromySelectionRule

variable {K G : Type*} [CommRing K] [Group G] (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ]

/-- Monodromy selection rule (off-neutral case): when $\gamma(u) \ne 1_G$, $\varepsilon(W_\theta(u))
= 0$. -/
theorem twistedGroupAlgebra_trace_multiHandleElem_of_ne_one {u : List (G × G)}
    (h : groupCohomology.totalCommutatorHolonomy u ≠ 1) :
    (twistedGroupAlgebra K G θ).trace (TwistedMonoidAlgebra.multiHandleElem K G θ u) = 0 :=
  (twistedGroupAlgebra K G θ).trace_eq_zero_of_ne_one
    (by
      rw [twistedGroupAlgebra_grade]
      exact TwistedMonoidAlgebra.multiHandleElem_mem_sectorGrade K G θ u) h

/-- Monodromy selection rule (flat-boundary case): when $\gamma(u) = 1_G$,
$\varepsilon(W_\theta(u)) = \langle \theta, u \rangle$. -/
theorem twistedGroupAlgebra_trace_multiHandleElem_of_eq_one {u : List (G × G)}
    (h : groupCohomology.totalCommutatorHolonomy u = 1) :
    (twistedGroupAlgebra K G θ).trace (TwistedMonoidAlgebra.multiHandleElem K G θ u) =
      ((TwistedMonoidAlgebra.surfaceCocycle θ u : Kˣ) : K) := by
  rw [twistedGroupAlgebra_trace_apply, TwistedMonoidAlgebra.multiHandleElem_eq_smul_of, h,
    TauCeti.TwistedMonoidAlgebra.of_one, TwistedMonoidAlgebra.coeff_smul,
    TwistedMonoidAlgebra.coeff_one_self, mul_one]

/-- Piecewise monodromy selection formula for `(twistedGroupAlgebra K G θ).trace` on
$W_\theta(u)$. -/
theorem twistedGroupAlgebra_trace_multiHandleElem [DecidableEq G] (u : List (G × G)) :
    (twistedGroupAlgebra K G θ).trace (TwistedMonoidAlgebra.multiHandleElem K G θ u) =
      if groupCohomology.totalCommutatorHolonomy u = 1 then
        ((TwistedMonoidAlgebra.surfaceCocycle θ u : Kˣ) : K)
      else 0 := by
  split_ifs with h
  · exact twistedGroupAlgebra_trace_multiHandleElem_of_eq_one θ h
  · exact twistedGroupAlgebra_trace_multiHandleElem_of_ne_one θ h

end MonodromySelectionRule

section BundleVerlindeFormula

variable {K G S : Type*} [CommRing K] [Group G] [Fintype S]

/-- Principal-$G$-bundle HQFT Verlinde partition function $Z_{\mathrm{HQFT}}(\theta, \lambda, u) \in
K$ associated with normalized factor sets $\{\theta_s\}_{s \in S}$, unit weights
$\lambda : S \to K^\times$, and handle holonomy sequence $u$, defined as the Frobenius trace on the
$\lambda$-rescaled direct sum $\prod_{s \in S} K_{\theta_s}[G]$ evaluated at
$((\lambda_s^{-1})^{\lvert u \rvert} W_{\theta_s}(u))_{s \in S}$. -/
noncomputable def bundleVerlindePartition (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) (u : List (G × G)) : K :=
  (CrossedGroupAlgebra.pi (fun s ↦ twistedGroupAlgebra K G (θ s))
    (fun s ↦ (lam s : K))).trace
    (fun s ↦ (((lam s)⁻¹ : Kˣ) : K) ^ u.length •
      TwistedMonoidAlgebra.multiHandleElem K G (θ s) u)

/-- Definitional unfolding of `bundleVerlindePartition`. -/
theorem bundleVerlindePartition_def (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) (u : List (G × G)) :
    bundleVerlindePartition θ lam u =
      (CrossedGroupAlgebra.pi (fun s ↦ twistedGroupAlgebra K G (θ s))
        (fun s ↦ (lam s : K))).trace
        (fun s ↦ (((lam s)⁻¹ : Kˣ) : K) ^ u.length •
          TwistedMonoidAlgebra.multiHandleElem K G (θ s) u) := by rfl

/-- Direct-sum sector expansion of `bundleVerlindePartition` into weighted single-sector traces. -/
theorem bundleVerlindePartition_eq_sum_trace (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) (u : List (G × G)) :
    bundleVerlindePartition θ lam u =
      ∑ s : S, (lam s : K) * (((lam s)⁻¹ : Kˣ) : K) ^ u.length *
        (twistedGroupAlgebra K G (θ s)).trace
          (TwistedMonoidAlgebra.multiHandleElem K G (θ s) u) := by
  rw [bundleVerlindePartition_def, pi_trace_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_eq_mul, mul_assoc]

/-- Twisted HQFT Verlinde formula in the flat-monodromy sector ($\gamma(u) = 1_G$):
$Z_{\mathrm{HQFT}}(\theta, \lambda, u) = \sum_{s \in S} \lambda_s (\lambda_s^{-1})^g \langle
\theta_s, u \rangle$. -/
theorem bundleVerlindePartition_of_eq_one (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)]
    (lam : S → Kˣ) {u : List (G × G)} (h : groupCohomology.totalCommutatorHolonomy u = 1) :
    bundleVerlindePartition θ lam u =
      ∑ s : S, (lam s : K) * (((lam s)⁻¹ : Kˣ) : K) ^ u.length *
        ((TwistedMonoidAlgebra.surfaceCocycle (θ s) u : Kˣ) : K) := by
  rw [bundleVerlindePartition_eq_sum_trace]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [twistedGroupAlgebra_trace_multiHandleElem_of_eq_one (θ s) h]

/-- Twisted HQFT Verlinde vanishing rule for obstructed monodromy ($\gamma(u) \ne 1_G$). -/
theorem bundleVerlindePartition_of_ne_one (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)]
    (lam : S → Kˣ) {u : List (G × G)} (h : groupCohomology.totalCommutatorHolonomy u ≠ 1) :
    bundleVerlindePartition θ lam u = 0 := by
  rw [bundleVerlindePartition_eq_sum_trace]
  exact Finset.sum_eq_zero fun s _ ↦ by
    rw [twistedGroupAlgebra_trace_multiHandleElem_of_ne_one (θ s) h, mul_zero]

/-- Piecewise closed-form principal-$G$-bundle HQFT Verlinde formula. -/
theorem bundleVerlindePartition_eq [DecidableEq G] (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) (u : List (G × G)) :
    bundleVerlindePartition θ lam u =
      if groupCohomology.totalCommutatorHolonomy u = 1 then
        ∑ s : S, (lam s : K) * (((lam s)⁻¹ : Kˣ) : K) ^ u.length *
          ((TwistedMonoidAlgebra.surfaceCocycle (θ s) u : Kˣ) : K)
      else 0 := by
  split_ifs with h
  · exact bundleVerlindePartition_of_eq_one θ lam h
  · exact bundleVerlindePartition_of_ne_one θ lam h

/-- At trivial $2$-cocycles $\theta_s \equiv 1$, any flat-monodromy handle list ($\gamma(u) = 1_G$)
reduces `bundleVerlindePartition` to
`PaperLib.ExtendedFrobeniusAlgebra.verlindePartition lam u.length`. -/
theorem bundleVerlindePartition_one_of_eq_one (lam : S → Kˣ) {u : List (G × G)}
    (h : groupCohomology.totalCommutatorHolonomy u = 1) :
    bundleVerlindePartition (fun _ : S ↦ (1 : G → G → Kˣ)) lam u =
      ExtendedFrobeniusAlgebra.verlindePartition lam u.length := by
  rw [bundleVerlindePartition_of_eq_one _ lam h, ExtendedFrobeniusAlgebra.verlindePartition_apply]
  simp

/-- Trivial-bundle specialization: along `List.replicate g (1, 1)`, `bundleVerlindePartition`
recovers `PaperLib.ExtendedFrobeniusAlgebra.verlindePartition lam g`. -/
theorem bundleVerlindePartition_replicate_one (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) (g : ℕ) :
    bundleVerlindePartition θ lam (List.replicate g ((1 : G), (1 : G))) =
      ExtendedFrobeniusAlgebra.verlindePartition lam g := by
  have hhol := groupCohomology.totalCommutatorHolonomy_replicate_one (G := G) g
  rw [bundleVerlindePartition_of_eq_one θ lam hhol,
    ExtendedFrobeniusAlgebra.verlindePartition_apply, List.length_replicate]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [TwistedMonoidAlgebra.surfaceCocycle_replicate_one_of_isFactorSet (θ s) g, Units.val_one,
      mul_one]

/-- Commuting-torus specialization: for commuting holonomies (`Commute α β`), the genus-$1$
partition function evaluates to
$\sum_{s \in S} \theta_s(\alpha, \beta)\,\theta_s(\beta, \alpha)^{-1}$. -/
theorem bundleVerlindePartition_singleton_of_commute (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) {α β : G} (hcomm : Commute α β) :
    bundleVerlindePartition θ lam [(α, β)] = ∑ s : S, ((θ s α β * (θ s β α)⁻¹ : Kˣ) : K) := by
  rw [bundleVerlindePartition_of_eq_one θ lam
      (groupCohomology.totalCommutatorHolonomy_singleton_of_commute hcomm)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [List.length_singleton, pow_one,
    TwistedMonoidAlgebra.surfaceCocycle_singleton_of_commute_of_isFactorSet (θ s) hcomm,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Symmetric commuting-torus specialization: when $\theta_s(\alpha, \beta) = \theta_s(\beta,
\alpha)$ for every $s \in S$ and $\alpha\beta = \beta\alpha$, the genus-$1$ partition function
reduces to $\lvert S \rvert \cdot 1_K$. -/
theorem bundleVerlindePartition_singleton_of_commute_of_symm (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) {α β : G} (hcomm : Commute α β)
    (hsymm : ∀ s : S, θ s α β = θ s β α) :
    bundleVerlindePartition θ lam [(α, β)] = (Fintype.card S : K) := by
  rw [bundleVerlindePartition_singleton_of_commute θ lam hcomm]
  trans ∑ _s : S, (1 : K)
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [hsymm s, mul_inv_cancel, Units.val_one]
  · simp

end BundleVerlindeFormula

section BundleVerlindeCommGroup

variable {K G S : Type*} [CommRing K] [CommGroup G] [Fintype S]

/-- Abelian genus-$1$ torus specialization: over any commutative group $G$,
`bundleVerlindePartition θ lam [(α, β)]` equals
$\sum_{s \in S} \theta_s(\alpha, \beta)\,\theta_s(\beta, \alpha)^{-1}$. -/
theorem bundleVerlindePartition_singleton_of_commGroup (θ : S → G → G → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) (α β : G) :
    bundleVerlindePartition θ lam [(α, β)] = ∑ s : S, ((θ s α β * (θ s β α)⁻¹ : Kˣ) : K) :=
  bundleVerlindePartition_singleton_of_commute θ lam (Commute.all α β)

end BundleVerlindeCommGroup

section NonVacuityChecks

private def v4Sign (x : ZMod 2) : ℤˣ := if x = 1 then -1 else 1

private def v4Cocycle (g₁ g₂ : Multiplicative (ZMod 2 × ZMod 2)) : ℤˣ :=
  if g₁.toAdd.2 = 1 ∧ g₂.toAdd.1 = 1 then -1 else 1

private lemma isFactorSet_v4Cocycle : TauCeti.IsFactorSet v4Cocycle where
  cocycle g₁ g₂ g₃ := by
    have hmul (x y : Multiplicative (ZMod 2 × ZMod 2)) :
        v4Cocycle x y = v4Sign (x.toAdd.2 * y.toAdd.1) := by
      have hm : ∀ b a : ZMod 2, (b = 1 ∧ a = 1) ↔ b * a = 1 := by decide
      simp only [v4Cocycle, v4Sign, hm]
    have hsign : ∀ x y : ZMod 2, v4Sign (x + y) = v4Sign x * v4Sign y := by decide
    have halg : ∀ a b c d : ZMod 2, (a + c) * d + a * b = c * d + a * (b + d) := by decide
    simp only [hmul, toAdd_mul, Prod.fst_add, Prod.snd_add, ← hsign]
    congr 1
    exact halg _ _ _ _
  one_left g := by simp [v4Cocycle]

example :
    groupCohomology.cyclicThreeCrossedCocycle ≠ 1 ∧
      Nontrivial (TauCeti.twistedMonoidAlgebra ℤ (Multiplicative (ZMod 3))
        groupCohomology.cyclicThreeCrossedCocycle) ∧
      (twistedGroupAlgebra ℤ (Multiplicative (ZMod 3))
        groupCohomology.cyclicThreeCrossedCocycle).IsNondegenerate :=
  ⟨fun h ↦ groupCohomology.cyclicThreeCrossedCocycle_ne_one (congr_fun (congr_fun h _) _),
    inferInstance, inferInstance⟩

example :
    (untwistedTwistedGroupAlgebra ℤ (Equiv.Perm (Fin 3))).act (Equiv.swap (1 : Fin 3) 2)
        (TauCeti.TwistedMonoidAlgebra.of (Equiv.swap (0 : Fin 3) 1)) ≠
      TauCeti.TwistedMonoidAlgebra.of (Equiv.swap (0 : Fin 3) 1) := by
  intro h
  have hm := congr_arg (TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv ℤ (Equiv.Perm (Fin 3))) h
  rw [monoidAlgebraEquiv_untwistedTwistedGroupAlgebra_act,
    TauCeti.TwistedMonoidAlgebra.monoidAlgebraEquiv_of] at hm
  exact monoidAlgebra_perm_conjAct_ne_self ℤ hm

example :
    ∃ (G : Type) (_ : CommGroup G) (θ : G → G → ℤˣ) (_ : TauCeti.IsFactorSet θ) (α β : G),
      bundleVerlindePartition (S := Unit) (fun _ ↦ θ) (fun _ ↦ 1) [(α, β)] = (-1 : ℤ) ∧
        ((-1 : ℤ) ≠ 1) := by
  let _ : TauCeti.IsFactorSet v4Cocycle := isFactorSet_v4Cocycle
  refine ⟨Multiplicative (ZMod 2 × ZMod 2), inferInstance, v4Cocycle, isFactorSet_v4Cocycle,
    Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)),
    Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)), ?_, by simp⟩
  have h12 : v4Cocycle (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
      (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) = 1 := by simp [v4Cocycle]
  have h21 : v4Cocycle (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))
      (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) = -1 := by simp [v4Cocycle]
  have hinv : (-1 : ℤˣ)⁻¹ = -1 := inv_eq_of_mul_eq_one_left (Units.ext (by simp))
  rw [bundleVerlindePartition_singleton_of_commGroup, Fintype.sum_unique, h12, h21, hinv, one_mul,
    Units.val_neg, Units.val_one]

end NonVacuityChecks

end CrossedGroupAlgebra

end PaperLib

end
