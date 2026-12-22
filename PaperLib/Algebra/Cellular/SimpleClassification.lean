module

public import PaperLib.Algebra.Cellular.Graded
public import PaperLib.RepresentationTheory.BrauerBlock.SchurSplit
public import PaperLib.RingTheory.QuasiFrobenius.Nakayama
public import TauCeti.Algebra.Cellular.BaseChange
public import TauCeti.Algebra.Cellular.Semisimple

import TauCeti.Algebra.Cellular.Jacobson
import TauCeti.Algebra.Cellular.Simple

/-!
# Cellular Base Change, Simple Module Classification, and Semisimplicity

Scalar extension of cellular bases and cell modules along commutative algebra homomorphisms,
faithful center intersection, Graham--Lehrer absolute simplicity (`Module.IsSchurSplit`) without
algebraic closure, the Graham--Lehrer classification of simple modules over an arbitrary field for
finite cell posets, and the four-way Graham--Lehrer semisimplicity criterion on top of
`TauCeti.CellularBasis`.

## Main declarations

* `TauCeti.CellularBasis.cellModuleBaseChangeEquiv`,
  `TauCeti.CellularBasis.includeRight_injective_of_algebraMap_injective`,
  `TauCeti.CellularBasis.tmul_one_mem_center_iff`: scalar extension and center intersection.
* `TauCeti.CellularBasis.SimpleQuotient`, `TauCeti.CellularBasis.isSchurSplit_quotient_cellRadical`,
  `TauCeti.CellularBasis.isSchurSplit_quotient_cellRadical_iff`: canonical radical quotients and
  Graham--Lehrer absolute simplicity.
* `TauCeti.CellularBasis.nonempty_quotient_cellRadical_linearEquiv_iff`,
  `TauCeti.CellularBasis.exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule`,
  `TauCeti.CellularBasis.isSchurSplit_of_finite`,
  `TauCeti.CellularBasis.simpleModuleIsoClassEquiv`,
  `TauCeti.CellularBasis.natCard_simpleModuleIsoClass_eq`: Graham--Lehrer simple-module
  classification, algebra Schur splitting, and bijection with `Ring.SimpleModuleIsoClass`.
* `TauCeti.CellularBasis.finrank_eq_sum_sq_finrank_quotient_cellRadical_of_isSemisimpleRing`,
  `TauCeti.CellularBasis.isSemisimpleRing_tfae`,
  `TauCeti.CellularBasis.isSchurSplit_cellModule_of_isSemisimpleRing`,
  `TauCeti.CellularBasis.existsUnique_nonempty_cellModule_linearEquiv_of_isSemisimpleRing`:
  Graham--Lehrer semisimplicity criterion and separating benchmarks.

## References

* Yanbo Li, *Centers of symmetric cellular algebras*, arXiv:0911.4576 (2009) (source licensed
  under CC BY 3.0).
-/

public section

open Module Submodule
open scoped Matrix TensorProduct

namespace TauCeti.CellularBasis

/-! ### 1. Scalar Extension of Cellular Bases, Cell Modules, and Center Intersection -/

section BaseChange
variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] (c : CellularBasis R A M)

/-- Because `A` is free over `R` via `c.basis`, `Algebra.TensorProduct.includeRight` (`a ↦ 1 ⊗ₜ a`)
is injective whenever `algebraMap R S` is injective. -/
theorem includeRight_injective_of_algebraMap_injective (c : CellularBasis R A M)
    {S : Type*} [CommRing S] [Algebra R S] (hS : Function.Injective (algebraMap R S)) :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) := fun a₁ a₂ h ↦ by
  have h0 : (1 : S) ⊗ₜ[R] (a₁ - a₂) = 0 := by rwa [TensorProduct.tmul_sub, sub_eq_zero]
  refine sub_eq_zero.mp (LinearEquiv.injective c.basis.repr (Finsupp.ext fun i ↦ ?_))
  rw [map_zero, zero_apply]
  exact hS (by
    simpa [Algebra.smul_def] using congrArg (fun z ↦ (c.baseChange S).basis.repr z i) h0)

/-- Faithful center intersection under injective scalar extension: `(1 : S) ⊗ₜ[R] a` lies in the
center of `S ⊗[R] A` if and only if `a` lies in the center of `A`. -/
theorem tmul_one_mem_center_iff (c : CellularBasis R A M) {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Injective (algebraMap R S)) {a : A} :
    (1 : S) ⊗ₜ[R] a ∈ Subalgebra.center S (S ⊗[R] A) ↔ a ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff, Subalgebra.mem_center_iff]
  refine ⟨fun hz b ↦ c.includeRight_injective_of_algebraMap_injective hS ?_, fun ha z ↦ ?_⟩
  · simpa [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul] using
      hz (1 ⊗ₜ[R] b)
  · induction z using TensorProduct.inductionOn with
    | tmul s b => simp [Algebra.TensorProduct.tmul_mul_tmul, ha b]
    | add z₁ z₂ hz₁ hz₂ => rw [add_mul, mul_add, hz₁, hz₂]

section DecidableBaseChange
variable [∀ μ, DecidableEq (M μ)]

attribute [local instance low] TauCeti.CentralBaseChange.module

/-- Canonical `(S ⊗[R] A)`-linear isomorphism `S ⊗[R] W(μ) ≃ W_S(μ)` upgrading
`TauCeti.CellularBasis.baseChangeCellModuleEquiv` with `(S ⊗[R] A)`-equivariance. -/
noncomputable def cellModuleBaseChangeEquiv (S : Type*) [CommRing S] [Algebra R S] (μ : Λ) :
    S ⊗[R] c.CellModule μ ≃ₗ[S ⊗[R] A] (c.baseChange S).CellModule μ :=
  let eS := c.baseChangeCellModuleEquiv S μ
  have hsmul : ∀ (z : S ⊗[R] A) (w : S ⊗[R] c.CellModule μ), eS (z • w) = z • eS w :=
    fun z w ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x a =>
        induction w using TensorProduct.inductionOn with
        | tmul y v =>
          rw [TauCeti.CentralBaseChange.tmul_smul_tmul,
            c.tmul_smul_baseChangeCellModuleEquiv_tmul S μ x y a v]
        | add w₁ w₂ hw₁ hw₂ => rw [smul_add, map_add, map_add, smul_add, hw₁, hw₂]
      | add z₁ z₂ hz₁ hz₂ => rw [add_smul, map_add, hz₁, hz₂, add_smul]
  { toFun := eS, invFun := eS.symm, left_inv := eS.left_inv, right_inv := eS.right_inv
    map_add' := eS.map_add', map_smul' := hsmul }

@[simp, grind =]
theorem cellModuleBaseChangeEquiv_tmul_cellBasis (S : Type*) [CommRing S] [Algebra R S] (μ : Λ)
    (x : S) (s : M μ) :
    c.cellModuleBaseChangeEquiv S μ (x ⊗ₜ[R] c.cellBasis μ s) =
      x • (c.baseChange S).cellBasis μ s :=
  c.baseChangeCellModuleEquiv_tmul_cellBasis S μ x s

/-- Compatibility of `cellModuleBaseChangeEquiv` with the canonical cell bilinear forms. -/
theorem cellForm_cellModuleBaseChangeEquiv_tmul (S : Type*) [CommRing S] [Algebra R S] (μ : Λ)
    (x₁ x₂ : S) (v₁ v₂ : c.CellModule μ) :
    (c.baseChange S).cellForm μ (c.cellModuleBaseChangeEquiv S μ (x₁ ⊗ₜ[R] v₁))
      (c.cellModuleBaseChangeEquiv S μ (x₂ ⊗ₜ[R] v₂)) =
      x₁ * x₂ * algebraMap R S (c.cellForm μ v₁ v₂) := by
  change (c.baseChange S).cellForm μ (c.baseChangeCellModuleEquiv S μ (x₁ ⊗ₜ[R] v₁))
    (c.baseChangeCellModuleEquiv S μ (x₂ ⊗ₜ[R] v₂)) = _
  rw [c.cellForm_baseChangeCellModuleEquiv, LinearMap.BilinForm.baseChange_tmul,
    Algebra.smul_def, mul_comm]

end DecidableBaseChange
end BaseChange

/-! ### 2. Canonical Simple Quotients and Graham--Lehrer Absolute Simplicity -/

section SimpleQuotientAndSchurSplit

/-- The canonical Graham--Lehrer quotient $L(\mu) = W(\mu) / \mathrm{rad}(\varphi_\mu)$ of the cell
module at $\mu$ by the radical of its contravariant bilinear form. -/
abbrev SimpleQuotient {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
    {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) (μ : Λ) : Type _ :=
  c.CellModule μ ⧸ c.cellRadical μ

/-- Over any commutative ring `R`, `c.CellModule μ ⧸ c.cellRadical μ` is finitely generated over
`R` (hence finite-dimensional when `R` is a field). -/
scoped instance instModuleFiniteQuotientCellRadical {R A Λ : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Preorder Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) (μ : Λ) : Module.Finite R (c.CellModule μ ⧸ c.cellRadical μ) :=
  Module.Finite.of_surjective (((c.cellRadical μ).mkQ).restrictScalars R)
    (Submodule.mkQ_surjective _)

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)

/-- **Graham--Lehrer absolute simplicity**: over an arbitrary field `K` (without algebraic closure),
whenever `c.cellForm μ ≠ 0`, the simple quotient `c.CellModule μ ⧸ c.cellRadical μ` is Schur-split
over `K` (`End_A(L(μ)) = K · id`). -/
theorem isSchurSplit_quotient_cellRadical {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    Module.IsSchurSplit K A (c.CellModule μ ⧸ c.cellRadical μ) := by
  refine Module.isSchurSplit_iff_forall_exists_smul.mpr
    ⟨(c.isSimpleModule_cellModule_quotient_iff μ).mpr hμ, fun f ↦ ?_⟩
  obtain ⟨k, hk⟩ := (c.algebraMap_end_cellModule_quotient_bijective hμ).2 f
  exact ⟨k, fun z ↦ by rw [← hk]; rfl⟩

theorem isSchurSplit_quotient_cellRadical_iff (μ : Λ) :
    Module.IsSchurSplit K A (c.CellModule μ ⧸ c.cellRadical μ) ↔ c.cellForm μ ≠ 0 :=
  ⟨fun h ↦ (c.isSimpleModule_cellModule_quotient_iff μ).mp h.isSimpleModule,
    c.isSchurSplit_quotient_cellRadical⟩

end SimpleQuotientAndSchurSplit

/-! ### 3. Annihilator Separation and Graham--Lehrer Simple Module Classification -/

section AnnihilatorSeparation
variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis R A M)

/-- The open cell ideal `c.lowerSpan μ` annihilates the cell module `c.CellModule μ`. -/
theorem smul_cellModule_eq_zero_of_mem_lowerSpan {μ : Λ} {a : A} (ha : a ∈ c.lowerSpan μ)
    (x : c.CellModule μ) : a • x = 0 :=
  (c.cellModuleEquiv μ).injective (by simp [c.cellRep_eq_zero_of_mem_lowerSpan ha])

/-- The open cell ideal `c.lowerSpan μ` annihilates `c.CellModule μ ⧸ c.cellRadical μ`. -/
theorem smul_quotient_cellRadical_eq_zero_of_mem_lowerSpan {μ : Λ} {a : A}
    (ha : a ∈ c.lowerSpan μ) (z : c.CellModule μ ⧸ c.cellRadical μ) : a • z = 0 :=
  Submodule.Quotient.induction_on _ z fun x ↦ by
    rw [← Submodule.Quotient.mk_smul, c.smul_cellModule_eq_zero_of_mem_lowerSpan ha,
      Submodule.Quotient.mk_zero]

/-- Nontrivial action of `c.upperSpan ν` on `c.CellModule μ ⧸ c.cellRadical μ` forces `μ ≤ ν`. -/
theorem le_of_exists_mem_upperSpan_smul_quotient_ne_zero {ν μ : Λ}
    (h : ∃ a ∈ c.upperSpan ν, ∃ z : c.CellModule μ ⧸ c.cellRadical μ, a • z ≠ 0) : μ ≤ ν := by
  obtain ⟨a, ha, z, hz⟩ := h; by_contra hnot
  rw [c.upperSpan_def, ← c.leSpan_def] at ha
  exact hz (c.smul_quotient_eq_zero_of_mem_leSpan hnot ha z)
end AnnihilatorSeparation

section SimpleClassificationPreorder
variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)

/-- Over a field `K`, whenever `c.cellForm μ ≠ 0`, the closed cell ideal `c.upperSpan μ` acts
nontrivially on `c.CellModule μ ⧸ c.cellRadical μ`. -/
theorem exists_mem_upperSpan_smul_quotient_ne_zero {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    ∃ a ∈ c.upperSpan μ, ∃ z : c.CellModule μ ⧸ c.cellRadical μ, a • z ≠ 0 := by
  have hg : c.gramMatrix μ ≠ 0 := mt (c.cellForm_eq_zero_iff_gramMatrix_eq_zero μ).mpr hμ
  obtain ⟨t, s, hts⟩ : ∃ t s : M μ, c.gramMatrix μ t s ≠ 0 := by
    by_contra! hall; exact hg (Matrix.ext hall)
  let z : c.CellModule μ ⧸ c.cellRadical μ := (c.cellRadical μ).mkQ (c.cellBasis μ s)
  have hz : z ≠ 0 := fun h0 ↦ by
    have hrad := (Submodule.Quotient.mk_eq_zero (c.cellRadical μ)).mp h0
    have hform := (c.mem_cellRadical μ (c.cellBasis μ s)).mp hrad (c.cellBasis μ t)
    rw [(c.isSymm_cellForm μ).eq, c.cellForm_cellBasis] at hform
    exact hts hform
  refine ⟨c.basis ⟨μ, s, t⟩, c.basis_mem_upperSpan_self μ s t, z, ?_⟩
  have hsmul : c.basis ⟨μ, s, t⟩ • z = c.gramMatrix μ t s • z := by
    change (c.cellRadical μ).mkQ (c.basis ⟨μ, s, t⟩ • c.cellBasis μ s) = _
    rw [c.basis_smul, c.cellForm_cellBasis]
    exact (((c.cellRadical μ).mkQ).restrictScalars K).map_smul _ _
  rw [hsmul]; exact smul_ne_zero hts hz

end SimpleClassificationPreorder

section SimpleClassificationPartialOrder
variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)

/-- **Pairwise non-isomorphism of Graham--Lehrer simple quotients**: over a partial order `Λ`,
for `ν, μ : Λ` with nonvanishing cell forms, `L(ν) ≃ₗ[A] L(μ)` if and only if `ν = μ`. -/
theorem nonempty_quotient_cellRadical_linearEquiv_iff {ν μ : Λ}
    (hν : c.cellForm ν ≠ 0) (_hμ : c.cellForm μ ≠ 0) :
    Nonempty ((c.CellModule ν ⧸ c.cellRadical ν) ≃ₗ[A] (c.CellModule μ ⧸ c.cellRadical μ)) ↔
      ν = μ :=
  c.nonempty_cellModule_quotient_linearEquiv_iff hν

private theorem exists_cyclic_quotient_of_cellForm_ne_zero (μ : {μ : Λ // c.cellForm μ ≠ 0}) :
    ∃ (𝔪 : Ideal A) (_ : IsSimpleModule A (A ⧸ 𝔪)),
      Nonempty ((A ⧸ 𝔪) ≃ₗ[A] (c.CellModule μ.val ⧸ c.cellRadical μ.val)) := by
  let L := c.CellModule μ.val ⧸ c.cellRadical μ.val
  have : IsSimpleModule A L := (c.isSimpleModule_cellModule_quotient_iff μ.val).mpr μ.property
  have := IsSimpleModule.nontrivial A L
  obtain ⟨v, hv⟩ := exists_ne (0 : L)
  let φ : A →ₗ[A] L := LinearMap.toSpanSingleton A L v
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦ hv ?_
    have hmem : φ 1 ∈ LinearMap.range φ := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; simpa [φ] using hmem
  let e := φ.quotKerEquivOfSurjective hsurj
  exact ⟨LinearMap.ker φ, IsSimpleModule.congr e, ⟨e⟩⟩

private noncomputable def simpleModuleIsoClassMap (μ : {μ : Λ // c.cellForm μ ≠ 0}) :
    Ring.SimpleModuleIsoClass A :=
  let h := c.exists_cyclic_quotient_of_cellForm_ne_zero μ
  let _ : IsSimpleModule A (A ⧸ h.choose) := h.choose_spec.choose
  Ring.SimpleModuleIsoClass.mk A (A ⧸ h.choose)

private theorem simpleModuleIsoClassMap_eq_mk_iff (μ : {μ : Λ // c.cellForm μ ≠ 0})
    (S : Type _) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    c.simpleModuleIsoClassMap μ = Ring.SimpleModuleIsoClass.mk A S ↔
      Nonempty (S ≃ₗ[A] (c.CellModule μ.val ⧸ c.cellRadical μ.val)) := by
  let h := c.exists_cyclic_quotient_of_cellForm_ne_zero μ
  let _ : IsSimpleModule A (A ⧸ h.choose) := h.choose_spec.choose
  obtain ⟨eQ⟩ := h.choose_spec.choose_spec
  change Ring.SimpleModuleIsoClass.mk A (A ⧸ h.choose) = Ring.SimpleModuleIsoClass.mk A S ↔ _
  rw [Ring.SimpleModuleIsoClass.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.symm.trans eQ⟩, fun ⟨e⟩ ↦ ⟨eQ.trans e.symm⟩⟩

section FinitePoset

variable [Finite Λ]

/-- **Graham--Lehrer exhaustion of simple modules**: over a field `K` and a finite cell poset `Λ`,
every simple left `A`-module `S` (in any universe) is `A`-linearly isomorphic to
`c.CellModule μ ⧸ c.cellRadical μ` for some cell `μ : Λ` with `c.cellForm μ ≠ 0`. -/
theorem exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ μ : Λ, c.cellForm μ ≠ 0 ∧ Nonempty (S ≃ₗ[A] (c.CellModule μ ⧸ c.cellRadical μ)) := by
  obtain ⟨μ, hμ, ⟨e⟩⟩ := c.exists_cellForm_ne_zero_and_nonempty_linearEquiv S
  exact ⟨μ, hμ, ⟨e.symm⟩⟩

/-- Canonical bijection between `{μ : Λ // c.cellForm μ ≠ 0}` and `Ring.SimpleModuleIsoClass A`
sending each cell `μ` with nonzero bilinear form to the isomorphism class of `L(μ)`. -/
noncomputable def simpleModuleIsoClassEquiv :
    {μ : Λ // c.cellForm μ ≠ 0} ≃ Ring.SimpleModuleIsoClass A :=
  Equiv.ofBijective c.simpleModuleIsoClassMap ⟨fun μ₁ μ₂ hEq ↦ Subtype.ext <| by
    let h₂ := c.exists_cyclic_quotient_of_cellForm_ne_zero μ₂
    let _ : IsSimpleModule A (A ⧸ h₂.choose) := h₂.choose_spec.choose
    obtain ⟨e₂⟩ := h₂.choose_spec.choose_spec
    obtain ⟨e₁⟩ := (c.simpleModuleIsoClassMap_eq_mk_iff μ₁ (A ⧸ h₂.choose)).mp hEq
    exact (c.nonempty_cellModule_quotient_linearEquiv_iff μ₁.property).mp
        ⟨e₁.symm.trans e₂⟩,
    Quotient.ind fun S ↦ by
      have : IsSimpleModule A S.val := S.property
      obtain ⟨μ, hμ, ⟨eS⟩⟩ := c.exists_cellForm_ne_zero_and_nonempty_linearEquiv S.val
      let h := c.exists_cyclic_quotient_of_cellForm_ne_zero ⟨μ, hμ⟩
      let _ : IsSimpleModule A (A ⧸ h.choose) := h.choose_spec.choose
      obtain ⟨eQ⟩ := h.choose_spec.choose_spec
      refine ⟨⟨μ, hμ⟩, ?_⟩
      change Ring.SimpleModuleIsoClass.mk A (A ⧸ h.choose) = Quotient.mk'' S
      rw [Ring.SimpleModuleIsoClass.mk_def]
      exact Quotient.sound ⟨(eQ.trans eS).toModuleIso⟩⟩

/-- Characterization of `c.simpleModuleIsoClassEquiv` against `Ring.SimpleModuleIsoClass.mk`. -/
@[simp, grind =]
theorem simpleModuleIsoClassEquiv_eq_mk_iff (μ : {μ : Λ // c.cellForm μ ≠ 0})
    (S : Type _) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    c.simpleModuleIsoClassEquiv μ = Ring.SimpleModuleIsoClass.mk A S ↔
      Nonempty (S ≃ₗ[A] (c.CellModule μ.val ⧸ c.cellRadical μ.val)) :=
  c.simpleModuleIsoClassMap_eq_mk_iff μ S

/-- Cardinality of `Ring.SimpleModuleIsoClass A` equals the number of cells with nonzero form. -/
theorem natCard_simpleModuleIsoClass_eq :
    Nat.card (Ring.SimpleModuleIsoClass A) = Nat.card {μ : Λ // c.cellForm μ ≠ 0} :=
  Nat.card_congr c.simpleModuleIsoClassEquiv.symm

end FinitePoset
end SimpleClassificationPartialOrder

section AlgebraSchurSplit
/-- **Every cellular algebra with finite cell poset over an arbitrary field is Schur-split.** -/
theorem isSchurSplit_of_finite {K A Λ : Type*} [Field K] [Ring A] [Algebra K A]
    [PartialOrder Λ] [Finite Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)]
    (c : CellularBasis K A M) : Algebra.IsSchurSplit K A where
  isSchurSplit_quotient 𝔪 h𝔪 := by
    classical
    have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
    obtain ⟨μ, hμ, ⟨e⟩⟩ := c.exists_cellForm_ne_zero_and_nonempty_linearEquiv (A ⧸ 𝔪)
    exact (c.isSchurSplit_quotient_cellRadical hμ).congr e
end AlgebraSchurSplit

/-! ### 4. Graham--Lehrer Semisimplicity Criterion -/

section SemisimplicityCriterion
variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

section FinitePartialOrder
variable [PartialOrder Λ] (c : CellularBasis K A M)

/-- **Wedderburn dimension decomposition of a semisimple cellular algebra**: over a field `K` and a
finite cell poset `Λ`, `finrank K A = ∑ μ : Λ, (finrank K L(μ)) ^ 2`. -/
theorem finrank_eq_sum_sq_finrank_quotient_cellRadical_of_isSemisimpleRing
    [Fintype Λ] [IsSemisimpleRing A] :
    Module.finrank K A = ∑ μ : Λ, Module.finrank K (c.CellModule μ ⧸ c.cellRadical μ) ^ 2 := by
  classical
  have heq : Module.finrank K A = Module.finrank K (A ⧸ Ring.jacobson A) :=
    ((Submodule.quotEquivOfEqBot (Ring.jacobson A)
      (IsSemisimpleRing.jacobson_eq_bot A)).restrictScalars K).finrank_eq.symm
  rw [heq, c.finrank_quotient_jacobson,
    ← Finset.sum_subtype (Finset.univ.filter fun μ ↦ c.cellForm μ ≠ 0) (fun _ ↦ by simp)
      (fun μ ↦ Module.finrank K (c.CellModule μ ⧸ c.cellRadical μ) ^ 2)]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun μ _ hμ ↦ ?_
  have h0 : c.cellForm μ = 0 := not_not.mp (by simpa using hμ)
  have : Subsingleton (c.CellModule μ ⧸ c.cellRadical μ) :=
    Submodule.Quotient.subsingleton_iff.mpr ((c.cellRadical_eq_top_iff μ).mpr h0)
  simp [Module.finrank_zero_of_subsingleton]

section FiniteAssumption

variable [Finite Λ]

/-- **Four-way Graham--Lehrer semisimplicity criterion**: over a field `K` and a finite cell poset
`Λ`, semisimplicity of `A`, vanishing of all cell radicals, nondegeneracy of all cell bilinear
forms, and nonvanishing of all Gram determinants are equivalent. -/
theorem isSemisimpleRing_tfae :
    [IsSemisimpleRing A, ∀ μ : Λ, c.cellRadical μ = ⊥,
      ∀ μ : Λ, (c.cellForm μ).Nondegenerate, ∀ μ : Λ, (c.gramMatrix μ).det ≠ 0].TFAE := by
  tfae_have 1 ↔ 2 := c.isSemisimpleRing_iff_forall_cellRadical_eq_bot
  tfae_have 1 ↔ 3 := c.isSemisimpleRing_iff_forall_nondegenerate_cellForm
  tfae_have 1 ↔ 4 := c.isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero
  tfae_finish

/-- Over a semisimple cellular algebra with finite cell poset `Λ`, every simple left `A`-module `S`
(in any universe) is isomorphic to `c.CellModule μ` for a unique cell `μ : Λ`. -/
theorem existsUnique_nonempty_cellModule_linearEquiv_of_isSemisimpleRing [IsSemisimpleRing A]
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃! μ : Λ, Nonempty (S ≃ₗ[A] c.CellModule μ) := by
  obtain ⟨μ, ⟨_, ⟨e⟩⟩, huniq⟩ :=
    c.existsUnique_nonempty_and_nonempty_linearEquiv_of_isSemisimpleRing S
  refine ⟨μ, ⟨e.symm⟩, fun ν ⟨e'⟩ ↦ huniq ν ⟨?_, ⟨e'.symm⟩⟩⟩
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have : Nontrivial (c.CellModule ν) := e'.symm.nontrivial
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact not_subsingleton (c.CellModule ν) (c.cellModuleEquiv ν).toEquiv.subsingleton

end FiniteAssumption

section SemisimpleNonempty
variable [IsSemisimpleRing A] [∀ μ, Nonempty (M μ)]

/-- Over a semisimple cellular algebra with nonempty index sets, `W(μ)` is Schur-split over `K`. -/
theorem isSchurSplit_cellModule_of_isSemisimpleRing (μ : Λ) :
    Module.IsSchurSplit K A (c.CellModule μ) :=
  (c.isSchurSplit_quotient_cellRadical (c.cellForm_ne_zero_of_isSemisimpleRing μ)).congr
    (Submodule.quotEquivOfEqBot (c.cellRadical μ) (c.cellRadical_eq_bot_of_isSemisimpleRing μ))
end SemisimpleNonempty
end FinitePartialOrder
end SemisimplicityCriterion

end TauCeti.CellularBasis

/-! ### 5. Concrete Semisimple and Non-Semisimple Separating Witnesses -/

section BenchmarkWitnesses
open TauCeti
variable (K : Type*) [Field K]

namespace Matrix

/-- Positive semisimple witness: `Matrix (Fin 2) (Fin 2) K` has `1` simple isomorphism class. -/
theorem natCard_simpleModuleIsoClass_matrix_fin_two :
    Nat.card (Ring.SimpleModuleIsoClass (Matrix (Fin 2) (Fin 2) K)) = 1 := by
  rw [(CellularBasis.matrix K (Fin 2)).natCard_simpleModuleIsoClass_eq]
  have hform : (CellularBasis.matrix K (Fin 2)).cellForm () ≠ 0 :=
    CellularBasis.cellForm_matrix_ne_zero (R := K) (n := Fin 2)
  have : Unique {μ : Unit // (CellularBasis.matrix K (Fin 2)).cellForm μ ≠ 0} :=
    { default := ⟨(), hform⟩, uniq := fun ⟨⟨⟩, _⟩ ↦ rfl }
  exact Nat.card_unique

end Matrix

namespace DualNumber

/-- Over any field `K`, `DualNumber K = K[ε]/(ε²)` is not semisimple (`cellRadical 0 = ⊤ ≠ ⊥`). -/
theorem not_isSemisimpleRing_dualNumber : ¬ IsSemisimpleRing (DualNumber K) := by
  let d := (GradedCellularBasis.dualNumber K).toCellularBasis
  rw [d.isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero]; intro hall; have h0 := hall 0
  change ((GradedCellularBasis.dualNumber K).gramMatrix 0).det ≠ 0 at h0
  rw [GradedCellularBasis.gramMatrix_dualNumber_zero, Matrix.det_unique, Matrix.zero_apply] at h0
  exact h0 rfl

/-- Sharpness witness: on `DualNumber K`, both cell modules `W(0)` and `W(1)` are simple, showing
that simplicity of all cell modules does not imply semisimplicity when a cell form vanishes. -/
theorem isSimpleModule_cellModule_dualNumber :
    ∀ μ : Fin 2, IsSimpleModule (DualNumber K) ((GradedCellularBasis.dualNumber K).CellModule μ) :=
  fun μ ↦ by
    let d := (GradedCellularBasis.dualNumber K).toCellularBasis
    change IsSimpleModule (DualNumber K) (d.CellModule μ)
    have hdim : Module.finrank K (d.CellModule μ) = 1 := by
      rw [Module.finrank_eq_card_basis (d.cellBasis μ), Fintype.card_unique]
    have : Nontrivial (d.CellModule μ) := ⟨d.cellBasis μ (), 0, (d.cellBasis μ).ne_zero ()⟩
    have : Nontrivial (Submodule (DualNumber K) (d.CellModule μ)) := ⟨⊥, ⊤, bot_ne_top⟩
    rw [isSimpleModule_iff]; refine IsSimpleOrder.mk fun N ↦ ?_
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · refine Or.inr (Submodule.restrictScalars_injective K _ _ ?_)
      have hle : Module.finrank K (N.restrictScalars K) ≤ Module.finrank K (d.CellModule μ) :=
        (N.restrictScalars K).finrank_le
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have : Nontrivial (N.restrictScalars K) :=
        ⟨⟨x, hx⟩, ⟨0, N.zero_mem⟩, Subtype.coe_ne_coe.mp hx0⟩
      have hpos : 0 < Module.finrank K (N.restrictScalars K) := Module.finrank_pos
      rw [Submodule.restrictScalars_top]; exact Submodule.eq_top_of_finrank_eq (by omega)

/-- Non-semisimple simple-count witness: `DualNumber K` has `1` simple isomorphism class. -/
theorem natCard_simpleModuleIsoClass_dualNumber :
    Nat.card (Ring.SimpleModuleIsoClass (DualNumber K)) = 1 := by
  let d := (GradedCellularBasis.dualNumber K).toCellularBasis
  rw [d.natCard_simpleModuleIsoClass_eq]
  have h0 : d.cellForm 0 = 0 := (d.cellForm_eq_zero_iff_gramMatrix_eq_zero 0).mpr
    (GradedCellularBasis.gramMatrix_dualNumber_zero K)
  have : IsSimpleModule (DualNumber K) (d.CellModule 0) := isSimpleModule_cellModule_dualNumber K 0
  obtain ⟨μ₀, hμ₀, -⟩ :=
    d.exists_cellForm_ne_zero_and_nonempty_linearEquiv (d.CellModule 0)
  have h1 : d.cellForm 1 ≠ 0 := by fin_cases μ₀ <;> [exact (hμ₀ h0).elim; exact hμ₀]
  have : Unique {μ : Fin 2 // d.cellForm μ ≠ 0} :=
    { default := ⟨1, h1⟩
      uniq := fun ⟨μ, hμ⟩ ↦ Subtype.ext <| by fin_cases μ <;> [exact (hμ h0).elim; rfl] }
  exact Nat.card_unique

/-- Strict separation `|Λ₀| = 1 < 2 = |Λ|` on `DualNumber K`. -/
theorem natCard_simpleModuleIsoClass_dualNumber_lt_card :
    Nat.card (Ring.SimpleModuleIsoClass (DualNumber K)) < Fintype.card (Fin 2) := by
  rw [natCard_simpleModuleIsoClass_dualNumber, Fintype.card_fin]; decide

end DualNumber

end BenchmarkWitnesses
