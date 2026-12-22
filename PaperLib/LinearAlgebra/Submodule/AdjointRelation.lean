/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.LinearAlgebra.Submodule.Relation

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Scalar Multiples, Hilbert Adjoints, and Symmetries of Linear Relations

Building on `PaperLib.LinearAlgebra.Submodule.Relation`, this module develops second-coordinate
scalar multiplication `Submodule.relSmul`, relational negation `Submodule.relNeg`, and the Hilbert
adjoint `Submodule.relAdj` of a linear relation between inner product spaces over `𝕜` (`ℝ` or `ℂ`),
together with Lagrange, Dirac, resistive, maximal resistive, monotone, and maximal monotone linear
relations on an inner product space `E`. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `Submodule.relSmul`: second-coordinate scalar multiple `{(m, α • n) : (m, n) ∈ L}` of a linear
  relation `L : Submodule R (M × N)`.
* `Submodule.relNeg`: relational negation `{(m, n) : (m, -n) ∈ L}` of a linear relation.
* `Submodule.relAdj`: Hilbert adjoint `{p : F × E | ∀ q ∈ L, ⟪p.2, q.1⟫_𝕜 = ⟪p.1, q.2⟫_𝕜}` of a
  linear relation `L : Submodule 𝕜 (E × F)`.
* `Submodule.IsLagrangeRelation`, `Submodule.IsDiracRelation`: self-adjoint (`L = L.relAdj`) and
  skew-adjoint (`D = D.relAdj.relNeg`) linear relations on `E`.
* `Submodule.IsResistiveRelation`, `Submodule.IsMaximalResistiveRelation`: resistive
  (`R ≤ R.relAdj` and `⟪p.2, p.1⟫_𝕜 ≤ 0`) and inclusion-maximal resistive linear relations.
* `Submodule.IsMonotoneRelation`, `Submodule.IsMaximalMonotoneRelation`: monotone / accretive
  (`0 ≤ RCLike.re ⟪p.2, p.1⟫_𝕜`) and inclusion-maximal monotone linear relations.

## Main results

* `Submodule.finrank_relInv`, `Submodule.finrank_relSmul_of_ne_zero`, `Submodule.finrank_relNeg`,
  `Submodule.relNeg_eq_relSmul_neg_one`: algebraic and rank-preservation laws for converse,
  scalar multiplication, and negation of linear relations.
* `Submodule.relKer_relAdj`, `Submodule.relIndet_relAdj`, `Submodule.relAdj_relInv`,
  `Submodule.relAdj_relNeg`, `Submodule.finrank_add_finrank_relAdj`, `Submodule.relAdj_relAdj`,
  `Submodule.relAdj_inf`, `Submodule.relRange_eq_relKer_relAdj_orthogonal`,
  `Submodule.relDom_eq_relIndet_relAdj_orthogonal`, `Submodule.relAdj_graph`: orthogonal
  annihilator laws, finite-dimensional dimension duality, double-adjoint involution, and operator
  graph adjoints.
* `Submodule.isResistiveRelation_iff_re`, `Submodule.isLagrangeRelation_iff_le_and_finrank`,
  `Submodule.isDiracRelation_iff_le_and_finrank`,
  `Submodule.isMaximalResistiveRelation_iff_finrank`,
  `Submodule.isMaximalMonotoneRelation_iff_finrank`: real-part and finite-dimensional rank
  characterizations of Lagrange, Dirac, maximal resistive, and maximal monotone relations.
* `Submodule.IsResistiveRelation.exists_isMaximalResistiveRelation`,
  `Submodule.IsMonotoneRelation.exists_isMaximalMonotoneRelation`: explicit maximal resistive
  extension `R ⊔ (⊥ : Submodule 𝕜 E).prod R.relDomᗮ` and Cayley-contraction maximal monotone
  extension in finite dimensions.
* `Submodule.isLagrangeRelation_relAdj_iff`, `Submodule.isDiracRelation_relAdj_iff`,
  `Submodule.isMaximalResistiveRelation_relAdj_iff`,
  `Submodule.isMaximalMonotoneRelation_relAdj_iff`,
  `Submodule.isMaximalResistiveRelation_relInv_iff`,
  `Submodule.isMaximalMonotoneRelation_relInv_iff`: Hilbert-adjoint and relational-converse
  invariance of the four maximal symmetry classes.
* `Submodule.IsLagrangeRelation.relRange_eq_relKer_orthogonal`,
  `Submodule.IsDiracRelation.relRange_eq_relKer_orthogonal`,
  `Submodule.IsMaximalResistiveRelation.relRange_eq_relKer_orthogonal`,
  `Submodule.IsMaximalMonotoneRelation.relRange_eq_relKer_orthogonal`: range-kernel orthogonality
  `M.relRange = M.relKerᗮ` for finite-dimensional Lagrange, Dirac, maximal resistive, and maximal
  monotone linear relations.
* `Submodule.exists_isMaximalResistive_not_monotone_not_dirac_c2`,
  `Submodule.exists_isLagrange_isMaximalMonotone_not_resistive_not_dirac_c2`,
  `Submodule.exists_isDirac_not_lagrange_c2`,
  `Submodule.exists_isMaximalMonotone_not_lagrange_not_dirac_c2`,
  `Submodule.exists_multivalued_lagrange_dirac_c2`: concrete separation examples on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* R. F. Arens, *Operational calculus of linear relations*, Pacific J. Math. **11** (1961), 9–23,
  doi:10.2140/pjm.1961.11.9.
* H. Langer and B. Textorius, *On generalized resolvents and $Q$-functions of symmetric linear
  relations (subspaces) in Hilbert space*, Pacific J. Math. **72** (1977), 135–165,
  doi:10.2140/pjm.1977.72.135.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Graduate Texts in Mathematics **68**,
  Springer, New York, 1980, doi:10.1007/978-1-4612-6027-1.
* T. J. Courant, *Dirac manifolds*, Trans. Amer. Math. Soc. **319** (1990), no. 2, 631–661,
  doi:10.1090/S0002-9947-1990-0998124-1.
* Hannes Gernandt, Friedrich Philipp, Till Preuster, Manuel Schaller, *On the equivalence of
  geometric and descriptor representations of linear port-Hamiltonian systems*, arXiv:2305.08270
  (2023) (source licensed under CC BY 4.0).

## Tags

linear relation, Hilbert adjoint, Lagrange relation, Dirac relation, resistive relation,
maximal monotone relation, Cayley transform
-/

public section

namespace Submodule

open scoped InnerProductSpace

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Taking the converse of a linear relation preserves its `Module.finrank`. -/
@[simp] theorem finrank_relInv (L : Submodule R (M × N)) :
    Module.finrank R L.relInv = Module.finrank R L := by
  rw [L.relInv_eq_map_prodComm]
  exact (LinearEquiv.prodComm R M N).finrank_map_eq L

end Semiring

section RelSmulCommSemiring

variable {R M N : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Second-coordinate scalar multiplication `{(m, α • n) : (m, n) ∈ L}` of `L`. -/
def relSmul (α : R) (L : Submodule R (M × N)) : Submodule R (M × N) :=
  L.map (LinearMap.prodMap LinearMap.id (LinearMap.lsmul R N α))

/-- Definitional formula for `Submodule.relSmul`. -/
theorem relSmul_def (α : R) (L : Submodule R (M × N)) :
    L.relSmul α = L.map (LinearMap.prodMap LinearMap.id (LinearMap.lsmul R N α)) := by
  rfl

/-- Membership characterization for second-coordinate scalar multiplication `L.relSmul α`. -/
@[simp] theorem mem_relSmul {α : R} {L : Submodule R (M × N)} {x : M × N} :
    x ∈ L.relSmul α ↔ ∃ n : N, (x.1, n) ∈ L ∧ α • n = x.2 := by
  rcases x with ⟨m, n'⟩
  simp only [relSmul, mem_map, Prod.exists, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq,
    LinearMap.lsmul_apply, Prod.mk.injEq]
  exact ⟨fun ⟨_, n, hmn, hm, hn⟩ ↦ ⟨n, hm ▸ hmn, hn⟩, fun ⟨n, hmn, hn⟩ ↦ ⟨m, n, hmn, rfl, hn⟩⟩

/-- Scaling a linear relation by `1` leaves it unchanged. -/
@[simp] theorem relSmul_one (L : Submodule R (M × N)) : L.relSmul 1 = L := by
  ext ⟨_, _⟩
  simp

/-- Scaling the zero linear relation `⊥` by any scalar yields `⊥`. -/
@[simp] theorem relSmul_bot (α : R) : (⊥ : Submodule R (M × N)).relSmul α = ⊥ :=
  map_bot _

/-- Second-coordinate scalar multiplication preserves `Submodule.relDom`. -/
@[simp] theorem relDom_relSmul (α : R) (L : Submodule R (M × N)) :
    (L.relSmul α).relDom = L.relDom := by
  ext _
  simp

/-- Scaling the second coordinate of a linear relation by `0` gives `L.relDom.prod ⊥`. -/
theorem relSmul_zero (L : Submodule R (M × N)) :
    L.relSmul 0 = L.relDom.prod (⊥ : Submodule R N) := by
  ext ⟨_, _⟩
  simp [eq_comm]

/-- Iterated second-coordinate scalar multiplication satisfies
`(L.relSmul β).relSmul α = L.relSmul (α * β)`. -/
theorem relSmul_mul (α β : R) (L : Submodule R (M × N)) :
    (L.relSmul β).relSmul α = L.relSmul (α * β) := by
  ext ⟨m, n⟩
  simp only [mem_relSmul]
  refine ⟨?_, fun ⟨z, hz, hy⟩ ↦ ⟨β • z, ⟨z, hz, rfl⟩, by rw [← mul_smul, hy]⟩⟩
  rintro ⟨y, ⟨z, hz, hzy⟩, hy⟩
  exact ⟨z, hz, by rw [mul_smul, hzy, hy]⟩

/-- The range of `L.relSmul α` is the image of `L.relRange` under `α • ·`. -/
theorem relRange_relSmul (α : R) (L : Submodule R (M × N)) :
    (L.relSmul α).relRange = L.relRange.map (LinearMap.lsmul R N α) := by
  ext n'
  simp only [mem_relRange, mem_relSmul, mem_map, LinearMap.lsmul_apply]
  exact ⟨fun ⟨m, n, hmn, hn⟩ ↦ ⟨n, ⟨m, hmn⟩, hn⟩, fun ⟨n, ⟨m, hmn⟩, hn⟩ ↦ ⟨m, n, hmn, hn⟩⟩

/-- The indeterminacy of `L.relSmul α` is the image of `L.relIndet` under `α • ·`. -/
theorem relIndet_relSmul (α : R) (L : Submodule R (M × N)) :
    (L.relSmul α).relIndet = L.relIndet.map (LinearMap.lsmul R N α) := by
  ext _
  simp

/-- Second-coordinate scalar multiplication of an operator graph gives `(α • f).graph`. -/
@[simp] theorem relSmul_graph (α : R) (f : M →ₗ[R] N) :
    f.graph.relSmul α = (α • f).graph := by
  ext ⟨_, _⟩
  simp [eq_comm]

end RelSmulCommSemiring

section RelSmulField

variable {K M N : Type*} [Field K] [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]

private def prodSmulEquiv {α : K} (hα : α ≠ 0) : (M × N) ≃ₗ[K] (M × N) :=
  LinearEquiv.prodCongr (LinearEquiv.refl K M)
    (DistribMulAction.toLinearEquiv K N (Units.mk0 α hα))

/-- Over a field `K`, for `α ≠ 0`, `x ∈ L.relSmul α` iff `(x.1, α⁻¹ • x.2) ∈ L`. -/
theorem mem_relSmul_of_ne_zero {α : K} (hα : α ≠ 0) {L : Submodule K (M × N)} {x : M × N} :
    x ∈ L.relSmul α ↔ (x.1, α⁻¹ • x.2) ∈ L := by
  rw [mem_relSmul]
  refine ⟨fun ⟨n, hn, hxn⟩ ↦ ?_, fun h ↦ ⟨α⁻¹ • x.2, h, smul_inv_smul₀ hα x.2⟩⟩
  rwa [← hxn, inv_smul_smul₀ hα]

/-- Over a field `K`, nonzero scalar multiplication preserves `Submodule.relKer`. -/
theorem relKer_relSmul_of_ne_zero {α : K} (hα : α ≠ 0) (L : Submodule K (M × N)) :
    (L.relSmul α).relKer = L.relKer := by
  ext _
  simp [mem_relSmul_of_ne_zero hα]

/-- Over a field `K`, nonzero scalar multiplication preserves `Module.finrank`. -/
theorem finrank_relSmul_of_ne_zero {α : K} (hα : α ≠ 0) (L : Submodule K (M × N)) :
    Module.finrank K (L.relSmul α) = Module.finrank K L := by
  have heq : L.relSmul α = L.map (prodSmulEquiv (M := M) (N := N) hα).toLinearMap := by
    ext ⟨_, _⟩
    simp [prodSmulEquiv]
  rw [heq]
  exact (prodSmulEquiv hα).finrank_map_eq L

end RelSmulField

section RelNegRing

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Relational negation of `L : Submodule R (M × N)` under `(m, n) ↦ (m, -n)`. -/
def relNeg (L : Submodule R (M × N)) : Submodule R (M × N) :=
  L.comap (LinearMap.prodMap LinearMap.id (-LinearMap.id))

/-- Definitional formula for `Submodule.relNeg`. -/
theorem relNeg_def (L : Submodule R (M × N)) :
    L.relNeg = L.comap (LinearMap.prodMap LinearMap.id (-LinearMap.id)) := by
  rfl

/-- Membership characterization for relational negation `L.relNeg`. -/
@[simp, grind =] theorem mem_relNeg {L : Submodule R (M × N)} {x : M × N} :
    x ∈ L.relNeg ↔ (x.1, -x.2) ∈ L :=
  Iff.rfl

/-- Relational negation is involutive: `L.relNeg.relNeg = L`. -/
@[simp] theorem relNeg_relNeg (L : Submodule R (M × N)) : L.relNeg.relNeg = L := by
  ext ⟨_, _⟩
  simp

/-- Relational negation is monotone with respect to inclusion. -/
@[gcongr] theorem relNeg_mono {L₁ L₂ : Submodule R (M × N)} (h : L₁ ≤ L₂) :
    L₁.relNeg ≤ L₂.relNeg :=
  comap_mono h

/-- `L₁.relNeg ≤ L₂.relNeg` if and only if `L₁ ≤ L₂`. -/
@[simp] theorem relNeg_le_relNeg_iff {L₁ L₂ : Submodule R (M × N)} :
    L₁.relNeg ≤ L₂.relNeg ↔ L₁ ≤ L₂ :=
  ⟨fun h ↦ by simpa using relNeg_mono h, relNeg_mono⟩

/-- Relational negation is injective. -/
@[simp] theorem relNeg_inj {L₁ L₂ : Submodule R (M × N)} : L₁.relNeg = L₂.relNeg ↔ L₁ = L₂ :=
  ⟨fun h ↦ by simpa using congrArg relNeg h, congrArg relNeg⟩

/-- Relational negation of `⊥` is `⊥`. -/
@[simp] theorem relNeg_bot : (⊥ : Submodule R (M × N)).relNeg = ⊥ := by
  ext ⟨_, _⟩
  simp

/-- Relational negation of `⊤` is `⊤`. -/
@[simp] theorem relNeg_top : (⊤ : Submodule R (M × N)).relNeg = ⊤ :=
  comap_top _

private lemma neg_fst_mem_iff {L : Submodule R (M × N)} {m : M} {n : N} :
    (-m, n) ∈ L ↔ (m, -n) ∈ L := by
  rw [show (-m, n) = -(m, -n) by simp, neg_mem_iff]

/-- Relational negation preserves `Submodule.relDom`. -/
@[simp] theorem relDom_relNeg (L : Submodule R (M × N)) : L.relNeg.relDom = L.relDom := by
  ext m
  simp only [mem_relDom, mem_relNeg]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨-n, by simpa using hn⟩⟩

/-- Relational negation preserves `Submodule.relRange`. -/
@[simp] theorem relRange_relNeg (L : Submodule R (M × N)) : L.relNeg.relRange = L.relRange := by
  ext n
  simp only [mem_relRange, mem_relNeg]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, neg_fst_mem_iff.mpr hm⟩,
    fun ⟨m, hm⟩ ↦ ⟨-m, neg_fst_mem_iff.mp (by simpa using hm)⟩⟩

/-- Relational negation preserves `Submodule.relKer`. -/
@[simp] theorem relKer_relNeg (L : Submodule R (M × N)) : L.relNeg.relKer = L.relKer := by
  ext _
  simp

/-- Relational negation preserves `Submodule.relIndet`. -/
@[simp] theorem relIndet_relNeg (L : Submodule R (M × N)) : L.relNeg.relIndet = L.relIndet := by
  ext n
  simp only [mem_relIndet, mem_relNeg]
  rw [← neg_fst_mem_iff, neg_zero]

/-- Relational negation commutes with relational converse. -/
@[simp] theorem relInv_relNeg (L : Submodule R (M × N)) : L.relNeg.relInv = L.relInv.relNeg := by
  ext ⟨_, _⟩
  simp [neg_fst_mem_iff]

/-- Relational negation of an operator graph gives `(-f).graph`. -/
@[simp] theorem relNeg_graph (f : M →ₗ[R] N) : f.graph.relNeg = (-f).graph := by
  ext ⟨_, _⟩
  simp [neg_eq_iff_eq_neg]

/-- Relational negation preserves `Module.finrank`. -/
@[simp] theorem finrank_relNeg (L : Submodule R (M × N)) :
    Module.finrank R L.relNeg = Module.finrank R L := by
  let e : (M × N) ≃ₗ[R] (M × N) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R M) (LinearEquiv.neg R)
  have heq : L.relNeg = L.map e.toLinearMap := by
    ext ⟨_, _⟩
    simp [e, neg_eq_iff_eq_neg]
  rw [heq]
  exact e.finrank_map_eq L

end RelNegRing

section RelNegCommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Over a commutative ring, relational negation coincides with scalar multiplication by `-1`. -/
theorem relNeg_eq_relSmul_neg_one (L : Submodule R (M × N)) :
    L.relNeg = L.relSmul (-1) := by
  ext ⟨_, _⟩
  simp [neg_eq_iff_eq_neg]

end RelNegCommRing

section RelAdj

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The Hilbert adjoint `L.relAdj : Submodule 𝕜 (F × E)` of `L : Submodule 𝕜 (E × F)`. -/
def relAdj (L : Submodule 𝕜 (E × F)) : Submodule 𝕜 (F × E) where
  carrier := {p : F × E | ∀ q ∈ L, ⟪p.2, q.1⟫_𝕜 = ⟪p.1, q.2⟫_𝕜}
  zero_mem' _ _ := by simp
  add_mem' hp₁ hp₂ q hq := by simp [inner_add_left, hp₁ q hq, hp₂ q hq]
  smul_mem' c _ hp q hq := by simp [inner_smul_left, hp q hq]

/-- Carrier formula for the Hilbert adjoint `L.relAdj`. -/
theorem relAdj_def (L : Submodule 𝕜 (E × F)) :
    (L.relAdj : Set (F × E)) = {p : F × E | ∀ q ∈ L, ⟪p.2, q.1⟫_𝕜 = ⟪p.1, q.2⟫_𝕜} := by
  rfl

/-- Membership characterization for the Hilbert adjoint `L.relAdj`. -/
theorem mem_relAdj {L : Submodule 𝕜 (E × F)} {p : F × E} :
    p ∈ L.relAdj ↔ ∀ q ∈ L, ⟪p.2, q.1⟫_𝕜 = ⟪p.1, q.2⟫_𝕜 :=
  Iff.rfl

/-- Uncurried membership characterization of `L.relAdj`. -/
theorem mem_relAdj_iff_forall {L : Submodule 𝕜 (E × F)} {p : F × E} :
    p ∈ L.relAdj ↔ ∀ (e : E) (f : F), (e, f) ∈ L → ⟪p.2, e⟫_𝕜 = ⟪p.1, f⟫_𝕜 := by
  simp [mem_relAdj, Prod.forall]

/-- Taking the Hilbert adjoint reverses inclusion of linear relations. -/
theorem relAdj_anti {L₁ L₂ : Submodule 𝕜 (E × F)} (h : L₁ ≤ L₂) : L₂.relAdj ≤ L₁.relAdj :=
  fun _ hp q hq ↦ hp q (h hq)

/-- The Hilbert adjoint of the zero relation `⊥` is `⊤`. -/
@[simp] theorem relAdj_bot : (⊥ : Submodule 𝕜 (E × F)).relAdj = ⊤ := by
  ext _
  simp [mem_relAdj]

/-- The Hilbert adjoint of the total relation `⊤` is `⊥`. -/
@[simp] theorem relAdj_top : (⊤ : Submodule 𝕜 (E × F)).relAdj = ⊥ := by
  ext ⟨f', e'⟩
  simp only [mem_relAdj, mem_top, forall_true_left, mem_bot, Prod.mk_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hf, he⟩ _ ↦ by simp [hf, he]⟩
  have he : ⟪e', e'⟫_𝕜 = 0 := by simpa using h (e', 0)
  have hf : ⟪f', f'⟫_𝕜 = 0 := by simpa [eq_comm] using h (0, f')
  exact ⟨inner_self_eq_zero.mp hf, inner_self_eq_zero.mp he⟩

/-- The Hilbert adjoint sends binary suprema to binary infima. -/
@[simp] theorem relAdj_sup (L₁ L₂ : Submodule 𝕜 (E × F)) :
    (L₁ ⊔ L₂).relAdj = L₁.relAdj ⊓ L₂.relAdj := by
  refine le_antisymm (le_inf (relAdj_anti le_sup_left) (relAdj_anti le_sup_right)) ?_
  rintro p ⟨hp₁, hp₂⟩ q hq
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := mem_sup.mp hq
  simp [inner_add_right, hp₁ q₁ hq₁, hp₂ q₂ hq₂]

/-- Every linear relation is contained in its double Hilbert adjoint: `L ≤ L.relAdj.relAdj`. -/
theorem le_relAdj_relAdj (L : Submodule 𝕜 (E × F)) : L ≤ L.relAdj.relAdj := fun q hq p hp ↦
  (show ⟪q.1, p.2⟫_𝕜 = ⟪q.2, p.1⟫_𝕜 by
    simpa [inner_conj_symm] using congrArg (starRingEnd 𝕜) (hp q hq)).symm

/-- The kernel of `L.relAdj` is the orthogonal complement of `L.relRange`. -/
@[simp] theorem relKer_relAdj (L : Submodule 𝕜 (E × F)) : L.relAdj.relKer = L.relRangeᗮ := by
  ext f'; simp only [mem_relKer, mem_relAdj_iff_forall, inner_zero_left, eq_comm, mem_orthogonal',
    mem_relRange, forall_exists_index]; exact forall_comm

/-- The indeterminacy of `L.relAdj` is the orthogonal complement of `L.relDom`. -/
@[simp] theorem relIndet_relAdj (L : Submodule 𝕜 (E × F)) : L.relAdj.relIndet = L.relDomᗮ := by
  ext e'; simp only [mem_relIndet, mem_relAdj_iff_forall, inner_zero_left, mem_orthogonal',
    mem_relDom, forall_exists_index]

/-- The Hilbert adjoint commutes with relational converse: `L.relInv.relAdj = L.relAdj.relInv`. -/
@[simp] theorem relAdj_relInv (L : Submodule 𝕜 (E × F)) : L.relInv.relAdj = L.relAdj.relInv := by
  ext ⟨e, f⟩; simp only [mem_relInv, mem_relAdj_iff_forall, eq_comm]
  exact ⟨fun h e' f' hef ↦ h f' e' hef, fun h f' e' hef ↦ h e' f' hef⟩

/-- The Hilbert adjoint commutes with relational negation: `L.relNeg.relAdj = L.relAdj.relNeg`. -/
@[simp] theorem relAdj_relNeg (L : Submodule 𝕜 (E × F)) : L.relNeg.relAdj = L.relAdj.relNeg := by
  ext ⟨f', e'⟩; simp only [mem_relNeg, mem_relAdj_iff_forall, inner_neg_left]
  refine ⟨fun h e f hef ↦ ?_, fun h e f hef ↦ ?_⟩
  · have h' := h e (-f) (by simpa using hef)
    rwa [inner_neg_right, eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero] at h'
  · have h' := h e (-f) hef; rwa [inner_neg_right, neg_inj] at h'

private def skewSwapEquiv : (F × E) ≃ₗ[𝕜] (E × F) where
  toFun p := (-p.2, p.1); invFun q := (q.2, -q.1)
  map_add' _ _ := by ext <;> [exact neg_add _ _; rfl]
  map_smul' c p := by ext <;> [exact (smul_neg c p.2).symm; rfl]
  left_inv _ := by simp
  right_inv _ := by simp

private noncomputable def relAdjLpEquiv : (F × E) ≃ₗ[𝕜] WithLp 2 (E × F) :=
  (skewSwapEquiv (𝕜 := 𝕜) (E := E) (F := F)).trans (WithLp.linearEquiv 2 𝕜 (E × F)).symm

private lemma map_relAdjLpEquiv_relAdj (L : Submodule 𝕜 (E × F)) :
    L.relAdj.map (relAdjLpEquiv (𝕜 := 𝕜) (E := E) (F := F)).toLinearMap =
      (L.map (WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap)ᗮ := by
  let Φ := (WithLp.linearEquiv 2 𝕜 (E × F)).symm; let Ψ := relAdjLpEquiv (𝕜 := 𝕜) (E := E) (F := F)
  ext u; rw [mem_orthogonal']; refine ⟨?_, fun h ↦ ⟨Ψ.symm u, ?_, Ψ.apply_symm_apply u⟩⟩
  · rintro ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    change ⟪WithLp.toLp 2 (-p.2, p.1), WithLp.toLp 2 q⟫_𝕜 = 0
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, inner_neg_left,
      neg_add_eq_zero]; exact hp q hq
  · intro q hq; have hu := h (Φ q) ⟨q, hq, rfl⟩
    change ⟪u, WithLp.toLp 2 q⟫_𝕜 = 0 at hu; simp only [WithLp.prod_inner_apply] at hu
    change ⟪-(WithLp.ofLp u).1, q.1⟫_𝕜 = ⟪(WithLp.ofLp u).2, q.2⟫_𝕜
    rwa [inner_neg_left, neg_eq_iff_add_eq_zero]

/-- When `F` is finite-dimensional, `L.relRange` equals `L.relAdj.relKerᗮ`. -/
theorem relRange_eq_relKer_relAdj_orthogonal [FiniteDimensional 𝕜 F] (L : Submodule 𝕜 (E × F)) :
    L.relRange = L.relAdj.relKerᗮ := by
  have : CompleteSpace L.relRange := FiniteDimensional.completeSpace 𝕜 L.relRange
  rw [relKer_relAdj, orthogonal_orthogonal]

/-- When `E` is finite-dimensional, `L.relDom` equals `L.relAdj.relIndetᗮ`. -/
theorem relDom_eq_relIndet_relAdj_orthogonal [FiniteDimensional 𝕜 E] (L : Submodule 𝕜 (E × F)) :
    L.relDom = L.relAdj.relIndetᗮ := by
  have : CompleteSpace L.relDom := FiniteDimensional.completeSpace 𝕜 L.relDom
  rw [relIndet_relAdj, orthogonal_orthogonal]

end RelAdj

section RelAdjFiniteDimensional

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- In finite dimensions, `finrank 𝕜 L + finrank 𝕜 L.relAdj = finrank 𝕜 E + finrank 𝕜 F`. -/
theorem finrank_add_finrank_relAdj (L : Submodule 𝕜 (E × F)) :
    Module.finrank 𝕜 L + Module.finrank 𝕜 L.relAdj =
      Module.finrank 𝕜 E + Module.finrank 𝕜 F := by
  let Φ := (WithLp.linearEquiv 2 𝕜 (E × F)).symm
  have : FiniteDimensional 𝕜 (WithLp 2 (E × F)) := Module.Finite.equiv Φ
  have hL : Module.finrank 𝕜 L = Module.finrank 𝕜 (L.map Φ.toLinearMap) := (Φ.finrank_map_eq L).symm
  have hAdj : Module.finrank 𝕜 L.relAdj = Module.finrank 𝕜 (L.map Φ.toLinearMap)ᗮ := by
    rw [← (relAdjLpEquiv (𝕜 := 𝕜) (E := E) (F := F)).finrank_map_eq L.relAdj,
      map_relAdjLpEquiv_relAdj]
  rw [hL, hAdj, (L.map Φ.toLinearMap).finrank_add_finrank_orthogonal, ← Φ.finrank_eq,
    Module.finrank_prod]

/-- In finite dimensions, the Hilbert adjoint is involutive: `L.relAdj.relAdj = L`. -/
@[simp] theorem relAdj_relAdj (L : Submodule 𝕜 (E × F)) : L.relAdj.relAdj = L := by
  have h₁ := finrank_add_finrank_relAdj L; have h₂ := finrank_add_finrank_relAdj L.relAdj
  exact (eq_of_le_of_finrank_eq (le_relAdj_relAdj L) (by omega)).symm

/-- In finite dimensions, the Hilbert adjoint sends binary infima to binary suprema. -/
@[simp] theorem relAdj_inf (L₁ L₂ : Submodule 𝕜 (E × F)) :
    (L₁ ⊓ L₂).relAdj = L₁.relAdj ⊔ L₂.relAdj := by
  rw [← relAdj_relAdj (L₁.relAdj ⊔ L₂.relAdj), relAdj_sup, relAdj_relAdj, relAdj_relAdj]

/-- In finite dimensions, `f.graph.relAdj` equals `(LinearMap.adjoint f).graph`. -/
@[simp] theorem relAdj_graph (f : E →ₗ[𝕜] F) : f.graph.relAdj = (LinearMap.adjoint f).graph := by
  ext ⟨y, x⟩; simp only [mem_relAdj_iff_forall, LinearMap.mem_graph_iff]
  refine ⟨fun h ↦ ext_inner_right 𝕜 fun e ↦ ?_,
    fun h e f' hf' ↦ by rw [h, hf', LinearMap.adjoint_inner_left]⟩
  rw [h e (f e) rfl, LinearMap.adjoint_inner_left]

end RelAdjFiniteDimensional

section Symmetries

open scoped ComplexOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A linear relation `L : Submodule 𝕜 (E × E)` is Lagrange (self-adjoint) if `L = L.relAdj`. -/
def IsLagrangeRelation (L : Submodule 𝕜 (E × E)) : Prop := L = L.relAdj

/-- Definitional characterization of `Submodule.IsLagrangeRelation`. -/
theorem isLagrangeRelation_def (L : Submodule 𝕜 (E × E)) : L.IsLagrangeRelation ↔ L = L.relAdj :=
  Iff.rfl

/-- Characterization of Lagrange (self-adjoint) linear relations. -/
@[grind =] theorem isLagrangeRelation_iff {L : Submodule 𝕜 (E × E)} :
    L.IsLagrangeRelation ↔ L = L.relAdj :=
  Iff.rfl

/-- A linear relation `D : Submodule 𝕜 (E × E)` is Dirac (skew-adjoint) if `D = D.relAdj.relNeg`. -/
def IsDiracRelation (D : Submodule 𝕜 (E × E)) : Prop := D = D.relAdj.relNeg

/-- Definitional characterization of `Submodule.IsDiracRelation`. -/
theorem isDiracRelation_def (D : Submodule 𝕜 (E × E)) :
    D.IsDiracRelation ↔ D = D.relAdj.relNeg :=
  Iff.rfl

/-- Characterization of Dirac (skew-adjoint) linear relations. -/
@[grind =] theorem isDiracRelation_iff {D : Submodule 𝕜 (E × E)} :
    D.IsDiracRelation ↔ D = D.relAdj.relNeg :=
  Iff.rfl

/-- A linear relation `R : Submodule 𝕜 (E × E)` is resistive if `R ≤ R.relAdj` and
`⟪p.2, p.1⟫_𝕜 ≤ 0` for every `p ∈ R`. -/
def IsResistiveRelation (R : Submodule 𝕜 (E × E)) : Prop :=
  R ≤ R.relAdj ∧ ∀ p ∈ R, ⟪p.2, p.1⟫_𝕜 ≤ 0

/-- Definitional characterization of `Submodule.IsResistiveRelation`. -/
theorem isResistiveRelation_def (R : Submodule 𝕜 (E × E)) :
    R.IsResistiveRelation ↔ R ≤ R.relAdj ∧ ∀ p ∈ R, ⟪p.2, p.1⟫_𝕜 ≤ 0 :=
  Iff.rfl

/-- Characterization of resistive linear relations. -/
theorem isResistiveRelation_iff {R : Submodule 𝕜 (E × E)} :
    R.IsResistiveRelation ↔ R ≤ R.relAdj ∧ ∀ p ∈ R, ⟪p.2, p.1⟫_𝕜 ≤ 0 :=
  Iff.rfl

/-- A linear relation `R : Submodule 𝕜 (E × E)` is maximal resistive if it is resistive and every
resistive linear relation `R'` with `R ≤ R'` satisfies `R' = R`. -/
def IsMaximalResistiveRelation (R : Submodule 𝕜 (E × E)) : Prop :=
  R.IsResistiveRelation ∧ ∀ R' : Submodule 𝕜 (E × E), R ≤ R' → R'.IsResistiveRelation → R' = R

/-- Definitional characterization of `Submodule.IsMaximalResistiveRelation`. -/
theorem isMaximalResistiveRelation_def (R : Submodule 𝕜 (E × E)) :
    R.IsMaximalResistiveRelation ↔ R.IsResistiveRelation ∧
      ∀ R' : Submodule 𝕜 (E × E), R ≤ R' → R'.IsResistiveRelation → R' = R :=
  Iff.rfl

/-- Characterization of maximal resistive linear relations. -/
theorem isMaximalResistiveRelation_iff {R : Submodule 𝕜 (E × E)} :
    R.IsMaximalResistiveRelation ↔ R.IsResistiveRelation ∧
      ∀ R' : Submodule 𝕜 (E × E), R ≤ R' → R'.IsResistiveRelation → R' = R :=
  Iff.rfl

/-- A linear relation `M : Submodule 𝕜 (E × E)` is monotone (accretive) if
`0 ≤ RCLike.re ⟪p.2, p.1⟫_𝕜` for every `p ∈ M`. -/
def IsMonotoneRelation (M : Submodule 𝕜 (E × E)) : Prop :=
  ∀ p ∈ M, 0 ≤ RCLike.re ⟪p.2, p.1⟫_𝕜

/-- Definitional characterization of `Submodule.IsMonotoneRelation`. -/
theorem isMonotoneRelation_def (M : Submodule 𝕜 (E × E)) :
    M.IsMonotoneRelation ↔ ∀ p ∈ M, 0 ≤ RCLike.re ⟪p.2, p.1⟫_𝕜 :=
  Iff.rfl

/-- Characterization of monotone (accretive) linear relations. -/
theorem isMonotoneRelation_iff {M : Submodule 𝕜 (E × E)} :
    M.IsMonotoneRelation ↔ ∀ p ∈ M, 0 ≤ RCLike.re ⟪p.2, p.1⟫_𝕜 :=
  Iff.rfl

/-- A linear relation `M : Submodule 𝕜 (E × E)` is maximal monotone if it is monotone and every
monotone linear relation `M'` with `M ≤ M'` satisfies `M' = M`. -/
def IsMaximalMonotoneRelation (M : Submodule 𝕜 (E × E)) : Prop :=
  M.IsMonotoneRelation ∧ ∀ M' : Submodule 𝕜 (E × E), M ≤ M' → M'.IsMonotoneRelation → M' = M

/-- Definitional characterization of `Submodule.IsMaximalMonotoneRelation`. -/
theorem isMaximalMonotoneRelation_def (M : Submodule 𝕜 (E × E)) :
    M.IsMaximalMonotoneRelation ↔ M.IsMonotoneRelation ∧
      ∀ M' : Submodule 𝕜 (E × E), M ≤ M' → M'.IsMonotoneRelation → M' = M :=
  Iff.rfl

/-- Characterization of maximal monotone linear relations. -/
theorem isMaximalMonotoneRelation_iff {M : Submodule 𝕜 (E × E)} :
    M.IsMaximalMonotoneRelation ↔ M.IsMonotoneRelation ∧
      ∀ M' : Submodule 𝕜 (E × E), M ≤ M' → M'.IsMonotoneRelation → M' = M :=
  Iff.rfl

/-- Because `R ≤ R.relAdj` forces `⟪p.2, p.1⟫_𝕜` to be real, `R.IsResistiveRelation` is equivalent
to `R ≤ R.relAdj` and `RCLike.re ⟪p.2, p.1⟫_𝕜 ≤ 0` for all `p ∈ R`. -/
theorem isResistiveRelation_iff_re {R : Submodule 𝕜 (E × E)} :
    R.IsResistiveRelation ↔ R ≤ R.relAdj ∧ ∀ p ∈ R, RCLike.re ⟪p.2, p.1⟫_𝕜 ≤ 0 := by
  refine ⟨fun ⟨hsub, hle⟩ ↦ ⟨hsub, fun p hp ↦ by simpa using (RCLike.le_iff_re_im.mp (hle p hp)).1⟩,
    fun ⟨hsub, hre⟩ ↦ ⟨hsub, fun p hp ↦ ?_⟩⟩
  rw [RCLike.le_iff_re_im, map_zero, map_zero]
  refine ⟨hre p hp, ?_⟩
  have hsym0 : ⟪p.2, p.1⟫_𝕜 = ⟪p.1, p.2⟫_𝕜 := hsub hp p hp
  have him := congrArg RCLike.im (hsym0.trans (inner_conj_symm (𝕜 := 𝕜) p.1 p.2).symm)
  rw [RCLike.conj_im] at him
  linarith

/-- Every pair `p` in a Dirac relation satisfies `RCLike.re ⟪p.2, p.1⟫_𝕜 = 0`. -/
theorem IsDiracRelation.re_inner_eq_zero {D : Submodule 𝕜 (E × E)} (hD : D.IsDiracRelation)
    {p : E × E} (hp : p ∈ D) : RCLike.re ⟪p.2, p.1⟫_𝕜 = 0 := by
  have hp' : p ∈ D.relAdj.relNeg := hD ▸ hp
  have hskew0 : ⟪-p.2, p.1⟫_𝕜 = ⟪p.1, p.2⟫_𝕜 := mem_relNeg.mp hp' p hp
  have hre := congrArg RCLike.re (hskew0.trans (inner_conj_symm (𝕜 := 𝕜) p.1 p.2).symm)
  rw [inner_neg_left, map_neg, RCLike.conj_re] at hre
  linarith

/-- Every Dirac relation is monotone. -/
theorem IsDiracRelation.isMonotoneRelation {D : Submodule 𝕜 (E × E)} (hD : D.IsDiracRelation) :
    D.IsMonotoneRelation :=
  fun _ hp ↦ (hD.re_inner_eq_zero hp).symm.le

/-- Relational negation converts a resistive relation into a monotone relation. -/
theorem IsResistiveRelation.isMonotoneRelation_relNeg {R : Submodule 𝕜 (E × E)}
    (hR : R.IsResistiveRelation) : R.relNeg.IsMonotoneRelation := fun p hp ↦ by
  have hre : RCLike.re ⟪-p.2, p.1⟫_𝕜 ≤ 0 :=
    (isResistiveRelation_iff_re.mp hR).2 (p.1, -p.2) (mem_relNeg.mp hp)
  rw [inner_neg_left, map_neg] at hre
  linarith

/-- Relational inversion preserves the Lagrange property. -/
@[simp] theorem isLagrangeRelation_relInv_iff {L : Submodule 𝕜 (E × E)} :
    L.relInv.IsLagrangeRelation ↔ L.IsLagrangeRelation := by
  rw [isLagrangeRelation_iff, isLagrangeRelation_iff, relAdj_relInv, relInv_inj]

/-- Relational inversion preserves the Dirac property. -/
@[simp] theorem isDiracRelation_relInv_iff {D : Submodule 𝕜 (E × E)} :
    D.relInv.IsDiracRelation ↔ D.IsDiracRelation := by
  rw [isDiracRelation_iff, isDiracRelation_iff, relAdj_relInv, ← relInv_relNeg, relInv_inj]

/-- Relational inversion preserves resistiveness. -/
@[simp] theorem isResistiveRelation_relInv_iff {R : Submodule 𝕜 (E × E)} :
    R.relInv.IsResistiveRelation ↔ R.IsResistiveRelation := by
  rw [isResistiveRelation_iff_re, isResistiveRelation_iff_re, relAdj_relInv, relInv_le_relInv_iff]
  exact and_congr_right'
    ⟨fun h p hp ↦ by simpa [inner_re_symm] using h (p.2, p.1) (mem_relInv.mpr hp),
      fun h p hp ↦ by simpa [inner_re_symm] using h (p.2, p.1) (mem_relInv.mp hp)⟩

/-- Relational inversion preserves monotonicity. -/
@[simp] theorem isMonotoneRelation_relInv_iff {M : Submodule 𝕜 (E × E)} :
    M.relInv.IsMonotoneRelation ↔ M.IsMonotoneRelation :=
  ⟨fun h p hp ↦ by simpa [inner_re_symm] using h (p.2, p.1) (mem_relInv.mpr hp),
    fun h p hp ↦ by simpa [inner_re_symm] using h (p.2, p.1) (mem_relInv.mp hp)⟩

/-- Relational inversion preserves maximal resistiveness. -/
@[simp] theorem isMaximalResistiveRelation_relInv_iff {R : Submodule 𝕜 (E × E)} :
    R.relInv.IsMaximalResistiveRelation ↔ R.IsMaximalResistiveRelation := by
  have aux {S : Submodule 𝕜 (E × E)}
      (h : S.IsMaximalResistiveRelation) : S.relInv.IsMaximalResistiveRelation :=
    ⟨isResistiveRelation_relInv_iff.mpr h.1, fun R' hle hR' ↦ relInv_inj.mp (by
      rw [relInv_relInv]; exact h.2 R'.relInv (relInv_relInv S ▸ relInv_mono hle)
        (isResistiveRelation_relInv_iff.mpr hR'))⟩
  exact ⟨fun h ↦ relInv_relInv R ▸ aux h, aux⟩

/-- Relational inversion preserves maximal monotonicity. -/
@[simp] theorem isMaximalMonotoneRelation_relInv_iff {M : Submodule 𝕜 (E × E)} :
    M.relInv.IsMaximalMonotoneRelation ↔ M.IsMaximalMonotoneRelation := by
  have aux {S : Submodule 𝕜 (E × E)}
      (h : S.IsMaximalMonotoneRelation) : S.relInv.IsMaximalMonotoneRelation :=
    ⟨isMonotoneRelation_relInv_iff.mpr h.1, fun M' hle hM' ↦ relInv_inj.mp (by
      rw [relInv_relInv]; exact h.2 M'.relInv (relInv_relInv S ▸ relInv_mono hle)
        (isMonotoneRelation_relInv_iff.mpr hM'))⟩
  exact ⟨fun h ↦ relInv_relInv M ▸ aux h, aux⟩

private lemma relKer_le_relRange_orthogonal_of_monotone {M : Submodule 𝕜 (E × E)}
    (hM : M.IsMonotoneRelation) : M.relKer ≤ M.relRangeᗮ := by
  intro x hx f hf
  obtain ⟨e, hef⟩ := mem_relRange.mp hf
  by_contra hfx
  have hpos : 0 < ‖⟪f, x⟫_𝕜‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfx)
  let t : ℝ := (RCLike.re ⟪f, e⟫_𝕜 + 1) / ‖⟪f, x⟫_𝕜‖ ^ 2
  let c : 𝕜 := -(t : 𝕜) * starRingEnd 𝕜 ⟪f, x⟫_𝕜
  have hmem : (e + c • x, f) ∈ M := by
    have hcx : (c • x, (0 : E)) ∈ M := by simpa using M.smul_mem c (mem_relKer.mp hx)
    simpa using M.add_mem hef hcx
  have hre := hM (e + c • x, f) hmem
  dsimp at hre
  have hcalc : RCLike.re ⟪f, e + c • x⟫_𝕜 = RCLike.re ⟪f, e⟫_𝕜 - t * ‖⟪f, x⟫_𝕜‖ ^ 2 := by
    have hconj : starRingEnd 𝕜 ⟪f, x⟫_𝕜 * ⟪f, x⟫_𝕜 = (‖⟪f, x⟫_𝕜‖ ^ 2 : 𝕜) := by
      rw [mul_comm, RCLike.mul_conj]
    rw [inner_add_right, inner_smul_right, map_add]
    have hterm : c * ⟪f, x⟫_𝕜 = (-(t * ‖⟪f, x⟫_𝕜‖ ^ 2) : ℝ) := by
      calc c * ⟪f, x⟫_𝕜 = -(t : 𝕜) * (starRingEnd 𝕜 ⟪f, x⟫_𝕜 * ⟪f, x⟫_𝕜) := by ring
        _ = -(t : 𝕜) * (‖⟪f, x⟫_𝕜‖ ^ 2 : 𝕜) := by rw [hconj]
        _ = (-(t * ‖⟪f, x⟫_𝕜‖ ^ 2) : ℝ) := by push_cast; ring
    rw [hterm, RCLike.ofReal_re]; ring
  rw [hcalc, div_mul_cancel₀ _ hpos.ne'] at hre; linarith

private lemma four_mul_re_inner_eq_norm_sq_sub (e f : E) :
    4 * RCLike.re ⟪f, e⟫_𝕜 = ‖e + f‖ ^ 2 - ‖e - f‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), inner_re_symm f e]; ring

private lemma norm_sub_le_norm_add_of_monotone {M : Submodule 𝕜 (E × E)}
    (hM : M.IsMonotoneRelation) {p : E × E} (hp : p ∈ M) : ‖p.1 - p.2‖ ≤ ‖p.1 + p.2‖ := by
  have hre := hM p hp
  have h4 := four_mul_re_inner_eq_norm_sq_sub (𝕜 := 𝕜) p.1 p.2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private def cayleySumMap (M : Submodule 𝕜 (E × E)) : M →ₗ[𝕜] E :=
  (LinearMap.fst 𝕜 E E + LinearMap.snd 𝕜 E E) ∘ₗ M.subtype

private lemma cayleySumMap_injective {M : Submodule 𝕜 (E × E)} (hM : M.IsMonotoneRelation) :
    Function.Injective (cayleySumMap M) :=
  (injective_iff_map_eq_zero (cayleySumMap M)).mpr fun x hx ↦ by
    have hplus : x.val.1 + x.val.2 = 0 := hx
    have hle := norm_sub_le_norm_add_of_monotone hM x.property; rw [hplus, norm_zero] at hle
    have hminus : x.val.1 - x.val.2 = 0 := norm_le_zero_iff.mp hle
    have h1 : (2 : 𝕜) • x.val.1 = 0 := by
      rw [show (2 : 𝕜) • x.val.1 =
          (x.val.1 + x.val.2) + (x.val.1 - x.val.2) by module, hplus, hminus,
        add_zero]
    have h2 : (2 : 𝕜) • x.val.2 = 0 := by
      rw [show (2 : 𝕜) • x.val.2 =
          (x.val.1 + x.val.2) - (x.val.1 - x.val.2) by module, hplus, hminus,
        sub_zero]
    exact Subtype.ext (Prod.ext ((smul_eq_zero.mp h1).resolve_left two_ne_zero)
      ((smul_eq_zero.mp h2).resolve_left two_ne_zero))

private def invCayleyMap (V : E →ₗ[𝕜] E) : E →ₗ[𝕜] E × E :=
  LinearMap.prod ((2 : 𝕜)⁻¹ • (LinearMap.id + V)) ((2 : 𝕜)⁻¹ • (LinearMap.id - V))

private lemma invCayleyMap_apply (V : E →ₗ[𝕜] E) (u : E) :
    invCayleyMap V u = ((2 : 𝕜)⁻¹ • (u + V u), (2 : 𝕜)⁻¹ • (u - V u)) := rfl

private lemma invCayleyMap_fst_add_snd (V : E →ₗ[𝕜] E) (u : E) :
    (invCayleyMap V u).1 + (invCayleyMap V u).2 = u := by
  rw [invCayleyMap_apply, show (2 : 𝕜)⁻¹ • (u + V u) + (2 : 𝕜)⁻¹ • (u - V u) =
    (2 : 𝕜)⁻¹ • ((2 : 𝕜) • u) by module, inv_smul_smul₀ (two_ne_zero (α := 𝕜)) u]

private lemma invCayleyMap_fst_sub_snd (V : E →ₗ[𝕜] E) (u : E) :
    (invCayleyMap V u).1 - (invCayleyMap V u).2 = V u := by
  rw [invCayleyMap_apply, show (2 : 𝕜)⁻¹ • (u + V u) - (2 : 𝕜)⁻¹ • (u - V u) =
    (2 : 𝕜)⁻¹ • ((2 : 𝕜) • V u) by module, inv_smul_smul₀ (two_ne_zero (α := 𝕜)) (V u)]

private lemma invCayleyMap_eq_of_apply {V : E →ₗ[𝕜] E} {p : E × E}
    (hVp : V (p.1 + p.2) = p.1 - p.2) : invCayleyMap V (p.1 + p.2) = p := by
  rw [invCayleyMap_apply, hVp]; ext
  · rw [show (2 : 𝕜)⁻¹ • ((p.1 + p.2) + (p.1 - p.2)) = (2 : 𝕜)⁻¹ • ((2 : 𝕜) • p.1) by module,
      inv_smul_smul₀ (two_ne_zero (α := 𝕜)) p.1]
  · rw [show (2 : 𝕜)⁻¹ • ((p.1 + p.2) - (p.1 - p.2)) = (2 : 𝕜)⁻¹ • ((2 : 𝕜) • p.2) by module,
      inv_smul_smul₀ (two_ne_zero (α := 𝕜)) p.2]

private lemma invCayleyMap_injective (V : E →ₗ[𝕜] E) : Function.Injective (invCayleyMap V) :=
  (injective_iff_map_eq_zero (invCayleyMap V)).mpr fun u hu ↦ by
    simpa [hu] using (invCayleyMap_fst_add_snd V u).symm

private lemma isMonotone_and_finrank_range_invCayleyMap {V : E →ₗ[𝕜] E}
    (hV : ∀ u : E, ‖V u‖ ≤ ‖u‖) :
    (LinearMap.range (invCayleyMap V)).IsMonotoneRelation ∧
      Module.finrank 𝕜 (LinearMap.range (invCayleyMap V)) = Module.finrank 𝕜 E := by
  refine ⟨?_, LinearMap.finrank_range_of_inj (invCayleyMap_injective V)⟩
  rintro _ ⟨u, rfl⟩
  have hsq : ‖V u‖ ^ 2 ≤ ‖u‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hV u)
  have h4 := four_mul_re_inner_eq_norm_sq_sub (𝕜 := 𝕜) (invCayleyMap V u).1 (invCayleyMap V u).2
  rw [invCayleyMap_fst_add_snd, invCayleyMap_fst_sub_snd] at h4; linarith

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

private lemma finrank_bot_prod (S : Submodule 𝕜 E) :
    Module.finrank 𝕜 ((⊥ : Submodule 𝕜 E).prod S) = Module.finrank 𝕜 S := by
  rw [(Submodule.prodEquiv (⊥ : Submodule 𝕜 E) S).finrank_eq, Module.finrank_prod, finrank_bot,
    zero_add]

/-- Every Lagrange relation on finite-dimensional `E` has `finrank 𝕜 L = finrank 𝕜 E`. -/
theorem IsLagrangeRelation.finrank_eq {L : Submodule 𝕜 (E × E)} (hL : L.IsLagrangeRelation) :
    Module.finrank 𝕜 L = Module.finrank 𝕜 E := by
  have h := finrank_add_finrank_relAdj L; rw [← hL] at h; omega

/-- On finite-dimensional `E`, `L` is Lagrange iff `L ≤ L.relAdj` and
`Module.finrank 𝕜 L = Module.finrank 𝕜 E`. -/
theorem isLagrangeRelation_iff_le_and_finrank {L : Submodule 𝕜 (E × E)} :
    L.IsLagrangeRelation ↔ L ≤ L.relAdj ∧ Module.finrank 𝕜 L = Module.finrank 𝕜 E := by
  refine ⟨fun hL ↦ ⟨hL.le, hL.finrank_eq⟩, fun ⟨hle, hdim⟩ ↦ ?_⟩
  have h := finrank_add_finrank_relAdj L
  rw [hdim] at h
  exact eq_of_le_of_finrank_eq hle (by rw [hdim]; omega)

/-- Every Dirac relation on finite-dimensional `E` has `finrank 𝕜 D = finrank 𝕜 E`. -/
theorem IsDiracRelation.finrank_eq {D : Submodule 𝕜 (E × E)} (hD : D.IsDiracRelation) :
    Module.finrank 𝕜 D = Module.finrank 𝕜 E := by
  have h₁ := finrank_add_finrank_relAdj D
  have h₂ : Module.finrank 𝕜 D = Module.finrank 𝕜 D.relAdj := by conv_lhs => rw [hD, finrank_relNeg]
  omega

/-- On finite-dimensional `E`, `D` is Dirac iff `D ≤ D.relAdj.relNeg` and
`Module.finrank 𝕜 D = Module.finrank 𝕜 E`. -/
theorem isDiracRelation_iff_le_and_finrank {D : Submodule 𝕜 (E × E)} :
    D.IsDiracRelation ↔ D ≤ D.relAdj.relNeg ∧ Module.finrank 𝕜 D = Module.finrank 𝕜 E := by
  refine ⟨fun hD ↦ ⟨hD.le, hD.finrank_eq⟩, fun ⟨hle, hdim⟩ ↦ ?_⟩
  have h := finrank_add_finrank_relAdj D
  rw [hdim] at h
  have hneg : Module.finrank 𝕜 D.relAdj.relNeg = Module.finrank 𝕜 D.relAdj := finrank_relNeg _
  exact eq_of_le_of_finrank_eq hle (by rw [hdim]; omega)

private lemma finrank_eq_finrank_relDom_add_finrank_relIndet (L : Submodule 𝕜 (E × E)) :
    Module.finrank 𝕜 L = Module.finrank 𝕜 L.relDom + Module.finrank 𝕜 L.relIndet := by
  let π₁ : L →ₗ[𝕜] E := LinearMap.fst 𝕜 E E ∘ₗ L.subtype
  have hran : LinearMap.range π₁ = L.relDom := by
    rw [LinearMap.range_comp, range_subtype, L.relDom_def]
  let eKer : LinearMap.ker π₁ ≃ₗ[𝕜] L.relIndet :=
    { toFun := fun x ↦ ⟨x.val.val.2, mem_relIndet.mpr ((show x.val.val.1 =
        0 from x.property) ▸ x.val.property)⟩
      invFun := fun y ↦ ⟨⟨(0, y.val), mem_relIndet.mp y.property⟩, rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
      right_inv := fun _ ↦ rfl }
  rw [← LinearMap.finrank_range_add_finrank_ker π₁, hran, eKer.finrank_eq]

private lemma exists_isResistiveRelation_finrank_eq {R : Submodule 𝕜 (E × E)}
    (hR : R.IsResistiveRelation) :
    ∃ R', R ≤ R' ∧ R'.IsResistiveRelation ∧ Module.finrank 𝕜 R' = Module.finrank 𝕜 E := by
  -- Step 1: Adjoin `{0} × (dom R)ᗮ` to `R`.
  let W : Submodule 𝕜 (E × E) := (⊥ : Submodule 𝕜 E).prod R.relDomᗮ
  refine ⟨R ⊔ W, le_sup_left, ⟨?_, ?_⟩, ?_⟩
  · -- Step 2: Check symmetry `R ⊔ W ≤ (R ⊔ W).relAdj` using orthogonality to `dom R`.
    intro p hp q hq
    obtain ⟨r₁, hr₁, w₁, hw₁, rfl⟩ := mem_sup.mp hp
    obtain ⟨r₂, hr₂, w₂, hw₂, rfl⟩ := mem_sup.mp hq
    have hw₁1 : w₁.1 = 0 := (mem_bot 𝕜).mp hw₁.1
    have hw₂1 : w₂.1 = 0 := (mem_bot 𝕜).mp hw₂.1
    simp only [Prod.fst_add, Prod.snd_add, hw₁1, hw₂1, add_zero, inner_add_left, inner_add_right,
      inner_left_of_mem_orthogonal (mem_relDom.mpr ⟨r₂.2, hr₂⟩) hw₁.2,
      inner_right_of_mem_orthogonal (mem_relDom.mpr ⟨r₁.2, hr₁⟩) hw₂.2]
    exact hR.1 hr₁ r₂ hr₂
  · -- Step 3: Check nonpositivity `⟪p.2, p.1⟫_𝕜 ≤ 0` on `R ⊔ W`.
    intro p hp
    obtain ⟨r₁, hr₁, w₁, hw₁, rfl⟩ := mem_sup.mp hp
    have hw₁1 : w₁.1 = 0 := (mem_bot 𝕜).mp hw₁.1
    simp only [Prod.fst_add, Prod.snd_add, hw₁1, add_zero, inner_add_left,
      inner_left_of_mem_orthogonal (mem_relDom.mpr ⟨r₁.2, hr₁⟩) hw₁.2]
    exact hR.2 r₁ hr₁
  · -- Step 4: Compute `finrank 𝕜 (R ⊔ W) = finrank 𝕜 E` via Grassmann's formula.
    have hind : R.relIndet ≤ R.relDomᗮ := relIndet_relAdj R ▸ relIndet_mono hR.1
    have hinf : R ⊓ W = (⊥ : Submodule 𝕜 E).prod R.relIndet := by
      ext ⟨e, f⟩
      simp only [W, mem_inf, mem_prod, mem_bot, mem_relIndet]
      refine ⟨fun ⟨hef, rfl, _⟩ ↦ ⟨rfl, hef⟩, ?_⟩
      rintro ⟨rfl, hef⟩
      exact ⟨hef, rfl, hind (mem_relIndet.mpr hef)⟩
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq R W
    rw [hinf, finrank_bot_prod, finrank_bot_prod, finrank_eq_finrank_relDom_add_finrank_relIndet R]
      at hgrass
    have horth := R.relDom.finrank_add_finrank_orthogonal
    omega

/-- On finite-dimensional `E`, `R` is maximal resistive iff `R` is resistive and
`Module.finrank 𝕜 R = Module.finrank 𝕜 E`. -/
theorem isMaximalResistiveRelation_iff_finrank {R : Submodule 𝕜 (E × E)} :
    R.IsMaximalResistiveRelation ↔
      R.IsResistiveRelation ∧ Module.finrank 𝕜 R = Module.finrank 𝕜 E := by
  refine ⟨fun ⟨hR, hmax⟩ ↦ ⟨hR, ?_⟩, fun ⟨hR, hdim⟩ ↦ ⟨hR, fun R' hle hR' ↦ ?_⟩⟩
  · obtain ⟨R', hle, hR', hdim'⟩ := exists_isResistiveRelation_finrank_eq hR
    exact hmax R' hle hR' ▸ hdim'
  · have h₁ := finrank_add_finrank_relAdj R'
    have h₂ := Submodule.finrank_mono hR'.1
    have h₃ := Submodule.finrank_mono hle
    exact (eq_of_le_of_finrank_eq hle (by rw [hdim] at h₃ ⊢; omega)).symm

/-- Every maximal resistive relation on finite-dimensional `E` has `finrank 𝕜 R = finrank 𝕜 E`. -/
theorem IsMaximalResistiveRelation.finrank_eq {R : Submodule 𝕜 (E × E)}
    (hR : R.IsMaximalResistiveRelation) : Module.finrank 𝕜 R = Module.finrank 𝕜 E :=
  (isMaximalResistiveRelation_iff_finrank.mp hR).2

/-- Every maximal resistive relation on finite-dimensional `E` is a Lagrange relation. -/
theorem IsMaximalResistiveRelation.isLagrangeRelation {R : Submodule 𝕜 (E × E)}
    (hR : R.IsMaximalResistiveRelation) : R.IsLagrangeRelation :=
  isLagrangeRelation_iff_le_and_finrank.mpr ⟨hR.1.1, hR.finrank_eq⟩

/-- Every resistive linear relation `R` on finite-dimensional `E` admits an explicit maximal
resistive extension `R ⊔ (⊥ : Submodule 𝕜 E).prod R.relDomᗮ`. -/
theorem IsResistiveRelation.exists_isMaximalResistiveRelation {R : Submodule 𝕜 (E × E)}
    (hR : R.IsResistiveRelation) :
    ∃ R' : Submodule 𝕜 (E × E), R ≤ R' ∧ R'.IsMaximalResistiveRelation :=
  let ⟨R', hle, hR', hdim⟩ := exists_isResistiveRelation_finrank_eq hR
  ⟨R', hle, isMaximalResistiveRelation_iff_finrank.mpr ⟨hR', hdim⟩⟩

private lemma exists_isMonotoneRelation_finrank_eq {M : Submodule 𝕜 (E × E)}
    (hM : M.IsMonotoneRelation) :
    ∃ M', M ≤ M' ∧ M'.IsMonotoneRelation ∧ Module.finrank 𝕜 M' = Module.finrank 𝕜 E := by
  -- Step 1: Build the Cayley contraction `V₀ : D →ₗ[𝕜] E` on `D = range (e + f)`.
  let D : Submodule 𝕜 E := LinearMap.range (cayleySumMap M)
  have : CompleteSpace D := FiniteDimensional.completeSpace 𝕜 D
  let eD : M ≃ₗ[𝕜] D := LinearEquiv.ofInjective (cayleySumMap M) (cayleySumMap_injective hM)
  let V₀ : D →ₗ[𝕜] E :=
    ((LinearMap.fst 𝕜 E E - LinearMap.snd 𝕜 E E) ∘ₗ M.subtype) ∘ₗ eD.symm.toLinearMap
  have hV₀ : ∀ u : D, ‖V₀ u‖ ≤ ‖(u : E)‖ := fun u ↦ by
    have hu : (eD.symm u).val.1 + (eD.symm u).val.2 = (u : E) :=
      congrArg Subtype.val (eD.apply_symm_apply u)
    rw [← hu]
    exact norm_sub_le_norm_add_of_monotone hM (eD.symm u).property
  -- Step 2: Extend `V₀` to a global contraction `V : E →ₗ[𝕜] E` via orthogonal projection onto `D`.
  let V : E →ₗ[𝕜] E := V₀ ∘ₗ D.orthogonalProjectionOnto.toLinearMap
  have hV : ∀ x : E, ‖V x‖ ≤ ‖x‖ := fun x ↦
    (hV₀ (D.orthogonalProjectionOnto x)).trans (D.norm_starProjection_apply_le x)
  -- Step 3: Invert the Cayley transform and verify `M ≤ range (invCayleyMap V)`.
  obtain ⟨hMr, hdim⟩ := isMonotone_and_finrank_range_invCayleyMap hV
  refine ⟨LinearMap.range (invCayleyMap V), fun p hp ↦ ?_, hMr, hdim⟩
  have hmemD : p.1 + p.2 ∈ D := ⟨⟨p, hp⟩, rfl⟩
  have heD : eD.symm ⟨p.1 + p.2, hmemD⟩ = ⟨p, hp⟩ :=
    eD.injective ((eD.apply_symm_apply ⟨p.1 + p.2, hmemD⟩).trans (Subtype.ext rfl))
  have hVp : V (p.1 + p.2) = p.1 - p.2 := by
    change V₀ (D.orthogonalProjectionOnto (p.1 + p.2)) = p.1 - p.2
    rw [D.orthogonalProjectionOnto_mem_subspace_eq_self ⟨p.1 + p.2, hmemD⟩]
    change (eD.symm ⟨p.1 + p.2, hmemD⟩).val.1 - (eD.symm ⟨p.1 + p.2, hmemD⟩).val.2 = p.1 - p.2
    rw [heD]
  exact ⟨p.1 + p.2, invCayleyMap_eq_of_apply hVp⟩

/-- On finite-dimensional `E`, `M` is maximal monotone iff `M` is monotone and
`Module.finrank 𝕜 M = Module.finrank 𝕜 E`. -/
theorem isMaximalMonotoneRelation_iff_finrank {M : Submodule 𝕜 (E × E)} :
    M.IsMaximalMonotoneRelation ↔
      M.IsMonotoneRelation ∧ Module.finrank 𝕜 M = Module.finrank 𝕜 E := by
  refine ⟨fun ⟨hM, hmax⟩ ↦ ⟨hM, ?_⟩, fun ⟨hM, hdim⟩ ↦ ⟨hM, fun M' hle hM' ↦ ?_⟩⟩
  · obtain ⟨M', hle, hM', hdim'⟩ := exists_isMonotoneRelation_finrank_eq hM
    exact hmax M' hle hM' ▸ hdim'
  · have h₁ : Module.finrank 𝕜 M' ≤ Module.finrank 𝕜 E :=
      LinearMap.finrank_range_of_inj (cayleySumMap_injective hM') ▸
        Submodule.finrank_le (LinearMap.range (cayleySumMap M'))
    have h₂ := Submodule.finrank_mono hle
    exact (eq_of_le_of_finrank_eq hle (by rw [hdim] at h₂ ⊢; omega)).symm

/-- Every maximal monotone relation on finite-dimensional `E` has `finrank 𝕜 M = finrank 𝕜 E`. -/
theorem IsMaximalMonotoneRelation.finrank_eq {M : Submodule 𝕜 (E × E)}
    (hM : M.IsMaximalMonotoneRelation) : Module.finrank 𝕜 M = Module.finrank 𝕜 E :=
  (isMaximalMonotoneRelation_iff_finrank.mp hM).2

/-- Every Dirac relation on finite-dimensional `E` is maximal monotone. -/
theorem IsDiracRelation.isMaximalMonotoneRelation {D : Submodule 𝕜 (E × E)}
    (hD : D.IsDiracRelation) : D.IsMaximalMonotoneRelation :=
  isMaximalMonotoneRelation_iff_finrank.mpr ⟨hD.isMonotoneRelation, hD.finrank_eq⟩

/-- On finite-dimensional `E`, relational negation converts a maximal resistive relation into a
maximal monotone relation. -/
theorem IsMaximalResistiveRelation.isMaximalMonotoneRelation_relNeg {R : Submodule 𝕜 (E × E)}
    (hR : R.IsMaximalResistiveRelation) : R.relNeg.IsMaximalMonotoneRelation :=
  isMaximalMonotoneRelation_iff_finrank.mpr
    ⟨hR.1.isMonotoneRelation_relNeg, (finrank_relNeg R).trans hR.finrank_eq⟩

/-- Every monotone linear relation `M` on finite-dimensional `E` admits an explicit maximal
monotone extension obtained by extending its Cayley contraction via `Submodule.starProjection`. -/
theorem IsMonotoneRelation.exists_isMaximalMonotoneRelation {M : Submodule 𝕜 (E × E)}
    (hM : M.IsMonotoneRelation) :
    ∃ M' : Submodule 𝕜 (E × E), M ≤ M' ∧ M'.IsMaximalMonotoneRelation :=
  let ⟨M', hle, hM', hdim⟩ := exists_isMonotoneRelation_finrank_eq hM
  ⟨M', hle, isMaximalMonotoneRelation_iff_finrank.mpr ⟨hM', hdim⟩⟩

/-- In finite dimensions, `L.relAdj` is Lagrange if and only if `L` is Lagrange. -/
@[simp] theorem isLagrangeRelation_relAdj_iff {L : Submodule 𝕜 (E × E)} :
    L.relAdj.IsLagrangeRelation ↔ L.IsLagrangeRelation := by
  rw [isLagrangeRelation_iff, isLagrangeRelation_iff, relAdj_relAdj, eq_comm]

/-- In finite dimensions, `D.relAdj` is Dirac if and only if `D` is Dirac. -/
@[simp] theorem isDiracRelation_relAdj_iff {D : Submodule 𝕜 (E × E)} :
    D.relAdj.IsDiracRelation ↔ D.IsDiracRelation := by
  rw [isDiracRelation_iff, isDiracRelation_iff, relAdj_relAdj]
  exact ⟨fun h ↦ by simpa using congrArg relNeg h.symm,
    fun h ↦ by simpa using congrArg relNeg h.symm⟩

/-- In finite dimensions, `R.relAdj` is maximal resistive iff `R` is maximal resistive. -/
@[simp] theorem isMaximalResistiveRelation_relAdj_iff {R : Submodule 𝕜 (E × E)} :
    R.relAdj.IsMaximalResistiveRelation ↔ R.IsMaximalResistiveRelation := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [← h.isLagrangeRelation]⟩
  have h' := h.isLagrangeRelation
  rw [isLagrangeRelation_iff, relAdj_relAdj] at h'
  rwa [← h']

private lemma norm_adjoint_le_of_contraction {V : E →ₗ[𝕜] E} (hV : ∀ u : E, ‖V u‖ ≤ ‖u‖)
    (v : E) : ‖LinearMap.adjoint V v‖ ≤ ‖v‖ := by
  by_cases h0 : ‖LinearMap.adjoint V v‖ = 0
  · rw [h0]
    exact norm_nonneg v
  · have hpos : 0 < ‖LinearMap.adjoint V v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖LinearMap.adjoint V v‖ ^ 2 ≤ ‖v‖ * ‖LinearMap.adjoint V v‖ := by
      calc ‖LinearMap.adjoint V v‖ ^ 2
        _ = RCLike.re ⟪LinearMap.adjoint V v, LinearMap.adjoint V v⟫_𝕜 := by
            rw [inner_self_eq_norm_sq (𝕜 := 𝕜)]
        _ = RCLike.re ⟪v, V (LinearMap.adjoint V v)⟫_𝕜 := by rw [LinearMap.adjoint_inner_left]
        _ ≤ ‖⟪v, V (LinearMap.adjoint V v)⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖v‖ * ‖V (LinearMap.adjoint V v)‖ := norm_inner_le_norm v _
        _ ≤ ‖v‖ * ‖LinearMap.adjoint V v‖ := mul_le_mul_of_nonneg_left (hV _) (norm_nonneg v)
    nlinarith

private lemma isMaximalMonotoneRelation_relAdj {M : Submodule 𝕜 (E × E)}
    (hM : M.IsMaximalMonotoneRelation) : M.relAdj.IsMaximalMonotoneRelation := by
  -- Step 1: Represent `M` as the inverse Cayley image of a global contraction `V : E →ₗ[𝕜] E`.
  let D : Submodule 𝕜 E := LinearMap.range (cayleySumMap M)
  have hDtop : D = ⊤ := eq_top_of_finrank_eq
    ((LinearMap.finrank_range_of_inj (cayleySumMap_injective hM.1)).trans hM.finrank_eq)
  let eE : M ≃ₗ[𝕜] E :=
    (LinearEquiv.ofInjective (cayleySumMap M) (cayleySumMap_injective hM.1)).trans
      (LinearEquiv.ofTop D hDtop)
  let V : E →ₗ[𝕜] E := ((LinearMap.fst 𝕜 E E - LinearMap.snd 𝕜 E E) ∘ₗ M.subtype) ∘ₗ
    eE.symm.toLinearMap
  have hV : ∀ u : E, ‖V u‖ ≤ ‖u‖ := fun u ↦
    (norm_sub_le_norm_add_of_monotone hM.1 (eE.symm u).property).trans_eq
      (congrArg norm (eE.apply_symm_apply u))
  have hMrange : M = LinearMap.range (invCayleyMap V) := by
    refine eq_of_le_of_finrank_eq (fun p hp ↦ ?_)
      (hM.finrank_eq.trans (LinearMap.finrank_range_of_inj (invCayleyMap_injective V)).symm)
    have heE : eE.symm (p.1 + p.2) = ⟨p, hp⟩ :=
      eE.injective ((eE.apply_symm_apply (p.1 + p.2)).trans rfl)
    have hVp : V (p.1 + p.2) = p.1 - p.2 := by
      change (eE.symm (p.1 + p.2)).val.1 - (eE.symm (p.1 + p.2)).val.2 = p.1 - p.2
      rw [heE]
    exact ⟨p.1 + p.2, invCayleyMap_eq_of_apply hVp⟩
  -- Step 2: Show the inverse Cayley image of the adjoint contraction `W = V*` equals `M.relAdj`.
  let W := LinearMap.adjoint V
  have hW : ∀ v : E, ‖W v‖ ≤ ‖v‖ := norm_adjoint_le_of_contraction hV
  have hN_le : LinearMap.range (invCayleyMap W) ≤ M.relAdj := by
    rintro _ ⟨v, rfl⟩ q hq
    rw [hMrange] at hq
    obtain ⟨u, rfl⟩ := hq
    rw [invCayleyMap_apply, invCayleyMap_apply]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    rw [LinearMap.adjoint_inner_left V u v]
    ring
  have hdimAdj : Module.finrank 𝕜 M.relAdj = Module.finrank 𝕜 E := by
    have h := finrank_add_finrank_relAdj M
    have hm := hM.finrank_eq
    omega
  have hN_eq : LinearMap.range (invCayleyMap W) = M.relAdj :=
    eq_of_le_of_finrank_eq hN_le
      ((LinearMap.finrank_range_of_inj (invCayleyMap_injective W)).trans hdimAdj.symm)
  exact hN_eq ▸ isMaximalMonotoneRelation_iff_finrank.mpr
    (isMonotone_and_finrank_range_invCayleyMap hW)

/-- In finite dimensions, `M.relAdj` is maximal monotone iff `M` is maximal monotone. -/
@[simp] theorem isMaximalMonotoneRelation_relAdj_iff {M : Submodule 𝕜 (E × E)} :
    M.relAdj.IsMaximalMonotoneRelation ↔ M.IsMaximalMonotoneRelation :=
  ⟨fun h ↦ relAdj_relAdj M ▸ isMaximalMonotoneRelation_relAdj h, isMaximalMonotoneRelation_relAdj⟩

/-- Every Lagrange relation on finite-dimensional `E` satisfies `L.relRange = L.relKerᗮ`. -/
theorem IsLagrangeRelation.relRange_eq_relKer_orthogonal {L : Submodule 𝕜 (E × E)}
    (hL : L.IsLagrangeRelation) : L.relRange = L.relKerᗮ := by
  rw [relRange_eq_relKer_relAdj_orthogonal, ← hL]

/-- Every Dirac relation on finite-dimensional `E` satisfies `D.relRange = D.relKerᗮ`. -/
theorem IsDiracRelation.relRange_eq_relKer_orthogonal {D : Submodule 𝕜 (E × E)}
    (hD : D.IsDiracRelation) : D.relRange = D.relKerᗮ := by
  have hker : D.relKer = D.relAdj.relKer := by conv_lhs => rw [hD, relKer_relNeg]
  rw [relRange_eq_relKer_relAdj_orthogonal, hker]

/-- Every maximal resistive relation on finite-dimensional `E` has `R.relRange = R.relKerᗮ`. -/
theorem IsMaximalResistiveRelation.relRange_eq_relKer_orthogonal {R : Submodule 𝕜 (E × E)}
    (hR : R.IsMaximalResistiveRelation) : R.relRange = R.relKerᗮ :=
  hR.isLagrangeRelation.relRange_eq_relKer_orthogonal

/-- Every maximal monotone relation on finite-dimensional `E` has `M.relRange = M.relKerᗮ`. -/
theorem IsMaximalMonotoneRelation.relRange_eq_relKer_orthogonal {M : Submodule 𝕜 (E × E)}
    (hM : M.IsMaximalMonotoneRelation) : M.relRange = M.relKerᗮ := by
  have h₁ : M.relKer ≤ M.relAdj.relKer := relKer_relAdj M ▸
    relKer_le_relRange_orthogonal_of_monotone hM.1
  have h₂ : M.relAdj.relKer ≤ M.relKer := by
    have hle := relKer_le_relRange_orthogonal_of_monotone (isMaximalMonotoneRelation_relAdj hM).1
    rwa [← relKer_relAdj, relAdj_relAdj] at hle
  rw [relRange_eq_relKer_relAdj_orthogonal, le_antisymm h₁ h₂]

end FiniteDimensional

end Symmetries

section Witnesses

open scoped ComplexOrder

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def e2Single0 : E2 := EuclideanSpace.single 0 (1 : ℂ)

private lemma inner_e2Single0_self : ⟪e2Single0, e2Single0⟫_ℂ = 1 := by
  simp [e2Single0]

private lemma finrank_graph_endo (f : E2 →ₗ[ℂ] E2) :
    Module.finrank ℂ f.graph = Module.finrank ℂ E2 := by
  have heq : f.graph = LinearMap.range (LinearMap.id.prod f) := by
    ext ⟨_, _⟩
    simp [eq_comm]
  rw [heq]
  exact LinearMap.finrank_range_of_inj fun _ _ hxy ↦ congrArg Prod.fst hxy

private lemma adjoint_smul_id (c : ℂ) :
    LinearMap.adjoint (c • (LinearMap.id : E2 →ₗ[ℂ] E2)) =
      (starRingEnd ℂ c) • (LinearMap.id : E2 →ₗ[ℂ] E2) :=
  LinearMap.ext fun _ ↦ ext_inner_right ℂ fun _ ↦ by
    rw [LinearMap.adjoint_inner_left]
    simp [inner_smul_left, inner_smul_right]

private lemma not_isLagrange_smul_id {c : ℂ} (hc : Complex.im c ≠ 0) :
    ¬ ((c • (LinearMap.id : E2 →ₗ[ℂ] E2)).graph).IsLagrangeRelation := fun hLag ↦ by
  rw [isLagrangeRelation_iff, relAdj_graph, adjoint_smul_id] at hLag
  have hmem : (e2Single0, c • e2Single0) ∈
      ((starRingEnd ℂ c) • (LinearMap.id : E2 →ₗ[ℂ] E2)).graph :=
    hLag ▸ (by simp : (e2Single0, c • e2Single0) ∈ (c • (LinearMap.id : E2 →ₗ[ℂ] E2)).graph)
  have h0 := congrArg (fun v : E2 ↦ Complex.im (v 0)) ((LinearMap.mem_graph_iff _ _).mp hmem)
  simp only [e2Single0, Fin.isValue, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, Complex.conj_im] at h0
  exact hc (by linarith)

private lemma not_isResistive_of_not_isLagrange_endo {f : E2 →ₗ[ℂ] E2}
    (hf : ¬ f.graph.IsLagrangeRelation) : ¬ f.graph.IsResistiveRelation := fun hres ↦
  hf (isMaximalResistiveRelation_iff_finrank.mpr ⟨hres, finrank_graph_endo f⟩).isLagrangeRelation

/-- `(-id).graph` on `EuclideanSpace ℂ (Fin 2)` is maximal resistive, not monotone, not Dirac. -/
theorem exists_isMaximalResistive_not_monotone_not_dirac_c2 :
    ∃ R : Submodule ℂ (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      R.IsMaximalResistiveRelation ∧ R.IsLagrangeRelation ∧
        ¬ R.IsMonotoneRelation ∧ ¬ R.IsDiracRelation := by
  let f : E2 →ₗ[ℂ] E2 := -LinearMap.id
  have hLag : f.graph.IsLagrangeRelation := by
    rw [isLagrangeRelation_iff, relAdj_graph, map_neg, LinearMap.adjoint_id]
  have hnotMon : ¬ f.graph.IsMonotoneRelation := fun hmon ↦ by
    have hre : 0 ≤ RCLike.re ⟪-e2Single0, e2Single0⟫_ℂ := hmon (e2Single0, -e2Single0) (by simp [f])
    rw [inner_neg_left, inner_e2Single0_self] at hre
    norm_num at hre
  have hRes : f.graph.IsResistiveRelation := isResistiveRelation_iff_re.mpr ⟨hLag.le, by
    rintro ⟨x, y⟩ hxy
    have hy : y = -x := (LinearMap.mem_graph_iff f (x, y)).mp hxy
    change RCLike.re ⟪y, x⟫_ℂ ≤ 0
    rw [hy, inner_neg_left, map_neg, inner_self_eq_norm_sq (𝕜 := ℂ)]
    linarith [sq_nonneg ‖x‖]⟩
  exact ⟨f.graph, isMaximalResistiveRelation_iff_finrank.mpr ⟨hRes, finrank_graph_endo f⟩, hLag,
    hnotMon, fun hD ↦ hnotMon hD.isMonotoneRelation⟩

/-- `id.graph` on `EuclideanSpace ℂ (Fin 2)` is Lagrange and maximal monotone, not resistive or
Dirac. -/
theorem exists_isLagrange_isMaximalMonotone_not_resistive_not_dirac_c2 :
    ∃ L : Submodule ℂ (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      L.IsLagrangeRelation ∧ L.IsMaximalMonotoneRelation ∧
        ¬ L.IsResistiveRelation ∧ ¬ L.IsDiracRelation := by
  let f : E2 →ₗ[ℂ] E2 := LinearMap.id
  refine ⟨f.graph, ?_, isMaximalMonotoneRelation_iff_finrank.mpr ⟨?_, finrank_graph_endo f⟩,
    ?_, ?_⟩
  · rw [isLagrangeRelation_iff, relAdj_graph, LinearMap.adjoint_id]
  · rintro ⟨x, y⟩ hxy
    have hy : y = x := (LinearMap.mem_graph_iff f (x, y)).mp hxy
    change 0 ≤ RCLike.re ⟪y, x⟫_ℂ
    rw [hy, inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact sq_nonneg ‖x‖
  · intro hres
    have hre : RCLike.re ⟪e2Single0, e2Single0⟫_ℂ ≤ 0 :=
      (isResistiveRelation_iff_re.mp hres).2 (e2Single0, e2Single0) (by simp [f])
    rw [inner_e2Single0_self] at hre
    norm_num at hre
  · intro hD
    have hre : RCLike.re ⟪e2Single0, e2Single0⟫_ℂ = 0 :=
      hD.re_inner_eq_zero (p := (e2Single0, e2Single0)) (by simp [f])
    rw [inner_e2Single0_self] at hre
    norm_num at hre

/-- `(I • id).graph` on `EuclideanSpace ℂ (Fin 2)` is Dirac, not Lagrange, not resistive. -/
theorem exists_isDirac_not_lagrange_c2 :
    ∃ D : Submodule ℂ (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      D.IsDiracRelation ∧ D.IsMaximalMonotoneRelation ∧
        ¬ D.IsLagrangeRelation ∧ ¬ D.IsResistiveRelation := by
  let f : E2 →ₗ[ℂ] E2 := Complex.I • LinearMap.id
  have hadj : LinearMap.adjoint f = -f := by
    rw [adjoint_smul_id]
    simp [f, neg_smul]
  have hD : f.graph.IsDiracRelation := by
    rw [isDiracRelation_iff, relAdj_graph, hadj, relNeg_graph, neg_neg]
  have hnotLag : ¬ f.graph.IsLagrangeRelation := not_isLagrange_smul_id (by simp)
  exact ⟨f.graph, hD, hD.isMaximalMonotoneRelation, hnotLag,
    not_isResistive_of_not_isLagrange_endo hnotLag⟩

/-- `((1 + I) • id).graph` on `EuclideanSpace ℂ (Fin 2)` is maximal monotone, not Lagrange, Dirac,
or resistive. -/
theorem exists_isMaximalMonotone_not_lagrange_not_dirac_c2 :
    ∃ M : Submodule ℂ (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      M.IsMaximalMonotoneRelation ∧ ¬ M.IsLagrangeRelation ∧
        ¬ M.IsDiracRelation ∧ ¬ M.IsResistiveRelation := by
  let f : E2 →ₗ[ℂ] E2 := (1 + Complex.I : ℂ) • LinearMap.id
  have hnotLag : ¬ f.graph.IsLagrangeRelation := not_isLagrange_smul_id (by simp)
  refine ⟨f.graph, isMaximalMonotoneRelation_iff_finrank.mpr ⟨?_, finrank_graph_endo f⟩,
    hnotLag, ?_, not_isResistive_of_not_isLagrange_endo hnotLag⟩
  · rintro ⟨x, y⟩ hxy
    have hy : y = (1 + Complex.I : ℂ) • x := (LinearMap.mem_graph_iff f (x, y)).mp hxy
    change 0 ≤ RCLike.re ⟪y, x⟫_ℂ
    rw [hy, inner_smul_left, RCLike.mul_re, inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_im]
    simp only [mul_zero, sub_zero, map_add, map_one, Complex.conj_I, RCLike.re_eq_complex_re,
      Complex.one_re, Complex.neg_re, Complex.I_re, neg_zero, add_zero, one_mul]
    exact sq_nonneg ‖x‖
  · intro hD
    have hre : RCLike.re ⟪(1 + Complex.I : ℂ) • e2Single0, e2Single0⟫_ℂ = 0 :=
      hD.re_inner_eq_zero (p := (e2Single0, (1 + Complex.I : ℂ) • e2Single0)) (by simp [f])
    rw [inner_smul_left, inner_e2Single0_self] at hre
    simp at hre

/-- `(ℂ ∙ e₀).prod (ℂ ∙ e₀)ᗮ` on `EuclideanSpace ℂ (Fin 2)` is simultaneously Lagrange, Dirac,
maximal resistive, and maximal monotone, yet not the graph of any linear map. -/
theorem exists_multivalued_lagrange_dirac_c2 :
    ∃ L : Submodule ℂ (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      L.IsLagrangeRelation ∧ L.IsDiracRelation ∧ L.IsMaximalResistiveRelation ∧
        L.IsMaximalMonotoneRelation ∧
        ¬ ∃ g : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2), L = g.graph := by
  let S : Submodule ℂ E2 := ℂ ∙ e2Single0
  let L : Submodule ℂ (E2 × E2) := S.prod Sᗮ
  have hdim : Module.finrank ℂ L = Module.finrank ℂ E2 := by
    rw [(Submodule.prodEquiv S Sᗮ).finrank_eq, Module.finrank_prod,
      S.finrank_add_finrank_orthogonal]
  have hsub : L ≤ L.relAdj := fun ⟨_, _⟩ ⟨he₁, hf₁⟩ ⟨_, _⟩ ⟨he₂, hf₂⟩ ↦ by
    simp [inner_left_of_mem_orthogonal he₂ hf₁, inner_right_of_mem_orthogonal he₁ hf₂]
  have hLag : L.IsLagrangeRelation := isLagrangeRelation_iff_le_and_finrank.mpr ⟨hsub, hdim⟩
  have hNeg : L.relNeg = L := by
    ext ⟨_, _⟩
    simp [L]
  have hD : L.IsDiracRelation := by
    rw [isDiracRelation_iff, ← hLag, hNeg]
  have hRes : L.IsMaximalResistiveRelation := isMaximalResistiveRelation_iff_finrank.mpr
    ⟨⟨hsub, fun ⟨_, _⟩ ⟨he, hf⟩ ↦ by simp [inner_left_of_mem_orthogonal he hf]⟩, hdim⟩
  refine ⟨L, hLag, hD, hRes, hD.isMaximalMonotoneRelation, ?_⟩
  rw [exists_eq_graph_iff]
  rintro ⟨_, hind⟩
  let e2Single1 : E2 := EuclideanSpace.single 1 (1 : ℂ)
  have hmem : e2Single1 ∈ L.relIndet := mem_relIndet.mpr ⟨S.zero_mem, by
    change e2Single1 ∈ (ℂ ∙ e2Single0)ᗮ
    rw [mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e2Single0, e2Single1]⟩
  have h1 := congrArg (fun v : E2 ↦ v 1) ((mem_bot ℂ).mp (hind ▸ hmem))
  simp [e2Single1] at h1

end Witnesses

end Submodule
