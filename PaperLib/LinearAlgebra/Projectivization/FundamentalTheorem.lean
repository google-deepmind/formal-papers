module

public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Projective Collineations, Subspace Lattice Isomorphisms, and the Fundamental Theorem

Synthetic-to-algebraic theory of projective collineations and subspace lattice isomorphisms over
arbitrary division rings (without commutativity or finite-dimensionality assumptions), extending
`PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice`: semilinear subspace order
isomorphisms, the canonical equivalence between `Submodule K V ≃o Submodule L W` and collineations
`ℙ K V ≃ ℙ L W`, the Fundamental Theorem of Projective Geometry and Subspace Lattice Isomorphism
Theorem in rank at least `3`, real ring-homomorphism rigidity and Mackey's Subspace Lattice Theorem
over `ℝ`, complex-conjugation separation on `ℂ³`, and rank-two (`ℙ¹`) sharpness counterexamples
over `ℚ²`.

## Main declarations

* `Submodule.semilinearOrderIso`: `Submodule R M ≃o Submodule S N` from `e : M ≃ₛₗ[σ] N`.
* `Projectivization.isCollineation_semilinearMapEquiv`,
  `Projectivization.equivOfSubmoduleOrderIso`, `Projectivization.IsCollineation.submoduleOrderIso`,
  `Projectivization.IsCollineation.existsUnique_submoduleOrderIso`,
  `Projectivization.submoduleOrderIsoEquivCollineation`: collineation–subspace lattice equivalence.
* `Submodule.artinLift`, `Submodule.existsUnique_mem_and_add_mem_of_orderIso`,
  `Submodule.artinLift_add`: anchor-normalized lift on `V \ (K ∙ u₀)` and partial additivity.
* `Submodule.exists_semilinearEquiv_of_orderIso`,
  `Submodule.exists_semilinearEquiv_of_orderIso_of_finrank`,
  `Projectivization.exists_semilinearEquiv_of_isCollineation`,
  `Projectivization.exists_semilinearEquiv_of_isCollineation_of_finrank`: Fundamental Theorem of
  Projective Geometry and Subspace Lattice Isomorphism Theorem over division rings.
* `Real.ringHom_eq_id`, `Real.ringEquiv_eq_refl`, `Submodule.exists_linearEquiv_real_of_orderIso`,
  `Submodule.exists_linearEquiv_real_of_orderIso_of_finrank`,
  `Submodule.exists_linearEquiv_real_fin_of_orderIso`,
  `Projectivization.exists_linearEquiv_real_of_isCollineation`,
  `Projectivization.exists_linearEquiv_real_of_isCollineation_of_finrank`: real rigidity and
  Mackey's Subspace Lattice Theorem over `ℝ`.
* `Submodule.complexConjOrderIsoFinThree`,
  `Submodule.not_exists_linearEquiv_complexConjOrderIsoFinThree`,
  `Submodule.rankTwoSwapOrderIso`, `Submodule.not_exists_semilinearEquiv_rankTwoSwapOrderIso`,
  `Projectivization.not_exists_semilinearMapEquiv_rankTwoSwap`: separation and sharpness witnesses.

## References

* Gregor Dolinar, Dijana Ilišević, Bojan Kuzma, Janko Marovt, *Bi-monotone maps on the set of
  all variance-covariance matrices with respect to minus partial order*, arXiv:2402.13083 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Submodule

section SemilinearOrderIso

variable {R S M N : Type*} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]

/-- Order isomorphism `Submodule R M ≃o Submodule S N` induced by `e : M ≃ₛₗ[σ] N`. -/
def semilinearOrderIso {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : M ≃ₛₗ[σ] N) : Submodule R M ≃o Submodule S N where
  toFun U := U.map e.toLinearMap
  invFun U' := U'.map e.symm.toLinearMap
  left_inv U := by ext x; simp
  right_inv U' := by ext y; simp
  map_rel_iff' := (orderIsoMapComap e).map_rel_iff'

/-- Explicit unfolding of `Submodule.semilinearOrderIso` on forward and inverse maps. -/
theorem semilinearOrderIso_def {σ : R →+* S} {τ : S →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) :
    (semilinearOrderIso e : Submodule R M → Submodule S N) = (fun U ↦ U.map e.toLinearMap) ∧
      ((semilinearOrderIso e).symm : Submodule S N → Submodule R M) =
        fun U' ↦ U'.map e.symm.toLinearMap := by exact ⟨rfl, rfl⟩

@[simp, grind =] theorem semilinearOrderIso_apply {σ : R →+* S} {τ : S →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) (U : Submodule R M) :
    semilinearOrderIso e U = U.map e.toLinearMap := by rfl

@[simp, grind =] theorem semilinearOrderIso_symm_apply {σ : R →+* S} {τ : S →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) (U' : Submodule S N) :
    (semilinearOrderIso e).symm U' = U'.map e.symm.toLinearMap := by rfl

/-- The inverse of `Submodule.semilinearOrderIso e` is `Submodule.semilinearOrderIso e.symm`. -/
theorem semilinearOrderIso_symm {σ : R →+* S} {τ : S →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) :
    (semilinearOrderIso e).symm = semilinearOrderIso e.symm := by rfl

/-- `Submodule.semilinearOrderIso e` agrees with `Submodule.orderIsoMapComap e`. -/
theorem semilinearOrderIso_eq_orderIsoMapComap {σ : R →+* S} {τ : S →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) :
    semilinearOrderIso e = orderIsoMapComap e := by exact OrderIso.ext rfl

end SemilinearOrderIso

section AtomSupremum

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- Every submodule `M : Submodule K V` over a division ring equals the supremum of the rank-one
submodules `p.submodule` (`p : ℙ K V`) contained in `M`. -/
theorem eq_iSup_projectivization_submodule (M : Submodule K V) :
    M = ⨆ p : {p : ℙ K V // p.submodule ≤ M}, p.val.submodule := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun p ↦ p.property)
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  · exact le_iSup (fun p : {p : ℙ K V // p.submodule ≤ M} ↦ p.val.submodule)
      ⟨Projectivization.mk K x hx0, (span_singleton_le_iff_mem x M).mpr hx⟩
      (mem_span_singleton_self x)

/-- Two order isomorphisms `Submodule K V ≃o Submodule L W` coincide whenever they agree on
`p.submodule` for every projective point `p : ℙ K V`. -/
theorem orderIso_ext_projectivization {τ₁ τ₂ : Submodule K V ≃o Submodule L W}
    (h : ∀ p : ℙ K V, τ₁ p.submodule = τ₂ p.submodule) : τ₁ = τ₂ := by
  apply OrderIso.ext; funext M
  conv_lhs => rw [eq_iSup_projectivization_submodule M]
  conv_rhs => rw [eq_iSup_projectivization_submodule M]
  simp only [_root_.map_iSup]; exact iSup_congr fun p ↦ h p.val

end AtomSupremum

end Submodule

namespace Projectivization

section Collineation

variable {K L F V W U : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] [AddCommGroup U] [Module F U]

/-- Submodule-inclusion characterization of membership in `Projectivization.joinLine`. -/
theorem mem_joinLine_iff_submodule_le {p q r : ℙ K V} :
    r ∈ joinLine p q ↔ r.submodule ≤ p.submodule ⊔ q.submodule := by
  rw [← submodule_joinLine, ← Submodule.mem_projectivization_iff_submodule_le,
    Subspace.submodule.symm_apply_apply]

/-- The underlying `L`-submodule of `semilinearMapEquiv e p` is `p.submodule.map e.toLinearMap`. -/
@[grind =] theorem submodule_semilinearMapEquiv {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) (p : ℙ K V) :
    (semilinearMapEquiv e p).submodule = p.submodule.map e.toLinearMap := by
  rw [semilinearMapEquiv_apply, Projectivization.submodule_map]

/-- Every semilinear equivalence `e : V ≃ₛₗ[σ] W` induces a collineation `semilinearMapEquiv e`. -/
theorem isCollineation_semilinearMapEquiv {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) :
    IsCollineation (semilinearMapEquiv e) :=
  IsCollineation.semilinearMapEquiv e

/-- Every `K`-linear equivalence `e : V ≃ₗ[K] V'` induces a collineation `mapEquiv e`. -/
theorem isCollineation_mapEquiv {V' : Type*} [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V') :
    IsCollineation (mapEquiv e) :=
  IsCollineation.mapEquiv e

/-- Every subspace order isomorphism preserves rank-one submodules corresponding to projective
points. -/
theorem finrank_orderIso_submodule (τ : Submodule K V ≃o Submodule L W) (p : ℙ K V) :
    Module.finrank L (τ p.submodule) = 1 :=
  Submodule.isAtom_iff_finrank_eq_one.mp
    ((τ.isAtom_iff p.submodule).mpr (Submodule.isAtom_iff_finrank_eq_one.mpr p.finrank_submodule))

/-- Projective equivalence `ℙ K V ≃ ℙ L W` induced by `τ : Submodule K V ≃o Submodule L W`. -/
noncomputable def equivOfSubmoduleOrderIso (τ : Submodule K V ≃o Submodule L W) :
    ℙ K V ≃ ℙ L W where
  toFun p := mk'' (τ p.submodule) (finrank_orderIso_submodule τ p)
  invFun q := mk'' (τ.symm q.submodule) (finrank_orderIso_submodule τ.symm q)
  left_inv _ := submodule_injective <| by simp
  right_inv _ := submodule_injective <| by simp

/-- Explicit characterization of `Projectivization.equivOfSubmoduleOrderIso` via `mk''`. -/
theorem equivOfSubmoduleOrderIso_def (τ : Submodule K V ≃o Submodule L W) (p : ℙ K V) :
    equivOfSubmoduleOrderIso τ p = mk'' (τ p.submodule) (finrank_orderIso_submodule τ p) := by
  rfl

@[simp, grind =] theorem submodule_equivOfSubmoduleOrderIso
    (τ : Submodule K V ≃o Submodule L W) (p : ℙ K V) :
    (equivOfSubmoduleOrderIso τ p).submodule = τ p.submodule := by exact submodule_mk'' _ _

@[simp] theorem equivOfSubmoduleOrderIso_symm (τ : Submodule K V ≃o Submodule L W) :
    (equivOfSubmoduleOrderIso τ).symm = equivOfSubmoduleOrderIso τ.symm := by rfl

@[simp] theorem equivOfSubmoduleOrderIso_refl :
    equivOfSubmoduleOrderIso (OrderIso.refl (Submodule K V)) = Equiv.refl (ℙ K V) :=
  Equiv.ext fun _ ↦ submodule_injective (by simp)

/-- Diagram-order composition law for `Projectivization.equivOfSubmoduleOrderIso`. -/
theorem equivOfSubmoduleOrderIso_trans (τ₁ : Submodule K V ≃o Submodule L W)
    (τ₂ : Submodule L W ≃o Submodule F U) :
    equivOfSubmoduleOrderIso (τ₁.trans τ₂) =
      (equivOfSubmoduleOrderIso τ₁).trans (equivOfSubmoduleOrderIso τ₂) :=
  Equiv.ext fun _ ↦ submodule_injective (by simp)

/-- Every subspace order isomorphism `τ` induces a collineation `equivOfSubmoduleOrderIso τ`. -/
theorem isCollineation_equivOfSubmoduleOrderIso (τ : Submodule K V ≃o Submodule L W) :
    IsCollineation (equivOfSubmoduleOrderIso τ) := fun p q r ↦ by
  rw [mem_joinLine_iff_submodule_le, mem_joinLine_iff_submodule_le,
    submodule_equivOfSubmoduleOrderIso, submodule_equivOfSubmoduleOrderIso,
    submodule_equivOfSubmoduleOrderIso, ← τ.map_sup]
  exact τ.map_rel_iff.symm

/-- Explicit direct-image action of `hφ.subspaceOrderIso.symm` on projective subspaces. -/
theorem IsCollineation.coe_subspaceOrderIso_symm_apply {φ : ℙ K V ≃ ℙ L W}
    (hφ : IsCollineation φ) (T : Subspace L W) :
    (hφ.subspaceOrderIso.symm T : Set (ℙ K V)) = φ.symm '' (T : Set (ℙ L W)) := by
  rw [IsCollineation.subspaceOrderIso_symm, IsCollineation.coe_subspaceOrderIso_apply]

/-- Order isomorphism `Submodule K V ≃o Submodule L W` induced by a collineation `φ`. -/
def IsCollineation.submoduleOrderIso {φ : ℙ K V ≃ ℙ L W} (hφ : IsCollineation φ) :
    Submodule K V ≃o Submodule L W :=
  Submodule.projectivization.trans (hφ.subspaceOrderIso.trans Subspace.submodule)

/-- Explicit unfolding of `Projectivization.IsCollineation.submoduleOrderIso`. -/
theorem IsCollineation.submoduleOrderIso_def {φ : ℙ K V ≃ ℙ L W} (hφ : IsCollineation φ) :
    hφ.submoduleOrderIso =
      Submodule.projectivization.trans (hφ.subspaceOrderIso.trans Subspace.submodule) := by rfl

private lemma coe_projectivization_submodule_singleton (p : ℙ K V) :
    (p.submodule.projectivization : Set (ℙ K V)) = {p} := by
  ext x; simp only [SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ submodule_injective <| Submodule.eq_of_le_of_finrank_eq h
    (x.finrank_submodule.trans p.finrank_submodule.symm), fun h ↦ h ▸ le_rfl⟩

@[simp, grind =] theorem IsCollineation.submoduleOrderIso_submodule {φ : ℙ K V ≃ ℙ L W}
    (hφ : IsCollineation φ) (p : ℙ K V) :
    hφ.submoduleOrderIso p.submodule = (φ p).submodule := by
  rw [submoduleOrderIso_def, OrderIso.trans_apply, OrderIso.trans_apply]
  suffices hφ.subspaceOrderIso p.submodule.projectivization = (φ p).submodule.projectivization by
    rw [this, Subspace.submodule.apply_symm_apply]
  apply SetLike.ext'
  rw [IsCollineation.coe_subspaceOrderIso_apply, coe_projectivization_submodule_singleton,
    coe_projectivization_submodule_singleton, Set.image_singleton]

/-- Every collineation `φ : ℙ K V ≃ ℙ L W` extends to a unique order isomorphism
`τ : Submodule K V ≃o Submodule L W` satisfying `τ p.submodule = (φ p).submodule` for all `p`. -/
theorem IsCollineation.existsUnique_submoduleOrderIso {φ : ℙ K V ≃ ℙ L W}
    (hφ : IsCollineation φ) :
    ∃! τ : Submodule K V ≃o Submodule L W, ∀ p : ℙ K V, τ p.submodule = (φ p).submodule :=
  ⟨hφ.submoduleOrderIso, hφ.submoduleOrderIso_submodule, fun _ hτ ↦
    Submodule.orderIso_ext_projectivization fun p ↦
      (hτ p).trans (hφ.submoduleOrderIso_submodule p).symm⟩

/-- Canonical equivalence between `Submodule K V ≃o Submodule L W` and bundled collineations
`{φ : ℙ K V ≃ ℙ L W // IsCollineation φ}` over division rings. -/
noncomputable def submoduleOrderIsoEquivCollineation :
    (Submodule K V ≃o Submodule L W) ≃ {φ : ℙ K V ≃ ℙ L W // IsCollineation φ} where
  toFun τ := ⟨equivOfSubmoduleOrderIso τ, isCollineation_equivOfSubmoduleOrderIso τ⟩
  invFun φ := φ.property.submoduleOrderIso
  left_inv _ := Submodule.orderIso_ext_projectivization fun _ ↦ by simp
  right_inv _ := Subtype.ext <| Equiv.ext fun _ ↦ submodule_injective (by simp)

@[simp] theorem submoduleOrderIsoEquivCollineation_apply_coe
    (τ : Submodule K V ≃o Submodule L W) :
    (submoduleOrderIsoEquivCollineation τ : ℙ K V ≃ ℙ L W) = equivOfSubmoduleOrderIso τ := by rfl

@[simp] theorem submoduleOrderIsoEquivCollineation_symm_apply
    (φ : {φ : ℙ K V ≃ ℙ L W // IsCollineation φ}) :
    submoduleOrderIsoEquivCollineation.symm φ = φ.property.submoduleOrderIso := by rfl

end Collineation

end Projectivization

namespace Submodule

section ArtinLiftAndFTPG

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

private lemma mem_sup_span_singleton {a b v : V} :
    v ∈ (K ∙ a) ⊔ (K ∙ b) ↔ ∃ c d : K, c • a + d • b = v := by
  rw [mem_sup]; constructor
  · rintro ⟨_, hp, _, hq, rfl⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hp; obtain ⟨d, rfl⟩ := mem_span_singleton.mp hq
    exact ⟨c, d, rfl⟩
  · rintro ⟨c, d, rfl⟩
    exact ⟨c • a, smul_mem _ c (mem_span_singleton_self a),
      d • b, smul_mem _ d (mem_span_singleton_self b), rfl⟩

private lemma finrank_orderIso_span_singleton (τ : Submodule K V ≃o Submodule L W)
    {v : V} (hv : v ≠ 0) : Module.finrank L (τ (K ∙ v)) = 1 :=
  isAtom_iff_finrank_eq_one.mp
    ((τ.isAtom_iff (K ∙ v)).mpr (isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton hv)))

private lemma eq_span_singleton_of_mem_orderIso (τ : Submodule K V ≃o Submodule L W)
    {v : V} (hv : v ≠ 0) {w : W} (hw : w ∈ τ (K ∙ v)) (hw0 : w ≠ 0) : τ (K ∙ v) = L ∙ w :=
  eq_span_singleton_of_mem_of_finrank_eq_one (finrank_orderIso_span_singleton τ hv) hw hw0

private lemma exists_span_eq_of_orderIso (τ : Submodule K V ≃o Submodule L W)
    {v : V} (hv : v ≠ 0) : ∃ w : W, w ≠ 0 ∧ τ (K ∙ v) = L ∙ w := by
  have hfin := finrank_orderIso_span_singleton τ hv
  obtain ⟨w, hw_mem, hw0⟩ := (τ (K ∙ v)).ne_bot_iff.mp (isAtom_iff_finrank_eq_one.mpr hfin).ne_bot
  exact ⟨w, hw0, eq_span_singleton_of_mem_of_finrank_eq_one hfin hw_mem hw0⟩

private lemma ne_zero_of_notMem_span_singleton {u₀ x : V} (hx : x ∉ K ∙ u₀) : x ≠ 0 :=
  fun h ↦ hx (h ▸ zero_mem _)

private lemma add_ne_zero_of_notMem_span_singleton {u₀ x : V} (hx : x ∉ K ∙ u₀) : u₀ + x ≠ 0 :=
  fun h ↦ hx <| by
    rw [eq_neg_of_add_eq_zero_right h, ← neg_one_smul K u₀]
    exact smul_mem _ (-1 : K) (mem_span_singleton_self u₀)

private lemma inf_span_eq_bot_of_notMem {u₀ x : V} (hx : x ∉ K ∙ u₀) :
    (K ∙ u₀) ⊓ (K ∙ x) = ⊥ := by
  rw [eq_bot_iff]; intro z ⟨hz1, hz2⟩
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hz1; obtain ⟨b, rfl⟩ := mem_span_singleton.mp hz2
  by_cases hb : b = 0; · simp [hb]
  exact False.elim <| hx <| (by rw [mul_smul, ha, inv_smul_smul₀ hb] : x = (b⁻¹ * a) • u₀) ▸
    smul_mem _ _ (mem_span_singleton_self u₀)

private lemma inf_span_add_right_eq_bot {u₀ x : V} (hu₀ : u₀ ≠ 0) (hx : x ∉ K ∙ u₀) :
    (K ∙ (u₀ + x)) ⊓ (K ∙ x) = ⊥ := by
  rw [inf_comm]; refine inf_span_eq_bot_of_notMem fun h ↦ ?_
  have hb : u₀ ∈ (K ∙ u₀) ⊓ (K ∙ x) := ⟨mem_span_singleton_self u₀, by
    rw [show u₀ = (u₀ + x) - x by abel]; exact sub_mem h (mem_span_singleton_self x)⟩
  rw [inf_span_eq_bot_of_notMem hx, mem_bot] at hb; exact hu₀ hb

private lemma inf_span_add_left_eq_bot {u₀ x : V} (hx : x ∉ K ∙ u₀) :
    (K ∙ u₀) ⊓ (K ∙ (u₀ + x)) = ⊥ :=
  inf_span_eq_bot_of_notMem fun h ↦ hx <| by
    rw [show x = (u₀ + x) - u₀ by abel]; exact sub_mem h (mem_span_singleton_self u₀)

private lemma sup_span_add_eq {u₀ x : V} : (K ∙ (u₀ + x)) ⊔ (K ∙ x) = (K ∙ u₀) ⊔ (K ∙ x) := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [span_singleton_le_iff_mem]
  · exact add_mem (mem_sup_left (mem_span_singleton_self u₀))
      (mem_sup_right (mem_span_singleton_self x))
  · have hmem : (u₀ + x) - x ∈ (K ∙ (u₀ + x)) ⊔ (K ∙ x) :=
      sub_mem (mem_sup_left (mem_span_singleton_self (u₀ + x)))
        (mem_sup_right (mem_span_singleton_self x))
    rwa [add_sub_cancel_right] at hmem

/-- **Anchor-Normalized Vector Lift Existence and Uniqueness**: given `τ : Submodule K V ≃o
Submodule L W`, `u₀ ≠ 0`, `τ (K ∙ u₀) = L ∙ w₀`, and `x ∉ K ∙ u₀`, there exists a unique `y : W`
such that `y ∈ τ (K ∙ x)` and `w₀ + y ∈ τ (K ∙ (u₀ + x))`. -/
theorem existsUnique_mem_and_add_mem_of_orderIso (τ : Submodule K V ≃o Submodule L W)
    {u₀ : V} {w₀ : W} (hu₀ : u₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) :
    ∃! y : W, y ∈ τ (K ∙ x) ∧ w₀ + y ∈ τ (K ∙ (u₀ + x)) := by
  have hw_mem : w₀ ∈ τ (K ∙ (u₀ + x)) ⊔ τ (K ∙ x) := by
    rw [← τ.map_sup, sup_span_add_eq, τ.map_sup, hw]
    exact mem_sup_left (mem_span_singleton_self w₀)
  obtain ⟨z, hz, y', hy', hz_eq⟩ := mem_sup.mp hw_mem
  have hdisj : τ (K ∙ (u₀ + x)) ⊓ τ (K ∙ x) = ⊥ := by
    rw [← τ.map_inf, inf_span_add_right_eq_bot hu₀ hx, τ.map_bot]
  refine ⟨-y', ⟨neg_mem hy', (by rw [← hz_eq]; abel : w₀ + -y' = z) ▸ hz⟩, fun y₂ ⟨hy₂, hwy₂⟩ ↦ ?_⟩
  have hdiff : y₂ - (-y') ∈ τ (K ∙ (u₀ + x)) ⊓ τ (K ∙ x) :=
    ⟨(by rw [← hz_eq]; abel : y₂ - -y' = (w₀ + y₂) - z) ▸ sub_mem hwy₂ hz,
      sub_mem hy₂ (neg_mem hy')⟩
  rw [hdisj, mem_bot] at hdiff; exact sub_eq_zero.mp hdiff

/-- Anchor-normalized vector lift `f(x) ∈ W` of `x ∉ K ∙ u₀` along `τ` with `τ (K ∙ u₀) = L ∙ w₀`.
-/
noncomputable def artinLift (τ : Submodule K V ≃o Submodule L W) {u₀ : V} {w₀ : W}
    (hu₀ : u₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) : W :=
  (existsUnique_mem_and_add_mem_of_orderIso τ hu₀ hw hx).choose

/-- `artinLift` lies in `τ (K ∙ x)`. -/
theorem artinLift_mem (τ : Submodule K V ≃o Submodule L W) {u₀ : V} {w₀ : W}
    (hu₀ : u₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) :
    artinLift τ hu₀ hw hx ∈ τ (K ∙ x) :=
  (existsUnique_mem_and_add_mem_of_orderIso τ hu₀ hw hx).choose_spec.1.1

/-- `w₀ + artinLift` lies in `τ (K ∙ (u₀ + x))`. -/
theorem add_artinLift_mem (τ : Submodule K V ≃o Submodule L W) {u₀ : V} {w₀ : W}
    (hu₀ : u₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) :
    w₀ + artinLift τ hu₀ hw hx ∈ τ (K ∙ (u₀ + x)) :=
  (existsUnique_mem_and_add_mem_of_orderIso τ hu₀ hw hx).choose_spec.1.2

private lemma artinLift_eq_of_mem (τ : Submodule K V ≃o Submodule L W) {u₀ : V} {w₀ : W}
    (hu₀ : u₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) {y : W}
    (hy : y ∈ τ (K ∙ x)) (hwy : w₀ + y ∈ τ (K ∙ (u₀ + x))) : y = artinLift τ hu₀ hw hx :=
  (existsUnique_mem_and_add_mem_of_orderIso τ hu₀ hw hx).choose_spec.2 y ⟨hy, hwy⟩

/-- `artinLift` is nonzero whenever `w₀ ≠ 0`. -/
theorem artinLift_ne_zero (τ : Submodule K V ≃o Submodule L W) {u₀ : V} {w₀ : W}
    (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) :
    artinLift τ hu₀ hw hx ≠ 0 := fun h0 ↦ hw₀ <| by
  have hm : w₀ ∈ τ (K ∙ u₀) ⊓ τ (K ∙ (u₀ + x)) :=
    ⟨hw ▸ mem_span_singleton_self w₀, by simpa [h0] using add_artinLift_mem τ hu₀ hw hx⟩
  rwa [← τ.map_inf, inf_span_add_left_eq_bot hx, τ.map_bot, mem_bot] at hm

private lemma add_artinLift_ne_zero (τ : Submodule K V ≃o Submodule L W) {u₀ : V} {w₀ : W}
    (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) :
    w₀ + artinLift τ hu₀ hw hx ≠ 0 := fun h0 ↦ hw₀ <| by
  have hm : w₀ ∈ τ (K ∙ u₀) ⊓ τ (K ∙ x) := ⟨hw ▸ mem_span_singleton_self w₀,
    eq_neg_of_add_eq_zero_left h0 ▸ neg_mem (artinLift_mem τ hu₀ hw hx)⟩
  rwa [← τ.map_inf, inf_span_eq_bot_of_notMem hx, τ.map_bot, mem_bot] at hm

/-- `artinLift` spans `τ (K ∙ x)` over `L`. -/
theorem span_artinLift (τ : Submodule K V ≃o Submodule L W) {u₀ : V} {w₀ : W}
    (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) :
    τ (K ∙ x) = L ∙ artinLift τ hu₀ hw hx :=
  eq_span_singleton_of_mem_orderIso τ (ne_zero_of_notMem_span_singleton hx)
    (artinLift_mem τ hu₀ hw hx) (artinLift_ne_zero τ hu₀ hw₀ hw hx)

private lemma span_add_artinLift (τ : Submodule K V ≃o Submodule L W) {u₀ : V} {w₀ : W}
    (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) :
    τ (K ∙ (u₀ + x)) = L ∙ (w₀ + artinLift τ hu₀ hw hx) :=
  eq_span_singleton_of_mem_orderIso τ (add_ne_zero_of_notMem_span_singleton hx)
    (add_artinLift_mem τ hu₀ hw hx) (add_artinLift_ne_zero τ hu₀ hw₀ hw hx)

private lemma linearIndependent_three_of_notMem {u₀ x₁ x₂ : V} (hu₀ : u₀ ≠ 0)
    (hx₁ : x₁ ∉ K ∙ u₀) (hx₂ : x₂ ∉ (K ∙ u₀) ⊔ (K ∙ x₁)) :
    LinearIndependent K ![u₀, x₁, x₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc
  have hc2 : c 2 = 0 := by
    by_contra h2; apply hx₂
    have heq2 : c 2 • x₂ = -(c 0 • u₀ + c 1 • x₁) :=
      eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hc)
    rw [show x₂ = (c 2)⁻¹ • (c 2 • x₂) from (inv_smul_smul₀ h2 x₂).symm, heq2, smul_neg,
      smul_add, ← mul_smul, ← mul_smul]
    exact neg_mem (add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self u₀)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self x₁))))
  rw [hc2, zero_smul, add_zero] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1; apply hx₁
    have heq1 : c 1 • x₁ = -(c 0 • u₀) := eq_neg_of_add_eq_zero_right hc
    rw [show x₁ = (c 1)⁻¹ • (c 1 • x₁) from (inv_smul_smul₀ h1 x₁).symm, heq1, smul_neg, ← mul_smul]
    exact neg_mem (smul_mem _ _ (mem_span_singleton_self u₀))
  rw [hc1, zero_smul, add_zero] at hc
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hu₀
  intro i; fin_cases i <;> assumption

private lemma coeffs_eq_zero_of_li3 {v₀ v₁ v₂ : V} (hli : LinearIndependent K ![v₀, v₁, v₂])
    {a b c : K} (h : a • v₀ + b • v₁ + c • v₂ = 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  let hf := Fintype.linearIndependent_iff.mp hli ![a, b, c] (by rw [Fin.sum_univ_three]; exact h)
  ⟨hf 0, hf 1, hf 2⟩

private lemma artinLift_add_of_linearIndependent (τ : Submodule K V ≃o Submodule L W)
    {u₀ : V} {w₀ : W} (hu₀ : u₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {x₁ x₂ : V}
    (hx₁ : x₁ ∉ K ∙ u₀) (hx₂ : x₂ ∉ K ∙ u₀) (hx₁₂ : x₁ + x₂ ∉ K ∙ u₀)
    (hli : LinearIndependent K ![u₀, x₁, x₂]) :
    artinLift τ hu₀ hw hx₁₂ = artinLift τ hu₀ hw hx₁ + artinLift τ hu₀ hw hx₂ := by
  set y₁ := artinLift τ hu₀ hw hx₁; set y₂ := artinLift τ hu₀ hw hx₂
  have hz1 : w₀ + (y₁ + y₂) ∈ τ ((K ∙ (u₀ + x₁)) ⊔ (K ∙ x₂)) := by
    rw [τ.map_sup, ← add_assoc]
    exact add_mem (mem_sup_left (add_artinLift_mem τ hu₀ hw hx₁))
      (mem_sup_right (artinLift_mem τ hu₀ hw hx₂))
  have hz2 : w₀ + (y₁ + y₂) ∈ τ ((K ∙ x₁) ⊔ (K ∙ (u₀ + x₂))) := by
    rw [τ.map_sup, show w₀ + (y₁ + y₂) = y₁ + (w₀ + y₂) by abel]
    exact add_mem (mem_sup_left (artinLift_mem τ hu₀ hw hx₁))
      (mem_sup_right (add_artinLift_mem τ hu₀ hw hx₂))
  have hinter1 : ((K ∙ (u₀ + x₁)) ⊔ (K ∙ x₂)) ⊓ ((K ∙ x₁) ⊔ (K ∙ (u₀ + x₂))) ≤
      K ∙ (u₀ + (x₁ + x₂)) := fun v ⟨hv1, hv2⟩ ↦ by
    obtain ⟨a, b, rfl⟩ := mem_sup_span_singleton.mp hv1
    obtain ⟨c, d, heq⟩ := mem_sup_span_singleton.mp hv2
    have hrel : (a - d) • u₀ + (a - c) • x₁ + (b - d) • x₂ = 0 := by
      simp only [sub_smul, smul_add] at heq ⊢
      exact (by abel : a • u₀ - d • u₀ + (a • x₁ - c • x₁) + (b • x₂ - d • x₂) =
        (a • u₀ + a • x₁ + b • x₂) - (c • x₁ + (d • u₀ + d • x₂))).trans (sub_eq_zero.mpr heq.symm)
    obtain ⟨had, _, hbd⟩ := coeffs_eq_zero_of_li3 hli hrel
    rw [sub_eq_zero.mp hbd, ← sub_eq_zero.mp had, ← smul_add, add_assoc]
    exact smul_mem _ a (mem_span_singleton_self _)
  have hwy : w₀ + (y₁ + y₂) ∈ τ (K ∙ (u₀ + (x₁ + x₂))) :=
    τ.monotone hinter1 (by rw [τ.map_inf]; exact ⟨hz1, hz2⟩)
  have hy1 : y₁ + y₂ ∈ τ ((K ∙ x₁) ⊔ (K ∙ x₂)) := by
    rw [τ.map_sup]; exact add_mem (mem_sup_left (artinLift_mem τ hu₀ hw hx₁))
      (mem_sup_right (artinLift_mem τ hu₀ hw hx₂))
  have hy2 : y₁ + y₂ ∈ τ ((K ∙ u₀) ⊔ (K ∙ (u₀ + (x₁ + x₂)))) := by
    rw [τ.map_sup, hw, show y₁ + y₂ = -w₀ + (w₀ + (y₁ + y₂)) by abel]
    exact add_mem (mem_sup_left (neg_mem (mem_span_singleton_self w₀))) (mem_sup_right hwy)
  have hinter2 : ((K ∙ x₁) ⊔ (K ∙ x₂)) ⊓ ((K ∙ u₀) ⊔ (K ∙ (u₀ + (x₁ + x₂)))) ≤ K ∙ (x₁ + x₂) :=
    fun v ⟨hv1, hv2⟩ ↦ by
      obtain ⟨a, b, rfl⟩ := mem_sup_span_singleton.mp hv1
      obtain ⟨c, d, heq⟩ := mem_sup_span_singleton.mp hv2
      have hrel : (-(c + d)) • u₀ + (a - d) • x₁ + (b - d) • x₂ = 0 := by
        simp only [neg_smul, add_smul, sub_smul, smul_add] at heq ⊢
        exact (by abel : -(c • u₀ + d • u₀) + (a • x₁ - d • x₁) + (b • x₂ - d • x₂) =
          (a • x₁ + b • x₂) - (c • u₀ + (d • u₀ + (d • x₁ + d • x₂)))).trans
          (sub_eq_zero.mpr heq.symm)
      obtain ⟨_, had, hbd⟩ := coeffs_eq_zero_of_li3 hli hrel
      rw [sub_eq_zero.mp had, sub_eq_zero.mp hbd, ← smul_add]
      exact smul_mem _ d (mem_span_singleton_self _)
  exact (artinLift_eq_of_mem τ hu₀ hw hx₁₂
    (τ.monotone hinter2 (by rw [τ.map_inf]; exact ⟨hy1, hy2⟩)) hwy).symm

private lemma exists_notMem_plane_of_three_le_rank (hrank : 3 ≤ Module.rank K V)
    (u₀ x₁ : V) : ∃ x₃ : V, x₃ ∉ (K ∙ u₀) ⊔ (K ∙ x₁) := by
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp (show ((3 : ℕ) : Cardinal) ≤ Module.rank K V from hrank)
  by_contra! hall
  let P : Submodule K V := (K ∙ u₀) ⊔ (K ∙ x₁)
  have : Module.Finite K P := inferInstance
  have hle2 : Module.finrank K P ≤ 2 := by
    have hsum : Module.finrank K P + Module.finrank K ((K ∙ u₀) ⊓ (K ∙ x₁) : Submodule K V) =
        Module.finrank K (K ∙ u₀) + Module.finrank K (K ∙ x₁) :=
      Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u₀) (K ∙ x₁)
    have h0 : Module.finrank K (K ∙ u₀) ≤ 1 := finrank_span_le_card ({u₀} : Set V)
    have h1 : Module.finrank K (K ∙ x₁) ≤ 1 := finrank_span_le_card ({x₁} : Set V)
    omega
  have h3le : 3 ≤ Module.finrank K P := by
    have hcard := finrank_span_eq_card hv; rw [Fintype.card_fin] at hcard
    exact hcard ▸ Submodule.finrank_mono (span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hall (v i)))
  omega

/-- **Partial Additivity of `artinLift`**: when `3 ≤ Module.rank K V`, for all `x₁, x₂ ∉ K ∙ u₀`
with `x₁ + x₂ ∉ K ∙ u₀`, `artinLift` satisfies `f(x₁ + x₂) = f(x₁) + f(x₂)`. -/
theorem artinLift_add (τ : Submodule K V ≃o Submodule L W)
    (hrank : 3 ≤ Module.rank K V) {u₀ : V} {w₀ : W} (hu₀ : u₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀)
    {x₁ x₂ : V} (hx₁ : x₁ ∉ K ∙ u₀) (hx₂ : x₂ ∉ K ∙ u₀) (hx₁₂ : x₁ + x₂ ∉ K ∙ u₀) :
    artinLift τ hu₀ hw hx₁₂ = artinLift τ hu₀ hw hx₁ + artinLift τ hu₀ hw hx₂ := by
  by_cases hx₂P : x₂ ∉ (K ∙ u₀) ⊔ (K ∙ x₁)
  · exact artinLift_add_of_linearIndependent τ hu₀ hw hx₁ hx₂ hx₁₂
      (linearIndependent_three_of_notMem hu₀ hx₁ hx₂P)
  · push Not at hx₂P
    set P : Submodule K V := (K ∙ u₀) ⊔ (K ∙ x₁)
    obtain ⟨x₃, hx₃P⟩ := exists_notMem_plane_of_three_le_rank hrank u₀ x₁
    have hx₃ : x₃ ∉ K ∙ u₀ := fun h ↦ hx₃P (mem_sup_left h)
    have hx₁P : x₁ ∈ P := mem_sup_right (mem_span_singleton_self x₁)
    have hx₁₂P : x₁ + x₂ ∈ P := add_mem hx₁P hx₂P
    have hx₁₃ : x₁ + x₃ ∉ K ∙ u₀ := fun h ↦ hx₃P <| by
      rw [show x₃ = (x₁ + x₃) - x₁ by abel]; exact sub_mem (mem_sup_left h) hx₁P
    have hx₁₂₃ : (x₁ + x₂) + x₃ ∉ K ∙ u₀ := fun h ↦ hx₃P <| by
      rw [show x₃ = ((x₁ + x₂) + x₃) - (x₁ + x₂) by abel]; exact sub_mem (mem_sup_left h) hx₁₂P
    have hx₁₃₂ : (x₁ + x₃) + x₂ ∉ K ∙ u₀ := by
      simpa [show (x₁ + x₃) + x₂ = (x₁ + x₂) + x₃ by abel] using hx₁₂₃
    have hli3 : LinearIndependent K ![u₀, x₁ + x₃, x₂] := by
      refine linearIndependent_three_of_notMem hu₀ hx₁₃ fun h ↦ ?_
      obtain ⟨a, b, heq⟩ := mem_sup_span_singleton.mp h
      by_cases hb : b = 0
      · rw [hb, zero_smul, add_zero] at heq
        exact hx₂ (heq ▸ smul_mem _ a (mem_span_singleton_self u₀))
      · refine hx₃P ?_
        have hbx₃ : b • x₃ = x₂ - a • u₀ - b • x₁ := by rw [← heq, smul_add]; abel
        rw [show x₃ = b⁻¹ • (b • x₃) from (inv_smul_smul₀ hb x₃).symm, hbx₃]
        exact smul_mem P b⁻¹ (sub_mem (sub_mem hx₂P
          (mem_sup_left (smul_mem _ a (mem_span_singleton_self u₀))))
          (mem_sup_right (smul_mem _ b (mem_span_singleton_self x₁))))
    have hprf : artinLift τ hu₀ hw hx₁₂₃ = artinLift τ hu₀ hw hx₁₃₂ := by congr 1; abel
    have hA := artinLift_add_of_linearIndependent τ hu₀ hw hx₁₂ hx₃ hx₁₂₃
      (linearIndependent_three_of_notMem hu₀ hx₁₂ fun h ↦
        hx₃P ((sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hx₁₂P)) h))
    have hB := artinLift_add_of_linearIndependent τ hu₀ hw hx₁₃ hx₂ hx₁₃₂ hli3
    have hC := artinLift_add_of_linearIndependent τ hu₀ hw hx₁ hx₃ hx₁₃
      (linearIndependent_three_of_notMem hu₀ hx₁ hx₃P)
    exact add_right_cancel (b := artinLift τ hu₀ hw hx₃) (by rw [← hA, hprf, hB, hC]; abel)

private lemma add_notMem_of_mem_of_notMem {M : Submodule K V} {y u : V}
    (hy : y ∈ M) (hu : u ∉ M) : y + u ∉ M :=
  fun h ↦ hu (by rw [show u = (y + u) - y by abel]; exact sub_mem h hy)

section ArtinInternal

variable (τ : Submodule K V ≃o Submodule L W) {u₀ u₁ u₂ : V} {w₀ : W}

private noncomputable def artinExt (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ∉ K ∙ u₀)
    (hw : τ (K ∙ u₀) = L ∙ w₀) (x : V) : W := by
  classical
  exact if hx : x ∉ K ∙ u₀ then artinLift τ hu₀ hw hx
    else artinLift τ hu₀ hw (add_notMem_of_mem_of_notMem (not_not.mp hx) hu₁) -
      artinLift τ hu₀ hw hu₁

private lemma artinExt_of_notMem (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ∉ K ∙ u₀)
    (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx : x ∉ K ∙ u₀) :
    artinExt τ hu₀ hu₁ hw x = artinLift τ hu₀ hw hx := by classical simp [artinExt, hx]

private lemma artinExt_of_mem (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ∉ K ∙ u₀)
    (hw : τ (K ∙ u₀) = L ∙ w₀) {y : V} (hy : y ∈ K ∙ u₀) :
    artinExt τ hu₀ hu₁ hw y =
      artinLift τ hu₀ hw (add_notMem_of_mem_of_notMem hy hu₁) - artinLift τ hu₀ hw hu₁ := by
  classical simp [artinExt, hy]

private lemma shift_diff_eq_of_notMem_plane (hrank : 3 ≤ Module.rank K V)
    (hu₀ : u₀ ≠ 0) (hw : τ (K ∙ u₀) = L ∙ w₀) {y a b : V} (hy : y ∈ K ∙ u₀)
    (ha : a ∉ K ∙ u₀) (hb : b ∉ (K ∙ u₀) ⊔ (K ∙ a)) :
    artinLift τ hu₀ hw (add_notMem_of_mem_of_notMem hy ha) - artinLift τ hu₀ hw ha =
      artinLift τ hu₀ hw (add_notMem_of_mem_of_notMem hy fun h ↦ hb (mem_sup_left h)) -
        artinLift τ hu₀ hw (fun h ↦ hb (mem_sup_left h)) := by
  have hb0 : b ∉ K ∙ u₀ := fun h ↦ hb (mem_sup_left h)
  have hab : (y + a) + b ∉ K ∙ u₀ := fun h ↦ hb <| by
    rw [show b = ((y + a) + b) - y - a by abel]
    exact sub_mem (sub_mem (mem_sup_left h) (mem_sup_left hy))
      (mem_sup_right (mem_span_singleton_self a))
  have hba : (y + b) + a ∉ K ∙ u₀ := by simpa [show (y + b) + a = (y + a) + b by abel] using hab
  have heq : artinLift τ hu₀ hw hab = artinLift τ hu₀ hw hba := by congr 1; abel
  exact sub_eq_sub_iff_add_eq_add.mpr <|
    (artinLift_add τ hrank hu₀ hw (add_notMem_of_mem_of_notMem hy ha) hb0 hab).symm.trans
      (heq.trans (artinLift_add τ hrank hu₀ hw (add_notMem_of_mem_of_notMem hy hb0) ha hba))

private lemma artinExt_eq_sub (hrank : 3 ≤ Module.rank K V) (hu₀ : u₀ ≠ 0)
    (hu₁ : u₁ ∉ K ∙ u₀) (hw : τ (K ∙ u₀) = L ∙ w₀) (v : V) {u' : V}
    (hu' : u' ∉ K ∙ u₀) (hvu' : v + u' ∉ K ∙ u₀) :
    artinExt τ hu₀ hu₁ hw v = artinLift τ hu₀ hw hvu' - artinLift τ hu₀ hw hu' := by
  by_cases hv : v ∉ K ∙ u₀
  · rw [artinExt_of_notMem τ hu₀ hu₁ hw hv, artinLift_add τ hrank hu₀ hw hv hu' hvu',
      add_sub_cancel_right]
  · push Not at hv; rw [artinExt_of_mem τ hu₀ hu₁ hw hv]
    by_cases hu'P : u' ∉ (K ∙ u₀) ⊔ (K ∙ u₁)
    · exact shift_diff_eq_of_notMem_plane τ hrank hu₀ hw hv hu₁ hu'P
    · push Not at hu'P; obtain ⟨z, hz⟩ := exists_notMem_plane_of_three_le_rank hrank u₀ u₁
      have hz' : z ∉ (K ∙ u₀) ⊔ (K ∙ u') := fun h ↦
        hz ((sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hu'P)) h)
      exact (shift_diff_eq_of_notMem_plane τ hrank hu₀ hw hv hu₁ hz).trans
        (shift_diff_eq_of_notMem_plane τ hrank hu₀ hw hv hu' hz').symm

private lemma exists_good_shift (hli : LinearIndependent K ![u₀, u₁, u₂]) (x y : V) :
    ∃ u' : V, u' ∉ K ∙ u₀ ∧ y + u' ∉ K ∙ u₀ ∧ (x + y) + u' ∉ K ∙ u₀ := by
  classical
  have hnot : ∀ b c : K, (b ≠ 0 ∨ c ≠ 0) → b • u₁ + c • u₂ ∉ K ∙ u₀ := fun b c hbc h ↦ by
    obtain ⟨a, ha⟩ := mem_span_singleton.mp h
    obtain ⟨_, hb0, hc0⟩ := coeffs_eq_zero_of_li3 hli (a := a) (b := -b) (c := -c)
      (by rw [neg_smul, neg_smul, ha]; abel)
    exact hbc.elim (fun hb ↦ hb (neg_eq_zero.mp hb0)) (fun hc ↦ hc (neg_eq_zero.mp hc0))
  have hu₁ : u₁ ∉ K ∙ u₀ := by simpa using hnot 1 0 (Or.inl one_ne_zero)
  have hu₂ : u₂ ∉ K ∙ u₀ := by simpa using hnot 0 1 (Or.inr one_ne_zero)
  have hu₁₂ : u₁ + u₂ ∉ K ∙ u₀ := by simpa using hnot 1 1 (Or.inl one_ne_zero)
  have hd12 : u₁ - u₂ ∉ K ∙ u₀ := by simpa [sub_eq_add_neg] using hnot 1 (-1) (Or.inl one_ne_zero)
  by_contra! hall
  have hor : ∀ z, z ∉ K ∙ u₀ → y + z ∈ K ∙ u₀ ∨ (x + y) + z ∈ K ∙ u₀ := fun z hz ↦
    if hyz : y + z ∈ K ∙ u₀ then Or.inl hyz else Or.inr (hall z hz hyz)
  rcases hor u₁ hu₁ with h1 | h1 <;> rcases hor u₂ hu₂ with h2 | h2 <;>
    rcases hor (u₁ + u₂) hu₁₂ with h3 | h3
  · exact hd12 (by rw [show u₁ - u₂ = (y + u₁) - (y + u₂) by abel]; exact sub_mem h1 h2)
  · exact hd12 (by rw [show u₁ - u₂ = (y + u₁) - (y + u₂) by abel]; exact sub_mem h1 h2)
  · exact hu₂ (by rw [show u₂ = (y + (u₁ + u₂)) - (y + u₁) by abel]; exact sub_mem h3 h1)
  · exact hu₁ (by
      rw [show u₁ = ((x + y) + (u₁ + u₂)) - ((x + y) + u₂) by abel]; exact sub_mem h3 h2)
  · exact hu₁ (by rw [show u₁ = (y + (u₁ + u₂)) - (y + u₂) by abel]; exact sub_mem h3 h2)
  · exact hu₂ (by
      rw [show u₂ = ((x + y) + (u₁ + u₂)) - ((x + y) + u₁) by abel]; exact sub_mem h3 h1)
  · exact hd12 (by
      rw [show u₁ - u₂ = ((x + y) + u₁) - ((x + y) + u₂) by abel]; exact sub_mem h1 h2)
  · exact hd12 (by
      rw [show u₁ - u₂ = ((x + y) + u₁) - ((x + y) + u₂) by abel]; exact sub_mem h1 h2)

private noncomputable def artinAddHom (hrank : 3 ≤ Module.rank K V)
    (hli : LinearIndependent K ![u₀, u₁, u₂]) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ∉ K ∙ u₀)
    (hw : τ (K ∙ u₀) = L ∙ w₀) : V →+ W where
  toFun := artinExt τ hu₀ hu₁ hw
  map_zero' := by
    rw [artinExt_of_mem τ hu₀ hu₁ hw (zero_mem _)]
    exact sub_eq_zero.mpr (by congr 1; exact zero_add u₁)
  map_add' x y := by
    obtain ⟨u', hu', hyu', hxyu'⟩ := exists_good_shift hli x y
    have hxyu'' : x + (y + u') ∉ K ∙ u₀ := by simpa [add_assoc] using hxyu'
    have hassoc : artinLift τ hu₀ hw hxyu'' = artinLift τ hu₀ hw hxyu' := by
      congr 1; exact (add_assoc x y u').symm
    rw [artinExt_eq_sub τ hrank hu₀ hu₁ hw x hyu' hxyu'', hassoc,
      artinExt_eq_sub τ hrank hu₀ hu₁ hw y hu' hyu',
      artinExt_eq_sub τ hrank hu₀ hu₁ hw (x + y) hu' hxyu']
    abel

private lemma artinAddHom_mem_and_ne_zero (hrank : 3 ≤ Module.rank K V)
    (hli : LinearIndependent K ![u₀, u₁, u₂]) (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₁ : u₁ ∉ K ∙ u₀) (hw : τ (K ∙ u₀) = L ∙ w₀) {x : V} (hx0 : x ≠ 0) :
    artinAddHom τ hrank hli hu₀ hu₁ hw x ∈ τ (K ∙ x) ∧
      artinAddHom τ hrank hli hu₀ hu₁ hw x ≠ 0 := by
  change artinExt τ hu₀ hu₁ hw x ∈ τ (K ∙ x) ∧ artinExt τ hu₀ hu₁ hw x ≠ 0
  by_cases hx : x ∉ K ∙ u₀
  · rw [artinExt_of_notMem τ hu₀ hu₁ hw hx]
    exact ⟨artinLift_mem τ hu₀ hw hx, artinLift_ne_zero τ hu₀ hw₀ hw hx⟩
  · push Not at hx
    have hu₂ : u₂ ∉ K ∙ u₀ := fun h ↦ by
      obtain ⟨a, ha⟩ := mem_span_singleton.mp h
      exact neg_ne_zero.mpr one_ne_zero
        (coeffs_eq_zero_of_li3 hli (a := a) (b := 0) (c := -1) (by simp [ha])).2.2
    have hmem : ∀ (u : V) (hu : u ∉ K ∙ u₀), artinExt τ hu₀ hu₁ hw x ∈ τ ((K ∙ x) ⊔ (K ∙ u)) :=
      fun u hu ↦ by
        rw [artinExt_eq_sub τ hrank hu₀ hu₁ hw x hu (add_notMem_of_mem_of_notMem hx hu)]
        have hsup : (K ∙ (x + u)) ⊔ (K ∙ u) ≤ (K ∙ x) ⊔ (K ∙ u) :=
          sup_le ((span_singleton_le_iff_mem _ _).mpr (add_mem
            (mem_sup_left (mem_span_singleton_self x))
            (mem_sup_right (mem_span_singleton_self u)))) le_sup_right
        exact τ.monotone hsup (by
          rw [τ.map_sup]; exact sub_mem (mem_sup_left (artinLift_mem τ hu₀ hw _))
            (mem_sup_right (artinLift_mem τ hu₀ hw hu)))
    have hinter : ((K ∙ x) ⊔ (K ∙ u₁)) ⊓ ((K ∙ x) ⊔ (K ∙ u₂)) ≤ K ∙ x := fun v ⟨hv1, hv2⟩ ↦ by
      obtain ⟨a₁, b₁, rfl⟩ := mem_sup_span_singleton.mp hv1
      obtain ⟨a₂, b₂, heq⟩ := mem_sup_span_singleton.mp hv2
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
      have hrel : ((a₁ - a₂) * c) • u₀ + b₁ • u₁ + (-b₂) • u₂ = 0 := by
        rw [sub_mul, sub_smul, mul_smul, mul_smul, neg_smul]
        exact (by abel : a₁ • c • u₀ - a₂ • c • u₀ + b₁ • u₁ + -(b₂ • u₂) =
          (a₁ • c • u₀ + b₁ • u₁) - (a₂ • c • u₀ + b₂ • u₂)).trans (sub_eq_zero.mpr heq.symm)
      rw [(coeffs_eq_zero_of_li3 hli hrel).2.1, zero_smul, add_zero]
      exact smul_mem _ a₁ (mem_span_singleton_self _)
    refine ⟨τ.monotone hinter (by rw [τ.map_inf]; exact ⟨hmem u₁ hu₁, hmem u₂ hu₂⟩),
      fun he0 ↦ hx0 ?_⟩
    rw [artinExt_of_mem τ hu₀ hu₁ hw hx, sub_eq_zero] at he0
    have hsp : K ∙ (x + u₁) = K ∙ u₁ := τ.injective <| by
      rw [span_artinLift τ hu₀ hw₀ hw (add_notMem_of_mem_of_notMem hx hu₁), he0,
        span_artinLift τ hu₀ hw₀ hw hu₁]
    have hbot : x ∈ (K ∙ u₀) ⊓ (K ∙ u₁) := ⟨hx, by
      rw [show x = (x + u₁) - u₁ by abel]
      exact sub_mem (hsp ▸ mem_span_singleton_self (x + u₁)) (mem_span_singleton_self u₁)⟩
    rwa [inf_span_eq_bot_of_notMem hu₁, mem_bot] at hbot

private lemma artinAddHom_anchor (hrank : 3 ≤ Module.rank K V)
    (hli : LinearIndependent K ![u₀, u₁, u₂]) (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₁ : u₁ ∉ K ∙ u₀) (hw : τ (K ∙ u₀) = L ∙ w₀) :
    artinAddHom τ hrank hli hu₀ hu₁ hw u₀ = w₀ := by
  have he_mem := (artinAddHom_mem_and_ne_zero τ hrank hli hu₀ hw₀ hu₁ hw hu₀).1
  have hsum1 : artinAddHom τ hrank hli hu₀ hu₁ hw u₀ + artinLift τ hu₀ hw hu₁ ∈
      τ (K ∙ (u₀ + u₁)) := by
    change artinExt τ hu₀ hu₁ hw u₀ + artinLift τ hu₀ hw hu₁ ∈ τ (K ∙ (u₀ + u₁))
    rw [artinExt_of_mem τ hu₀ hu₁ hw (mem_span_singleton_self u₀), sub_add_cancel]
    exact artinLift_mem τ hu₀ hw _
  have hdiff : artinAddHom τ hrank hli hu₀ hu₁ hw u₀ - w₀ ∈ τ (K ∙ u₀) ⊓ τ (K ∙ (u₀ + u₁)) := by
    refine ⟨sub_mem he_mem (hw ▸ mem_span_singleton_self w₀), ?_⟩
    rw [show artinAddHom τ hrank hli hu₀ hu₁ hw u₀ - w₀ =
      (artinAddHom τ hrank hli hu₀ hu₁ hw u₀ + artinLift τ hu₀ hw hu₁) -
        (w₀ + artinLift τ hu₀ hw hu₁) by abel]
    exact sub_mem hsum1 (add_artinLift_mem τ hu₀ hw hu₁)
  rw [← τ.map_inf, inf_span_add_left_eq_bot hu₁, τ.map_bot, mem_bot] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma eq_of_smul_add_smul_eq {w₁ w₂ : W} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hd : (L ∙ w₁) ⊓ (L ∙ w₂) = ⊥) {a₁ b₁ a₂ b₂ : L}
    (h : a₁ • w₁ + b₁ • w₂ = a₂ • w₁ + b₂ • w₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hbot : (a₁ - a₂) • w₁ ∈ (L ∙ w₁) ⊓ (L ∙ w₂) := ⟨smul_mem _ _ (mem_span_singleton_self w₁),
    by
      have hrew : (a₁ - a₂) • w₁ = (b₂ - b₁) • w₂ := by
        rw [sub_smul, sub_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (b₂ • w₂), ← h])
      exact hrew ▸ smul_mem _ _ (mem_span_singleton_self w₂)⟩
  rw [hd, mem_bot] at hbot
  have ha : a₁ = a₂ := sub_eq_zero.mp ((smul_eq_zero.mp hbot).resolve_right hw₁)
  subst ha
  have hb_sub : (b₁ - b₂) • w₂ = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h)
  exact ⟨rfl, sub_eq_zero.mp ((smul_eq_zero.mp hb_sub).resolve_right hw₂)⟩

private lemma smul_eq_of_line_preserving (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hu₁ : u₁ ∉ K ∙ u₀)
    (hw : τ (K ∙ u₀) = L ∙ w₀) (eAdd : V →+ W)
    (he_notMem : ∀ {x : V} (hx : x ∉ K ∙ u₀), eAdd x = artinLift τ hu₀ hw hx)
    (he_line : ∀ {x : V}, x ≠ 0 → τ (K ∙ x) = L ∙ eAdd x ∧ eAdd x ≠ 0)
    (σFun : K → L) (hσ_zero : σFun 0 = 0) (hσ_spec : ∀ a : K, σFun a • w₀ = eAdd (a • u₀))
    (a : K) (x : V) : eAdd (a • x) = σFun a • eAdd x := by
  have hnotMem : ∀ (ha : a ≠ 0) {z : V} (hz : z ∉ K ∙ u₀), eAdd (a • z) = σFun a • eAdd z :=
    fun ha {z} hz ↦ by
      have hz0 := ne_zero_of_notMem_span_singleton hz
      have haz0 := smul_ne_zero ha hz0
      have hmem_az : eAdd (a • z) ∈ L ∙ eAdd z := by
        rw [← (he_line hz0).1, ← span_singleton_smul_eq (IsUnit.mk0 a ha) z, (he_line haz0).1]
        exact mem_span_singleton_self _
      obtain ⟨α, hα⟩ := mem_span_singleton.mp hmem_az
      have huz0 := smul_ne_zero ha (add_ne_zero_of_notMem_span_singleton hz)
      have hmem_auz : eAdd (a • (u₀ + z)) ∈ L ∙ (w₀ + eAdd z) := by
        rw [he_notMem hz, ← span_add_artinLift τ hu₀ hw₀ hw hz,
          ← span_singleton_smul_eq (IsUnit.mk0 a ha) (u₀ + z), (he_line huz0).1]
        exact mem_span_singleton_self _
      obtain ⟨β, hβ⟩ := mem_span_singleton.mp hmem_auz
      have hsum_eq : σFun a • w₀ + α • eAdd z = β • w₀ + β • eAdd z := by
        rw [hσ_spec, hα, ← map_add, ← smul_add, ← hβ, smul_add]
      have hdisj : (L ∙ w₀) ⊓ (L ∙ eAdd z) = ⊥ := by
        rw [← hw, ← (he_line hz0).1, ← τ.map_inf, inf_span_eq_bot_of_notMem hz, τ.map_bot]
      obtain ⟨hβ_eq, hα_eq⟩ := eq_of_smul_add_smul_eq hw₀ (he_line hz0).2 hdisj hsum_eq
      rw [← hα, hα_eq, ← hβ_eq]
  by_cases ha : a = 0; · simp [ha, hσ_zero]
  by_cases hx : x ∉ K ∙ u₀; · exact hnotMem ha hx
  push Not at hx; have hxu₁ := add_notMem_of_mem_of_notMem hx hu₁
  calc eAdd (a • x) = eAdd (a • (x + u₁)) - eAdd (a • u₁) := by
        rw [← map_sub, smul_add, add_sub_cancel_right]
    _ = σFun a • eAdd (x + u₁) - σFun a • eAdd u₁ := by rw [hnotMem ha hxu₁, hnotMem ha hu₁]
    _ = σFun a • eAdd x := by rw [← smul_sub, ← map_sub, add_sub_cancel_right]

private lemma ringHom_surjective_of_line_preserving (hw₀ : w₀ ≠ 0)
    (hu₁ : u₁ ∉ K ∙ u₀) (hw : τ (K ∙ u₀) = L ∙ w₀) (eAdd : V →+ W) (he_u₀ : eAdd u₀ = w₀)
    (he_line : ∀ {x : V}, x ≠ 0 → τ (K ∙ x) = L ∙ eAdd x ∧ eAdd x ≠ 0) (σHom : K →+* L)
    (he_smul : ∀ (a : K) (x : V), eAdd (a • x) = σHom a • eAdd x) :
    Function.Surjective σHom := fun β ↦ by
  have hu₁0 := ne_zero_of_notMem_span_singleton hu₁
  have hdisj : (L ∙ w₀) ⊓ (L ∙ eAdd u₁) = ⊥ := by
    rw [← hw, ← (he_line hu₁0).1, ← τ.map_inf, inf_span_eq_bot_of_notMem hu₁, τ.map_bot]
  let z : W := w₀ + β • eAdd u₁
  have hz0 : z ≠ 0 := fun hz ↦ hw₀ <| by
    have hm : w₀ ∈ (L ∙ w₀) ⊓ (L ∙ eAdd u₁) := ⟨mem_span_singleton_self w₀,
      eq_neg_of_add_eq_zero_left hz ▸ neg_mem (smul_mem _ β (mem_span_singleton_self _))⟩
    rwa [hdisj, mem_bot] at hm
  have hz_le : L ∙ z ≤ τ ((K ∙ u₀) ⊔ (K ∙ u₁)) := by
    rw [τ.map_sup, hw, (he_line hu₁0).1, span_singleton_le_iff_mem]
    exact add_mem (mem_sup_left (mem_span_singleton_self w₀))
      (mem_sup_right (smul_mem _ β (mem_span_singleton_self _)))
  obtain ⟨v₀, hv₀0, hspan_pre⟩ := exists_span_eq_of_orderIso τ.symm hz0
  obtain ⟨a, b, rfl⟩ := mem_sup_span_singleton.mp
    ((τ.symm_apply_le.mpr hz_le) (hspan_pre.symm ▸ mem_span_singleton_self v₀))
  have hLz : L ∙ z = L ∙ eAdd (a • u₀ + b • u₁) := by
    rw [← τ.apply_symm_apply (L ∙ z), hspan_pre, (he_line hv₀0).1]
  obtain ⟨γ, hγ⟩ := mem_span_singleton.mp (hLz ▸ mem_span_singleton_self z)
  have hγ_eq : (γ * σHom a) • w₀ + (γ * σHom b) • eAdd u₁ = (1 : L) • w₀ + β • eAdd u₁ := by
    rw [one_smul, mul_smul, mul_smul, ← smul_add, ← he_u₀, ← he_smul a u₀, ← he_smul b u₁,
      ← map_add, hγ, he_u₀]
  obtain ⟨hγa, hγb⟩ := eq_of_smul_add_smul_eq hw₀ (he_line hu₁0).2 hdisj hγ_eq
  have ha0 : a ≠ 0 := by rintro rfl; simp at hγa
  refine ⟨a⁻¹ * b, ?_⟩
  have hγ_inv : γ = σHom a⁻¹ := by
    calc γ = γ * σHom (a * a⁻¹) := by rw [mul_inv_cancel₀ ha0, map_one, mul_one]
      _ = (γ * σHom a) * σHom a⁻¹ := by rw [map_mul, mul_assoc]
      _ = σHom a⁻¹ := by rw [hγa, one_mul]
  rw [map_mul, ← hγ_inv, hγb]

private lemma exists_artinAddHom (hrank : 3 ≤ Module.rank K V)
    (hli : LinearIndependent K ![u₀, u₁, u₂]) (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₁ : u₁ ∉ K ∙ u₀) (hw : τ (K ∙ u₀) = L ∙ w₀) :
    ∃ eAdd : V →+ W, eAdd u₀ = w₀ ∧
      (∀ {x : V} (hx : x ∉ K ∙ u₀), eAdd x = artinLift τ hu₀ hw hx) ∧
      (∀ {x : V}, x ≠ 0 → τ (K ∙ x) = L ∙ eAdd x ∧ eAdd x ≠ 0) :=
  ⟨artinAddHom τ hrank hli hu₀ hu₁ hw, artinAddHom_anchor τ hrank hli hu₀ hw₀ hu₁ hw,
    fun hx ↦ artinExt_of_notMem τ hu₀ hu₁ hw hx, fun hx ↦
      let ⟨hm, hn⟩ := artinAddHom_mem_and_ne_zero τ hrank hli hu₀ hw₀ hu₁ hw hx
      ⟨eq_span_singleton_of_mem_orderIso τ hx hm hn, hn⟩⟩

private lemma exists_artinRingEquiv (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hu₁ : u₁ ∉ K ∙ u₀)
    (hw : τ (K ∙ u₀) = L ∙ w₀) (eAdd : V →+ W) (he_u₀ : eAdd u₀ = w₀)
    (he_notMem : ∀ {x : V} (hx : x ∉ K ∙ u₀), eAdd x = artinLift τ hu₀ hw hx)
    (he_line : ∀ {x : V}, x ≠ 0 → τ (K ∙ x) = L ∙ eAdd x ∧ eAdd x ≠ 0) :
    ∃ σ : K ≃+* L, ∀ (a : K) (x : V), eAdd (a • x) = σ a • eAdd x := by
  have h_au₀ : ∀ a : K, ∃! α : L, α • w₀ = eAdd (a • u₀) := fun a ↦ by
    have hm : eAdd (a • u₀) ∈ L ∙ w₀ := by
      by_cases ha : a = 0; · simp [ha]
      rw [← hw, ← span_singleton_smul_eq (IsUnit.mk0 a ha) u₀]
      exact (he_line (smul_ne_zero ha hu₀)).1 ▸ mem_span_singleton_self _
    obtain ⟨α, hα⟩ := mem_span_singleton.mp hm
    exact ⟨α, hα, fun β hβ ↦ sub_eq_zero.mp <|
      (smul_eq_zero.mp (by rw [sub_smul, hβ, hα, sub_self])).resolve_right hw₀⟩
  let σFun : K → L := fun a ↦ (h_au₀ a).choose
  have hσ_spec : ∀ a : K, σFun a • w₀ = eAdd (a • u₀) := fun a ↦ (h_au₀ a).choose_spec.1
  have hσ_eq : ∀ {a : K} {α : L}, α • w₀ = eAdd (a • u₀) → α = σFun a :=
    fun {a α} hα ↦ (h_au₀ a).choose_spec.2 α hα
  have hσ_zero : σFun 0 = 0 := (hσ_eq (by simp)).symm
  have he_smul : ∀ (a : K) (x : V), eAdd (a • x) = σFun a • eAdd x :=
    smul_eq_of_line_preserving τ hu₀ hw₀ hu₁ hw eAdd he_notMem he_line σFun hσ_zero hσ_spec
  obtain ⟨σHom, hσ_apply⟩ : ∃ σHom : K →+* L, ∀ a : K, σHom a = σFun a :=
    ⟨{ toFun := σFun
       map_one' := (hσ_eq (by rw [one_smul, one_smul, he_u₀])).symm
       map_mul' := fun a b ↦
         (hσ_eq (by rw [mul_smul, mul_smul, he_smul a (b • u₀), hσ_spec b])).symm
       map_zero' := hσ_zero
       map_add' := fun a b ↦
         (hσ_eq (by rw [add_smul, add_smul, map_add, hσ_spec, hσ_spec])).symm }, fun _ ↦ rfl⟩
  have he_smul' : ∀ (a : K) (x : V), eAdd (a • x) = σHom a • eAdd x := fun a x ↦ by
    rw [hσ_apply, he_smul]
  have hσ_surj := ringHom_surjective_of_line_preserving τ hw₀ hu₁ hw eAdd he_u₀ he_line
    σHom he_smul'
  exact ⟨RingEquiv.ofBijective σHom ⟨σHom.injective, hσ_surj⟩, he_smul'⟩

end ArtinInternal

/-- **Subspace Lattice Isomorphism Theorem over Division Rings**: if `K` and `L` are division
rings, `3 ≤ Module.rank K V` (without assuming `V` or `W` is finite-dimensional), and
`τ : Submodule K V ≃o Submodule L W` is an order isomorphism, then there exist mutually inverse
ring homomorphisms `σ : K →+* L` and `σ' : L →+* K` and a `σ`-semilinear equivalence
`e : V ≃ₛₗ[σ] W` such that `τ M = M.map e.toLinearMap` for every submodule `M : Submodule K V`. -/
theorem exists_semilinearEquiv_of_orderIso (τ : Submodule K V ≃o Submodule L W)
    (hrank : 3 ≤ Module.rank K V) :
    ∃ (σ : K →+* L) (σ' : L →+* K) (_ : RingHomInvPair σ σ') (_ : RingHomInvPair σ' σ)
      (e : V ≃ₛₗ[σ] W), ∀ M : Submodule K V, τ M = M.map e.toLinearMap := by
  obtain ⟨v, hli0⟩ := Module.le_rank_iff.mp (show ((3 : ℕ) : Cardinal) ≤ Module.rank K V from hrank)
  let u₀ := v 0; let u₁ := v 1; let u₂ := v 2
  have hli : LinearIndependent K ![u₀, u₁, u₂] := by
    convert hli0 using 1; ext i; fin_cases i <;> rfl
  have hu₀ : u₀ ≠ 0 := hli.ne_zero 0
  have hu₁ : u₁ ∉ K ∙ u₀ := fun h ↦ by
    obtain ⟨a, ha⟩ := mem_span_singleton.mp h
    exact neg_ne_zero.mpr one_ne_zero
      (coeffs_eq_zero_of_li3 hli (a := a) (b := -1) (c := 0) (by simp [ha])).2.1
  obtain ⟨w₀, hw₀, hw⟩ := exists_span_eq_of_orderIso τ hu₀
  obtain ⟨eAdd, he_u₀, he_notMem, he_line⟩ := exists_artinAddHom τ hrank hli hu₀ hw₀ hu₁ hw
  obtain ⟨σ₀, he_smul⟩ := exists_artinRingEquiv τ hu₀ hw₀ hu₁ hw eAdd he_u₀ he_notMem he_line
  let σ : K →+* L := σ₀
  let σ' : L →+* K := σ₀.symm
  have hσσ' : RingHomInvPair σ σ' := RingHomInvPair.of_ringEquiv σ₀
  have hσ'σ : RingHomInvPair σ' σ := RingHomInvPair.of_ringEquiv_symm σ₀
  obtain ⟨eLin, heLin⟩ : ∃ eLin : V →ₛₗ[σ] W, ∀ x : V, eLin x = eAdd x :=
    ⟨{ eAdd with map_smul' := he_smul }, fun _ ↦ rfl⟩
  have he_inj : Function.Injective eLin := injective_iff_map_eq_zero _ |>.mpr fun x hx ↦
    by_contra fun hx0 ↦ (he_line hx0).2 ((heLin x).symm.trans hx)
  have he_surj : Function.Surjective eLin := fun w ↦ by
    by_cases hw0' : w = 0; · exact ⟨0, hw0' ▸ map_zero eLin⟩
    obtain ⟨x, hx0, hspan_x⟩ := exists_span_eq_of_orderIso τ.symm hw0'
    have hLw : L ∙ w = L ∙ eAdd x := by
      rw [← τ.apply_symm_apply (L ∙ w), hspan_x, (he_line hx0).1]
    obtain ⟨β, rfl⟩ := mem_span_singleton.mp (hLw ▸ mem_span_singleton_self w)
    exact ⟨σ₀.symm β • x, by rw [heLin, he_smul, σ₀.apply_symm_apply]⟩
  obtain ⟨eEquiv, heEquiv⟩ : ∃ eEquiv : V ≃ₛₗ[σ] W, ∀ x : V, eEquiv x = eAdd x :=
    ⟨LinearEquiv.ofBijective eLin ⟨he_inj, he_surj⟩, heLin⟩
  have htau : τ = semilinearOrderIso eEquiv := orderIso_ext_projectivization fun p ↦ by
    induction p using Projectivization.ind with | h x hx =>
    rw [Projectivization.submodule_mk, semilinearOrderIso_apply, Submodule.map_span,
      Set.image_singleton, LinearEquiv.coe_toLinearMap, heEquiv x]
    exact (he_line hx).1
  exact ⟨σ, σ', hσσ', hσ'σ, eEquiv, fun M ↦ DFunLike.congr_fun htau M⟩


/-- Finite-dimensional specialization of `Submodule.exists_semilinearEquiv_of_orderIso`. -/
theorem exists_semilinearEquiv_of_orderIso_of_finrank [FiniteDimensional K V]
    (τ : Submodule K V ≃o Submodule L W) (hrank : 3 ≤ Module.finrank K V) :
    ∃ (σ : K →+* L) (σ' : L →+* K) (_ : RingHomInvPair σ σ') (_ : RingHomInvPair σ' σ)
      (e : V ≃ₛₗ[σ] W), ∀ M : Submodule K V, τ M = M.map e.toLinearMap :=
  exists_semilinearEquiv_of_orderIso τ
    (by rw [← Module.finrank_eq_rank K V]; exact Nat.cast_le.mpr hrank)

end ArtinLiftAndFTPG

end Submodule

namespace Projectivization

section CollineationFTPG

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- **Fundamental Theorem of Projective Geometry**: over division rings `K` and `L`, if
`3 ≤ Module.rank K V` and `φ : ℙ K V ≃ ℙ L W` is a collineation, then there exist mutually inverse
ring homomorphisms `σ : K →+* L` and `σ' : L →+* K` and `e : V ≃ₛₗ[σ] W` such that
`φ = semilinearMapEquiv e`. -/
theorem exists_semilinearEquiv_of_isCollineation {φ : ℙ K V ≃ ℙ L W}
    (hφ : IsCollineation φ) (hrank : 3 ≤ Module.rank K V) :
    ∃ (σ : K →+* L) (σ' : L →+* K) (_ : RingHomInvPair σ σ') (_ : RingHomInvPair σ' σ)
      (e : V ≃ₛₗ[σ] W), φ = semilinearMapEquiv e := by
  obtain ⟨σ, σ', hσσ', hσ'σ, e, he⟩ :=
    Submodule.exists_semilinearEquiv_of_orderIso hφ.submoduleOrderIso hrank
  refine ⟨σ, σ', hσσ', hσ'σ, e, Equiv.ext fun p ↦ submodule_injective ?_⟩
  rw [submodule_semilinearMapEquiv, ← he p.submodule, hφ.submoduleOrderIso_submodule]

/-- Finite-dimensional specialization of `Projectivization.exists_semilinearEquiv_of_isCollineation`
when `3 ≤ Module.finrank K V`. -/
theorem exists_semilinearEquiv_of_isCollineation_of_finrank [FiniteDimensional K V]
    {φ : ℙ K V ≃ ℙ L W} (hφ : IsCollineation φ) (hrank : 3 ≤ Module.finrank K V) :
    ∃ (σ : K →+* L) (σ' : L →+* K) (_ : RingHomInvPair σ σ') (_ : RingHomInvPair σ' σ)
      (e : V ≃ₛₗ[σ] W), φ = semilinearMapEquiv e :=
  exists_semilinearEquiv_of_isCollineation hφ
    (by rw [← Module.finrank_eq_rank K V]; exact Nat.cast_le.mpr hrank)

end CollineationFTPG

end Projectivization

namespace Real

/-- Every ring homomorphism `σ : ℝ →+* ℝ` equals `RingHom.id ℝ`. -/
theorem ringHom_eq_id (σ : ℝ →+* ℝ) : σ = RingHom.id ℝ :=
  Subsingleton.elim σ (RingHom.id ℝ)

/-- Every ring automorphism `σ : ℝ ≃+* ℝ` equals `RingEquiv.refl ℝ`. -/
theorem ringEquiv_eq_refl (σ : ℝ ≃+* ℝ) : σ = RingEquiv.refl ℝ :=
  RingEquiv.ext (Real.ringHom_apply σ)

end Real

namespace Submodule

section MackeyReal

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Mackey's Subspace Lattice Isomorphism Theorem over `ℝ`**: if `3 ≤ Module.rank ℝ V` and
`τ : Submodule ℝ V ≃o Submodule ℝ W` is an order isomorphism, then there exists an `ℝ`-linear
equivalence `e : V ≃ₗ[ℝ] W` such that `τ M = M.map e.toLinearMap` for all `M : Submodule ℝ V`. -/
theorem exists_linearEquiv_real_of_orderIso (τ : Submodule ℝ V ≃o Submodule ℝ W)
    (hrank : 3 ≤ Module.rank ℝ V) :
    ∃ e : V ≃ₗ[ℝ] W, ∀ M : Submodule ℝ V, τ M = M.map e.toLinearMap := by
  obtain ⟨_, _, _, _, e₀, he₀⟩ := exists_semilinearEquiv_of_orderIso τ hrank
  refine ⟨{ e₀.toAddEquiv with
    map_smul' := fun r x ↦ by simp [Real.ringHom_apply] },
    fun M ↦ (he₀ M).trans (by ext; rfl)⟩

/-- Finite-dimensional specialization of `Submodule.exists_linearEquiv_real_of_orderIso`. -/
theorem exists_linearEquiv_real_of_orderIso_of_finrank [FiniteDimensional ℝ V]
    (τ : Submodule ℝ V ≃o Submodule ℝ W) (hrank : 3 ≤ Module.finrank ℝ V) :
    ∃ e : V ≃ₗ[ℝ] W, ∀ M : Submodule ℝ V, τ M = M.map e.toLinearMap :=
  exists_linearEquiv_real_of_orderIso τ
    (by rw [← Module.finrank_eq_rank ℝ V]; exact Nat.cast_le.mpr hrank)

/-- Coordinate-space specialization of Mackey's Subspace Lattice Theorem on `Fin n → ℝ` (`3 ≤ n`).
-/
theorem exists_linearEquiv_real_fin_of_orderIso {n : ℕ}
    (τ : Submodule ℝ (Fin n → ℝ) ≃o Submodule ℝ W) (hn : 3 ≤ n) :
    ∃ e : (Fin n → ℝ) ≃ₗ[ℝ] W, ∀ M : Submodule ℝ (Fin n → ℝ), τ M = M.map e.toLinearMap :=
  exists_linearEquiv_real_of_orderIso_of_finrank τ (by simpa using hn)

end MackeyReal

end Submodule

namespace Projectivization

section MackeyRealCollineation

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Real collineation rigidity: if `3 ≤ Module.rank ℝ V` and `φ : ℙ ℝ V ≃ ℙ ℝ W` is a
collineation, then `φ = mapEquiv e` for an `ℝ`-linear equivalence `e : V ≃ₗ[ℝ] W`. -/
theorem exists_linearEquiv_real_of_isCollineation {φ : ℙ ℝ V ≃ ℙ ℝ W}
    (hφ : IsCollineation φ) (hrank : 3 ≤ Module.rank ℝ V) :
    ∃ e : V ≃ₗ[ℝ] W, φ = mapEquiv e := by
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_real_of_orderIso hφ.submoduleOrderIso hrank
  refine ⟨e, Equiv.ext fun p ↦ submodule_injective ?_⟩
  rw [mapEquiv_def, submodule_semilinearMapEquiv, ← he p.submodule, hφ.submoduleOrderIso_submodule]

/-- Finite-dimensional specialization of real collineation rigidity (`3 ≤ Module.finrank ℝ V`). -/
theorem exists_linearEquiv_real_of_isCollineation_of_finrank [FiniteDimensional ℝ V]
    {φ : ℙ ℝ V ≃ ℙ ℝ W} (hφ : IsCollineation φ) (hrank : 3 ≤ Module.finrank ℝ V) :
    ∃ e : V ≃ₗ[ℝ] W, φ = mapEquiv e :=
  exists_linearEquiv_real_of_isCollineation hφ
    (by rw [← Module.finrank_eq_rank ℝ V]; exact Nat.cast_le.mpr hrank)

end MackeyRealCollineation

end Projectivization

namespace Submodule

section ComplexConjugationWitness

/-- Coordinatewise complex conjugation on `Fin n → ℂ` as a `starRingEnd ℂ`-semilinear equivalence.
-/
def complexConjSemilinearEquiv (n : ℕ) : (Fin n → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin n → ℂ) where
  toFun v i := star (v i)
  invFun v i := star (v i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

@[simp, grind =] theorem complexConjSemilinearEquiv_apply (n : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    complexConjSemilinearEquiv n v i = star (v i) := by rfl

/-- Order automorphism of `Submodule ℂ (Fin 3 → ℂ)` induced by coordinatewise complex conjugation.
-/
def complexConjOrderIsoFinThree : Submodule ℂ (Fin 3 → ℂ) ≃o Submodule ℂ (Fin 3 → ℂ) :=
  semilinearOrderIso (complexConjSemilinearEquiv 3)

@[simp, grind =] theorem complexConjOrderIsoFinThree_apply (M : Submodule ℂ (Fin 3 → ℂ)) :
    complexConjOrderIsoFinThree M = M.map (complexConjSemilinearEquiv 3).toLinearMap := by rfl

/-- **Field-Automorphism Separation over `ℂ` (`n = 3`)**: `complexConjOrderIsoFinThree` is not of
the form `M ↦ M.map e.toLinearMap` for any `ℂ`-linear equivalence `e : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 →
ℂ)`. -/
theorem not_exists_linearEquiv_complexConjOrderIsoFinThree :
    ¬ ∃ e : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      ∀ M : Submodule ℂ (Fin 3 → ℂ), complexConjOrderIsoFinThree M = M.map e.toLinearMap := by
  rintro ⟨e, he⟩
  let b₀ : Fin 3 → ℂ := ![1, 0, 0]; let b₁ : Fin 3 → ℂ := ![0, 1, 0]
  let u : Fin 3 → ℂ := ![1, 1, 0]; let v : Fin 3 → ℂ := ![1, Complex.I, 0]
  have mem_of_eq : ∀ x y : Fin 3 → ℂ, complexConjSemilinearEquiv 3 x = y → e x ∈ ℂ ∙ y :=
    fun x y hxy ↦ by
      have hm := he (ℂ ∙ x)
      rw [complexConjOrderIsoFinThree_apply, Submodule.map_span, Set.image_singleton,
        Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
            LinearEquiv.coe_toLinearMap,
        hxy] at hm
      exact hm ▸ mem_span_singleton_self (e x)
  obtain ⟨α₀, hα₀⟩ := mem_span_singleton.mp
    (mem_of_eq b₀ b₀ (by ext i; fin_cases i <;> simp [b₀]))
  obtain ⟨α₁, hα₁⟩ := mem_span_singleton.mp
    (mem_of_eq b₁ b₁ (by ext i; fin_cases i <;> simp [b₁]))
  obtain ⟨μ, hμ⟩ := mem_span_singleton.mp
    (mem_of_eq u u (by ext i; fin_cases i <;> simp [u]))
  obtain ⟨ν, hν⟩ := mem_span_singleton.mp
    (mem_of_eq v ![1, -Complex.I, 0] (by ext i; fin_cases i <;> simp [v]))
  have heu : e u = α₀ • b₀ + α₁ • b₁ := by
    rw [show u = b₀ + b₁ by ext i; fin_cases i <;> simp [u, b₀, b₁], map_add, ← hα₀, ← hα₁]
  have hev : e v = α₀ • b₀ + Complex.I • (α₁ • b₁) := by
    rw [show v = b₀ + Complex.I • b₁ by ext i; fin_cases i <;> simp [v, b₀, b₁],
      map_add, map_smul, ← hα₀, ← hα₁]
  rw [heu] at hμ; rw [hev] at hν
  have hα₁_eq : α₁ = α₀ :=
    (by simpa [u, b₀, b₁] using congr_fun hμ (1 : Fin 3) : μ = α₁).symm.trans
      (by simpa [u, b₀, b₁] using congr_fun hμ (0 : Fin 3))
  have hν0 : ν = α₀ := by simpa [b₀, b₁] using congr_fun hν (0 : Fin 3)
  have hν1 : -(ν * Complex.I) = Complex.I * α₁ := by
    simpa [b₀, b₁, mul_neg] using congr_fun hν (1 : Fin 3)
  rw [hν0, hα₁_eq, mul_comm α₀ Complex.I] at hν1
  have h2I : ((2 : ℂ) * Complex.I) * α₀ = 0 := by
    have hadd : Complex.I * α₀ + Complex.I * α₀ = 0 := by
      nth_rw 1 [← hν1]; exact neg_add_cancel _
    exact (by ring : ((2 : ℂ) * Complex.I) * α₀ = Complex.I * α₀ + Complex.I * α₀).trans hadd
  have hα₀_zero : α₀ = 0 :=
    (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  rw [hα₀_zero, zero_smul] at hα₀
  exact (fun h : b₀ = 0 ↦ (one_ne_zero (α := ℂ)) (by simpa [b₀] using congr_fun h (0 : Fin 3)))
    (e.injective (hα₀.symm.trans (map_zero e).symm))

end ComplexConjugationWitness

end Submodule

namespace Submodule

section RankTwoSharpness

/-- The one-dimensional `ℚ`-subspace `ℚ ∙ ![1, 2]` of `Fin 2 → ℚ`. -/
def rankTwoLineTwo : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![1, 2]

/-- The one-dimensional `ℚ`-subspace `ℚ ∙ ![1, 3]` of `Fin 2 → ℚ`. -/
def rankTwoLineThree : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![1, 3]

private lemma rankTwoSwap_mono :
    Monotone ⇑(@Equiv.swap _ (Classical.decEq _) rankTwoLineTwo rankTwoLineThree) := by
  let d := Classical.decEq (Submodule ℚ (Fin 2 → ℚ))
  have h2 : Module.finrank ℚ rankTwoLineTwo = 1 :=
    finrank_span_singleton (fun h ↦ (one_ne_zero (α := ℚ)) (by simpa using congr_fun h (0 : Fin 2)))
  have h3 : Module.finrank ℚ rankTwoLineThree = 1 :=
    finrank_span_singleton (fun h ↦ (one_ne_zero (α := ℚ)) (by simpa using congr_fun h (0 : Fin 2)))
  have hAb : rankTwoLineTwo ≠ ⊥ := by intro h; rw [h, finrank_bot] at h2; omega
  have hBb : rankTwoLineThree ≠ ⊥ := by intro h; rw [h, finrank_bot] at h3; omega
  have hAt : rankTwoLineTwo ≠ ⊤ := by
    intro h; rw [h, finrank_top, Module.finrank_fin_fun] at h2; omega
  have hBt : rankTwoLineThree ≠ ⊤ := by
    intro h; rw [h, finrank_top, Module.finrank_fin_fun] at h3; omega
  intro M N hMN
  rcases eq_or_lt_of_le hMN with rfl | hlt; · exact le_rfl
  by_cases hM : M = ⊥
  · subst hM; rw [@Equiv.swap_apply_of_ne_of_ne _ d _ _ _ hAb.symm hBb.symm]; exact bot_le
  · by_cases hN : N = ⊤
    · subst hN; rw [@Equiv.swap_apply_of_ne_of_ne _ d _ _ _ hAt.symm hBt.symm]; exact le_top
    · have hM1 : 0 < Module.finrank ℚ M := by
        simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hM)
      have hMN1 := Submodule.finrank_lt_finrank_of_lt hlt
      have hN1 : Module.finrank ℚ N < 2 := by
        simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hN)
      omega

/-- Order automorphism of `Submodule ℚ (Fin 2 → ℚ)` swapping `ℚ ∙ ![1, 2]` and `ℚ ∙ ![1, 3]`. -/
noncomputable def rankTwoSwapOrderIso :
    Submodule ℚ (Fin 2 → ℚ) ≃o Submodule ℚ (Fin 2 → ℚ) where
  toEquiv := @Equiv.swap _ (Classical.decEq _) rankTwoLineTwo rankTwoLineThree
  map_rel_iff' {M N} :=
    ⟨fun h ↦ by
      have hm := rankTwoSwap_mono h
      simpa [@Equiv.swap_apply_self _ (Classical.decEq _)] using hm,
     fun h ↦ rankTwoSwap_mono h⟩

@[simp] theorem rankTwoSwapOrderIso_lineTwo :
    rankTwoSwapOrderIso rankTwoLineTwo = rankTwoLineThree :=
  @Equiv.swap_apply_left _ (Classical.decEq _) rankTwoLineTwo rankTwoLineThree

@[simp] theorem rankTwoSwapOrderIso_lineThree :
    rankTwoSwapOrderIso rankTwoLineThree = rankTwoLineTwo :=
  @Equiv.swap_apply_right _ (Classical.decEq _) rankTwoLineTwo rankTwoLineThree

/-- `rankTwoSwapOrderIso` fixes every submodule distinct from `rankTwoLineTwo` and
`rankTwoLineThree`. -/
theorem rankTwoSwapOrderIso_of_ne {M : Submodule ℚ (Fin 2 → ℚ)}
    (h₂ : M ≠ rankTwoLineTwo) (h₃ : M ≠ rankTwoLineThree) : rankTwoSwapOrderIso M = M :=
  @Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _) _ _ _ h₂ h₃

private lemma span_ne_rankTwoLine {x : Fin 2 → ℚ} (k : ℚ) (hx : x 1 ≠ k * x 0) :
    (ℚ ∙ x) ≠ ℚ ∙ ![1, k] := fun heq ↦ by
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self x)
  have h0 : c = x 0 := by simpa using congr_fun hc (0 : Fin 2)
  have h1 : c * k = x 1 := by simpa using congr_fun hc (1 : Fin 2)
  exact hx (by rw [← h1, h0, mul_comm])

/-- **Rank-Two (`ℙ¹`) Sharpness Counterexample**: on `Fin 2 → ℚ`, `rankTwoSwapOrderIso` is not
induced by any semilinear equivalence `e : (Fin 2 → ℚ) ≃ₛₗ[σ] (Fin 2 → ℚ)`. -/
theorem not_exists_semilinearEquiv_rankTwoSwapOrderIso :
    ¬ ∃ (σ : ℚ →+* ℚ) (σ' : ℚ →+* ℚ) (_ : RingHomInvPair σ σ') (_ : RingHomInvPair σ' σ)
      (e : (Fin 2 → ℚ) ≃ₛₗ[σ] (Fin 2 → ℚ)),
      ∀ M : Submodule ℚ (Fin 2 → ℚ), rankTwoSwapOrderIso M = M.map e.toLinearMap := by
  rintro ⟨σ, σ', hσσ', hσ'σ, e, he⟩
  let e₀ : Fin 2 → ℚ := ![1, 0]; let e₁ : Fin 2 → ℚ := ![0, 1]; let d₁ : Fin 2 → ℚ := ![1, 1]
  have fix_mem : ∀ x : Fin 2 → ℚ, x 1 ≠ 2 * x 0 → x 1 ≠ 3 * x 0 → e x ∈ ℚ ∙ x := fun x h2 h3 ↦ by
    have hM := he (ℚ ∙ x)
    rw [rankTwoSwapOrderIso_of_ne (span_ne_rankTwoLine 2 h2) (span_ne_rankTwoLine 3 h3),
      Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap] at hM
    exact hM ▸ mem_span_singleton_self (e x)
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (fix_mem e₀ (by norm_num [e₀]) (by norm_num [e₀]))
  obtain ⟨b, hb⟩ := mem_span_singleton.mp (fix_mem e₁ (by norm_num [e₁]) (by norm_num [e₁]))
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (fix_mem d₁ (by norm_num [d₁]) (by norm_num [d₁]))
  have hed₁ : e d₁ = a • e₀ + b • e₁ := by
    rw [show d₁ = e₀ + e₁ by ext i; fin_cases i <;> simp [d₁, e₀, e₁], map_add, ← ha, ← hb]
  rw [hed₁] at hc
  have hab : b = a :=
    (by simpa [d₁, e₀, e₁] using congr_fun hc (1 : Fin 2) : c = b).symm.trans
      (by simpa [d₁, e₀, e₁] using congr_fun hc (0 : Fin 2))
  have hev₂ : e ![1, 2] = a • e₀ + (2 * a) • e₁ := by
    rw [show (![1, 2] : Fin 2 → ℚ) = e₀ + (2 : ℚ) • e₁ by ext i; fin_cases i <;> simp [e₀, e₁],
      map_add, e.map_smulₛₗ, map_ofNat, ← ha, ← hb, hab, smul_smul]
  have hmem₃ : e ![1, 2] ∈ rankTwoLineThree := by
    have hL₂ := he rankTwoLineTwo
    rw [rankTwoSwapOrderIso_lineTwo, rankTwoLineTwo, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_toLinearMap] at hL₂
    exact hL₂ ▸ mem_span_singleton_self (e ![1, 2])
  obtain ⟨d, hd⟩ := mem_span_singleton.mp hmem₃
  rw [hev₂] at hd
  have hd0 : d = a := by simpa [e₀, e₁] using congr_fun hd (0 : Fin 2)
  have hd1 : d * 3 = 2 * a := by simpa [e₀, e₁] using congr_fun hd (1 : Fin 2)
  have ha0 : a = 0 := by linarith
  rw [ha0, zero_smul] at ha
  exact (fun h : e₀ = 0 ↦ (one_ne_zero (α := ℚ)) (by simpa [e₀] using congr_fun h (0 : Fin 2)))
    (e.injective (ha.symm.trans (map_zero e).symm))

end RankTwoSharpness

end Submodule

namespace Projectivization

/-- Projective collineation sharpness on `ℙ ℚ (Fin 2 → ℚ)`: the collineation induced by
`Submodule.rankTwoSwapOrderIso` is not of the form `semilinearMapEquiv e`. -/
theorem not_exists_semilinearMapEquiv_rankTwoSwap :
    ¬ ∃ (σ : ℚ →+* ℚ) (σ' : ℚ →+* ℚ) (_ : RingHomInvPair σ σ') (_ : RingHomInvPair σ' σ)
      (e : (Fin 2 → ℚ) ≃ₛₗ[σ] (Fin 2 → ℚ)),
      equivOfSubmoduleOrderIso Submodule.rankTwoSwapOrderIso = semilinearMapEquiv e := by
  rintro ⟨σ, σ', hσσ', hσ'σ, e, he⟩
  have htau : Submodule.rankTwoSwapOrderIso = Submodule.semilinearOrderIso e :=
    Submodule.orderIso_ext_projectivization fun p ↦ by
      rw [← submodule_equivOfSubmoduleOrderIso, he, submodule_semilinearMapEquiv,
        Submodule.semilinearOrderIso_apply]
  exact Submodule.not_exists_semilinearEquiv_rankTwoSwapOrderIso
    ⟨σ, σ', hσσ', hσ'σ, e, fun M ↦ DFunLike.congr_fun htau M⟩

end Projectivization
