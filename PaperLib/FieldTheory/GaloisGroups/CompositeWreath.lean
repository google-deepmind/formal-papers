module

public import PaperLib.Algebra.Polynomial.Indecomposable
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import TauCeti.FieldTheory.GaloisGroups.Blocks
public import TauCeti.GroupTheory.Perm.Imprimitivity

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.ComputeDegree
import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples
import TauCeti.FieldTheory.GaloisGroups.Stabilizer

/-!
# Composite Polynomial Root Fibers, Imprimitivity, and Wreath Embeddings

When `p.comp q` in `F[X]` has `p ≠ 0` and `1 ≤ q.natDegree`, evaluating `q` fibers the roots of
`p.comp q` over the roots of `p`. This module constructs the composite root projection and fibers,
proves their Galois equivariance and block imprimitivity, characterizes `(Gal.restrictComp).ker`,
deduces the Galois primitivity obstruction to polynomial decomposability (with rational quartic
witnesses `X ^ 4 - 2` and `X ^ 4 + X + 1`), and constructs injective embeddings into permutation
wreath products attached to intermediate subfields of simple root extensions.

## Main declarations

- `Polynomial.compRootProj`, `Polynomial.compRootFiber`: composite root projection and fibers.
- `Polynomial.splits_map_of_splits_map_comp`, `Polynomial.splits_map_sub_C_of_splits_map_comp`,
  `Polynomial.compRootProj_surjective_of_splits`, `Polynomial.Separable.of_comp_left`,
  `Polynomial.natCard_compRootFiber`, `Polynomial.compRootProj_smul_eq_restrictComp_smul`:
  splitting/separability descent, surjectivity, fiber cardinality, and Galois equivariance.
- `Polynomial.Gal.smul_compRootFiber`, `Polynomial.Gal.isBlock_compRootFiber`,
  `Polynomial.Gal.mem_ker_restrictComp_tfae`, `Polynomial.Gal.compKerToPiPerm`,
  `Polynomial.Gal.compKerToPiPerm_injective`, `Polynomial.Gal.natCard_ker_restrictComp_dvd`,
  `Polynomial.Gal.natCard_gal_comp_dvd`: fiber block property, kernel 3-way equivalence, injective
  fiberwise permutation embedding, and order divisibilities.
- `Polynomial.Gal.not_isPreprimitive_comp`, `Polynomial.IsIndecomposable.of_isPreprimitive_gal`,
  `Polynomial.isDecomposable_X_pow_four_sub_two`,
  `Polynomial.not_isPreprimitive_gal_X_pow_four_sub_two`,
  `Polynomial.isPreprimitive_gal_X_pow_four_add_X_add_one`,
  `Polynomial.isIndecomposable_X_pow_four_add_X_add_one`: primitivity obstruction to
  decomposability and concrete rational quartic witnesses over `ℚ`.
- `Polynomial.intermediateFieldRootBlock`, `Polynomial.intermediateFieldBlockOrbit`,
  `Polynomial.intermediateFieldWreathHom`, `Polynomial.natCard_intermediateFieldRootBlock`,
  `Polynomial.stabilizer_intermediateFieldRootBlock`,
  `Polynomial.natCard_intermediateFieldBlockOrbit`,
  `Polynomial.intermediateFieldWreathHom_injective`,
  `Polynomial.intermediateFieldWreathHom_right`,
  `Polynomial.comap_intermediateFieldWreathHom_range_inl`,
  `Polynomial.natDegree_eq_finrank_mul_finrank_of_le_adjoin`,
  `Polynomial.natCard_gal_dvd_factorial_pow_mul_factorial`: intermediate-field root blocks,
  wreath-product embeddings, and degree/order divisibility.

## References

* John Cullinan, *On the Irreducibility of the Krawtchouck Polynomials*, arXiv:2212.07539 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise IntermediateField
open MulAction

namespace Polynomial

/-! ### 1. Composite root projection and fibers -/

section CompRootProjFiber

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {p q : F[X]}

/-- For `hp : p ≠ 0`, evaluating `q` sends every root of `p.comp q` in an extension `E / F` to a
root of `p` in `E`. -/
theorem aeval_mem_rootSet_of_mem_rootSet_comp (hp : p ≠ 0) {α : E}
    (hα : α ∈ (p.comp q).rootSet E) : aeval α q ∈ p.rootSet E := by
  rw [mem_rootSet_of_ne hp]
  have h0 : aeval α (p.comp q) = 0 := aeval_eq_zero_of_mem_rootSet hα
  rwa [aeval_comp] at h0

/-- The composite root projection `(p.comp q).rootSet E → p.rootSet E` for `hp : p ≠ 0`, sending
a root `α` of `p.comp q` in `E` to `aeval (α : E) q`. -/
noncomputable def compRootProj (hp : p ≠ 0) :
    (p.comp q).rootSet E → p.rootSet E :=
  fun α ↦ ⟨aeval (α : E) q, aeval_mem_rootSet_of_mem_rootSet_comp hp α.property⟩

/-- Definitional unfolding of `Polynomial.compRootProj`. -/
theorem compRootProj_def (hp : p ≠ 0) :
    compRootProj (q := q) (E := E) hp =
      fun α ↦ ⟨aeval (α : E) q, aeval_mem_rootSet_of_mem_rootSet_comp hp α.property⟩ :=
  (rfl)

/-- Ambient field coercion of `Polynomial.compRootProj`. -/
@[simp, grind =]
theorem coe_compRootProj_apply (hp : p ≠ 0) (α : (p.comp q).rootSet E) :
    (compRootProj hp α : E) = aeval (α : E) q := by
  rw [compRootProj_def]

/-- The composite root fiber over `β : p.rootSet E`, defined as the preimage of `{β}` under
`Polynomial.compRootProj`. -/
noncomputable def compRootFiber (hp : p ≠ 0) (β : p.rootSet E) :
    Set ((p.comp q).rootSet E) :=
  compRootProj (q := q) (E := E) hp ⁻¹' {β}

/-- Definitional unfolding of `Polynomial.compRootFiber`. -/
theorem compRootFiber_def (hp : p ≠ 0) (β : p.rootSet E) :
    compRootFiber (q := q) (E := E) hp β = compRootProj (q := q) (E := E) hp ⁻¹' {β} :=
  (rfl)

/-- Membership in `Polynomial.compRootFiber` in terms of `Polynomial.compRootProj`. -/
@[simp, grind =]
theorem mem_compRootFiber_iff (hp : p ≠ 0) (β : p.rootSet E) (α : (p.comp q).rootSet E) :
    α ∈ compRootFiber hp β ↔ compRootProj hp α = β := by
  rw [compRootFiber_def, Set.mem_preimage, Set.mem_singleton_iff]

/-- Membership in `Polynomial.compRootFiber` in terms of polynomial evaluation `aeval`. -/
theorem mem_compRootFiber_iff_aeval (hp : p ≠ 0) (β : p.rootSet E) (α : (p.comp q).rootSet E) :
    α ∈ compRootFiber hp β ↔ aeval (α : E) q = (β : E) := by
  rw [mem_compRootFiber_iff, Subtype.ext_iff, coe_compRootProj_apply]

/-! ### 2. Fiber identification, splitting surjectivity, and separability -/

/-- If `p ≠ 0` and `1 ≤ q.natDegree`, then `p.comp q ≠ 0`. -/
theorem comp_ne_zero_of_ne_zero (hp : p ≠ 0) (hq : 1 ≤ q.natDegree) : p.comp q ≠ 0 := by
  rintro h0
  rcases comp_eq_zero_iff.mp h0 with rfl | ⟨_, hqC⟩
  · exact hp rfl
  · rw [hqC, natDegree_C] at hq; omega

private lemma map_sub_C_ne_zero (hq : 1 ≤ q.natDegree) (c : E) :
    q.map (algebraMap F E) - C c ≠ 0 := fun h0 ↦ by
  have hd := congrArg natDegree h0
  rw [natDegree_sub_C, natDegree_map, natDegree_zero] at hd; omega

/-- For `p ≠ 0` and `1 ≤ q.natDegree`, an element `x : E` belongs to the ambient image of
`compRootFiber hp β` if and only if `x` belongs to the root set of
`q.map (algebraMap F E) - C (β : E)`. -/
theorem mem_image_val_compRootFiber_iff (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (β : p.rootSet E) (x : E) :
    x ∈ Subtype.val '' compRootFiber (q := q) hp β ↔
      x ∈ (q.map (algebraMap F E) - C (β : E)).rootSet E := by
  rw [mem_rootSet_of_ne (map_sub_C_ne_zero hq (β : E)), map_sub, aeval_map_algebraMap,
    aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
  refine ⟨fun ⟨α, hα, hval⟩ ↦ hval ▸ (mem_compRootFiber_iff_aeval hp β α).mp hα, fun hx ↦ ?_⟩
  have hxpq : x ∈ (p.comp q).rootSet E := by
    rw [mem_rootSet_of_ne (comp_ne_zero_of_ne_zero hp hq), aeval_comp, hx]
    exact aeval_eq_zero_of_mem_rootSet β.property
  exact ⟨⟨x, hxpq⟩, (mem_compRootFiber_iff_aeval hp β ⟨x, hxpq⟩).mpr hx, rfl⟩

/-- Read inside `E`, the composite root fiber over `β` equals the root set of
`q.map (algebraMap F E) - C (β : E)`. -/
@[simp]
theorem image_val_compRootFiber_eq_rootSet (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (β : p.rootSet E) :
    Subtype.val '' compRootFiber (q := q) hp β = (q.map (algebraMap F E) - C (β : E)).rootSet E :=
  Set.ext (mem_image_val_compRootFiber_iff hp hq β)

/-- The composite root fibers over `p.rootSet E` are pairwise disjoint. -/
theorem pairwiseDisjoint_compRootFiber (hp : p ≠ 0) :
    (Set.univ : Set (p.rootSet E)).PairwiseDisjoint (compRootFiber (q := q) (E := E) hp) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (((mem_compRootFiber_iff hp _ _).mp h₁).symm.trans ((mem_compRootFiber_iff hp _ _).mp h₂))

/-- The composite root fibers over `p.rootSet E` partition `(p.comp q).rootSet E`. -/
theorem iUnion_compRootFiber_eq_univ (hp : p ≠ 0) :
    ⋃ β : p.rootSet E, compRootFiber (q := q) (E := E) hp β = Set.univ :=
  Set.eq_univ_of_forall fun α ↦
    Set.mem_iUnion.mpr ⟨compRootProj hp α, (mem_compRootFiber_iff hp _ α).mpr rfl⟩

/-- If `(p.comp q).map (algebraMap F E)` splits into linear factors over `E` and
`1 ≤ q.natDegree`, then `p.map (algebraMap F E)` splits into linear factors over `E`. -/
theorem splits_map_of_splits_map_comp (hq : 1 ≤ q.natDegree)
    (hsplit : ((p.comp q).map (algebraMap F E)).Splits) :
    (p.map (algebraMap F E)).Splits := by
  let Ω := AlgebraicClosure E
  apply Splits.of_splits_map (algebraMap E Ω) (IsAlgClosed.splits _)
  intro r hr
  have hp0 : p ≠ 0 := by rintro rfl; simp at hr
  have hqdeg : 0 < (q.map (algebraMap F Ω)).degree := by
    rw [degree_map_eq_of_injective (algebraMap F Ω).injective,
      degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega))]
    exact_mod_cast hq
  have hdeg : ((q.map (algebraMap F Ω)) - C r).degree ≠ 0 :=
    (degree_sub_C hqdeg).trans_ne hqdeg.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero, eval_map] at hz
  have hzr : (((p.comp q).map (algebraMap F E)).map (algebraMap E Ω)).IsRoot z := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, IsRoot.def, eval_map, eval₂_comp,
      ← eval_map, hz]
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hr
    exact (mem_roots (map_ne_zero hp0)).mp hr
  have hpq0 : (p.comp q).map (algebraMap F E) ≠ 0 :=
    map_ne_zero (comp_ne_zero_of_ne_zero hp0 hq)
  obtain ⟨z₀, rfl⟩ := hsplit.mem_range_of_isRoot hpq0 hzr
  refine ⟨aeval z₀ q, ?_⟩
  rw [← hz, aeval_def, ← eval_map, ← Polynomial.eval_map_apply (algebraMap E Ω),
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map]

/-- If `(p.comp q).map (algebraMap F E)` splits into linear factors over `E`, `p ≠ 0`, and
`1 ≤ q.natDegree`, then every fiber polynomial `q.map (algebraMap F E) - C (β : E)` splits into
linear factors over `E`. -/
theorem splits_map_sub_C_of_splits_map_comp (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hsplit : ((p.comp q).map (algebraMap F E)).Splits) (β : p.rootSet E) :
    (q.map (algebraMap F E) - C (β : E)).Splits := by
  let Ω := AlgebraicClosure E
  apply Splits.of_splits_map (algebraMap E Ω) (IsAlgClosed.splits _)
  intro z hz
  have hzr := (mem_roots (map_ne_zero (map_sub_C_ne_zero hq (β : E)))).mp hz
  rw [IsRoot.def, Polynomial.map_sub, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
    Polynomial.map_C, eval_sub, eval_C, sub_eq_zero, eval_map] at hzr
  have hpqz : (((p.comp q).map (algebraMap F E)).map (algebraMap E Ω)).IsRoot z := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, IsRoot.def, eval_map, eval₂_comp, hzr]
    have hβ := congrArg (algebraMap E Ω) (aeval_eq_zero_of_mem_rootSet β.property)
    rwa [map_zero, aeval_def, ← eval_map, ← Polynomial.eval_map_apply (algebraMap E Ω),
      Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map] at hβ
  exact hsplit.mem_range_of_isRoot (map_ne_zero (comp_ne_zero_of_ne_zero hp hq)) hpqz

/-- Under the hypotheses of `splits_map_sub_C_of_splits_map_comp`, every fiber polynomial
`q.map (algebraMap F E) - C (β : E)` has a nonempty root set in `E`. -/
theorem nonempty_rootSet_map_sub_C_of_splits_map_comp (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hsplit : ((p.comp q).map (algebraMap F E)).Splits) (β : p.rootSet E) :
    ((q.map (algebraMap F E) - C (β : E)).rootSet E).Nonempty := by
  have hdeg : (q.map (algebraMap F E) - C (β : E)).degree ≠ 0 :=
    degree_ne_of_natDegree_ne (by rw [natDegree_sub_C, natDegree_map]; exact Nat.ne_of_gt hq)
  obtain ⟨z, hz⟩ := (splits_map_sub_C_of_splits_map_comp hp hq hsplit β).exists_eval_eq_zero hdeg
  exact ⟨z, (mem_rootSet_of_ne (map_sub_C_ne_zero hq (β : E))).mpr (by simpa using hz)⟩

/-- Under the hypotheses of `splits_map_sub_C_of_splits_map_comp`, every composite root fiber
`compRootFiber hp β` is nonempty. -/
theorem nonempty_compRootFiber_of_splits_map_comp (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hsplit : ((p.comp q).map (algebraMap F E)).Splits) (β : p.rootSet E) :
    (compRootFiber (q := q) (E := E) hp β).Nonempty := by
  obtain ⟨z, hz⟩ := nonempty_rootSet_map_sub_C_of_splits_map_comp hp hq hsplit β
  obtain ⟨α, hα, -⟩ := (mem_image_val_compRootFiber_iff hp hq β z).mpr hz
  exact ⟨α, hα⟩

/-- When `(p.comp q).map (algebraMap F E)` splits over `E`, `p ≠ 0`, and `1 ≤ q.natDegree`, the
composite root projection `compRootProj hp` is surjective. -/
theorem compRootProj_surjective_of_splits (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hsplit : ((p.comp q).map (algebraMap F E)).Splits) :
    Function.Surjective (compRootProj (q := q) (E := E) hp) := fun β ↦ by
  obtain ⟨α, hα⟩ := nonempty_compRootFiber_of_splits_map_comp hp hq hsplit β
  exact ⟨α, (mem_compRootFiber_iff hp β α).mp hα⟩

/-- If `p.comp q` is separable over a field `F` and `1 ≤ q.natDegree`, then `p` is separable over
`F`. -/
theorem Separable.of_comp_left (hq : 1 ≤ q.natDegree) (hsep : (p.comp q).Separable) :
    p.Separable := by
  classical
  have hd : IsCoprime (p.comp q) (p.derivative.comp q) := by
    rw [separable_def, derivative_comp] at hsep; exact hsep.of_mul_right_right
  let g := EuclideanDomain.gcd p p.derivative
  have hg_dvd : g.comp q ∣ p.comp q :=
    (compRingHom q).map_dvd (EuclideanDomain.gcd_dvd_left p p.derivative)
  have hg_dvd' : g.comp q ∣ p.derivative.comp q :=
    (compRingHom q).map_dvd (EuclideanDomain.gcd_dvd_right p p.derivative)
  have hu : IsUnit (g.comp q) := hd.isUnit_of_dvd' hg_dvd hg_dvd'
  have hdeg0 : g.natDegree * q.natDegree = 0 := by
    rw [← natDegree_comp]
    exact natDegree_eq_zero_of_isUnit hu
  have hgdeg0 : g.natDegree = 0 := (mul_eq_zero.mp hdeg0).resolve_right (by omega)
  have hgne0 : g ≠ 0 := fun h0 ↦ by
    have hp0 := (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    exact not_isCoprime_zero_zero (by simpa [hp0] using hd)
  have hgu : IsUnit g :=
    isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hgne0, hgdeg0]; rfl)
  exact EuclideanDomain.isCoprime_of_dvd (fun ⟨h1, _⟩ ↦ hgne0 (by simp [g, h1]))
    fun z hz _ hzp hzpd ↦ hz (isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd hzp hzpd) hgu)

/-- If `p.comp q` is separable over `F`, then for every root `β : p.rootSet E` in an extension
`E / F`, the fiber polynomial `q.map (algebraMap F E) - C (β : E)` is separable over `E`. -/
theorem separable_map_sub_C_of_separable_comp (hsep : (p.comp q).Separable) (β : p.rootSet E) :
    (q.map (algebraMap F E) - C (β : E)).Separable := by
  have hdvd_p : X - C (β : E) ∣ p.map (algebraMap F E) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap]
    exact aeval_eq_zero_of_mem_rootSet β.property
  have hdvd_pq : q.map (algebraMap F E) - C (β : E) ∣ (p.comp q).map (algebraMap F E) := by
    have h1 := (compRingHom (q.map (algebraMap F E))).map_dvd hdvd_p
    simpa [Polynomial.map_comp] using h1
  exact hsep.map.of_dvd hdvd_pq

/-- When `p ≠ 0`, `1 ≤ q.natDegree`, `(p.comp q).map (algebraMap F E)` splits over `E`, and
`p.comp q` is separable over `F`, every composite root fiber `compRootFiber hp β` has
cardinality `q.natDegree` (`Nat.card` form). -/
theorem natCard_compRootFiber (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hsplit : ((p.comp q).map (algebraMap F E)).Splits) (hsep : (p.comp q).Separable)
    (β : p.rootSet E) :
    Nat.card (compRootFiber (q := q) (E := E) hp β) = q.natDegree := by
  have hsplit_fib := splits_map_sub_C_of_splits_map_comp hp hq hsplit β
  have hsep_fib := separable_map_sub_C_of_separable_comp hsep β
  have hsplit_id : ((q.map (algebraMap F E) - C (β : E)).map (algebraMap E E)).Splits := by
    simpa using hsplit_fib
  rw [Nat.card_congr (Equiv.Set.image Subtype.val _ Subtype.val_injective),
    image_val_compRootFiber_eq_rootSet hp hq β, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hsep_fib hsplit_id, natDegree_sub_C, natDegree_map]

/-- Set-cardinality (`Set.ncard`) form of `Polynomial.natCard_compRootFiber`. -/
theorem ncard_compRootFiber (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hsplit : ((p.comp q).map (algebraMap F E)).Splits) (hsep : (p.comp q).Separable)
    (β : p.rootSet E) :
    (compRootFiber (q := q) (E := E) hp β).ncard = q.natDegree := by
  rw [← Nat.card_coe_set_eq, natCard_compRootFiber hp hq hsplit hsep β]

end CompRootProjFiber

/-! ### 3. Galois equivariance, fiber imprimitivity, kernel, and indecomposability -/

section SplittingFieldComp

variable {F : Type*} [Field F] {p q : F[X]}

/-- Surjectivity of `Polynomial.Gal.restrictComp` under `1 ≤ q.natDegree`. -/
theorem Gal.restrictComp_surjective_of_one_le_natDegree (p q : F[X]) (hq : 1 ≤ q.natDegree)
    (hq0 : q.natDegree ≠ 0 := Nat.ne_of_gt hq) :
    Function.Surjective (Gal.restrictComp p q hq0) :=
  Gal.restrictComp_surjective p q hq0

/-- Galois equivariance of `Polynomial.compRootProj` over `L = (p.comp q).SplittingField`: for
every `σ : (p.comp q).Gal` and `α : (p.comp q).rootSet L` (with `p` splitting in `L`),
`compRootProj hp (σ • α) = Gal.restrictComp p q hq0 σ • compRootProj hp α`. -/
theorem compRootProj_smul_eq_restrictComp_smul (hp : p ≠ 0) (hq0 : q.natDegree ≠ 0)
    [Fact ((p.map (algebraMap F (p.comp q).SplittingField)).Splits)]
    (σ : (p.comp q).Gal) (α : (p.comp q).rootSet (p.comp q).SplittingField) :
    compRootProj hp (σ • α) = Gal.restrictComp p q hq0 σ • compRootProj hp α := by
  apply Subtype.ext
  have hr : ((Gal.restrictComp p q hq0 σ • compRootProj hp α :
      p.rootSet (p.comp q).SplittingField) : (p.comp q).SplittingField) =
      σ (compRootProj hp α) :=
    Gal.restrict_smul (E := (p.comp q).SplittingField)
      (σ : Gal((p.comp q).SplittingField/F)) (compRootProj hp α)
  rw [coe_compRootProj_apply, Gal.coe_smul, hr, coe_compRootProj_apply]
  have ha := aeval_algHom_apply (AlgHom.ofClass σ :
    (p.comp q).SplittingField →ₐ[F] (p.comp q).SplittingField)
    (α : (p.comp q).SplittingField) q
  rwa [AlgHom.coe_ofClass] at ha

namespace Gal

private lemma coe_restrictComp_smul (hq0 : q.natDegree ≠ 0)
    [Fact ((p.map (algebraMap F (p.comp q).SplittingField)).Splits)]
    (σ : (p.comp q).Gal) (β : p.rootSet (p.comp q).SplittingField) :
    ((restrictComp p q hq0 σ • β : p.rootSet (p.comp q).SplittingField) :
      (p.comp q).SplittingField) = σ β :=
  restrict_smul (E := (p.comp q).SplittingField) (σ : Gal((p.comp q).SplittingField/F)) β

/-- Every automorphism `σ : (p.comp q).Gal` permutes the composite root fibers according to
`Gal.restrictComp`: `σ • compRootFiber hp β = compRootFiber hp (restrictComp p q hq0 σ • β)`. -/
theorem smul_compRootFiber (hp : p ≠ 0) (hq0 : q.natDegree ≠ 0)
    [Fact ((p.map (algebraMap F (p.comp q).SplittingField)).Splits)]
    (σ : (p.comp q).Gal) (β : p.rootSet (p.comp q).SplittingField) :
    σ • compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β =
      compRootFiber (q := q) (E := (p.comp q).SplittingField) hp (restrictComp p q hq0 σ • β) := by
  ext γ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_compRootFiber_iff, mem_compRootFiber_iff,
    compRootProj_smul_eq_restrictComp_smul hp hq0, map_inv, inv_smul_eq_iff]

/-- Every composite root fiber `compRootFiber hp β` in `(p.comp q).SplittingField` is a block
of imprimitivity for `(p.comp q).Gal` on `(p.comp q).rootSet (p.comp q).SplittingField`. -/
theorem isBlock_compRootFiber (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (β : p.rootSet (p.comp q).SplittingField) :
    IsBlock (p.comp q).Gal (compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β) := by
  have hq0 : q.natDegree ≠ 0 := Nat.ne_of_gt hq
  let _ : Fact ((p.map (algebraMap F (p.comp q).SplittingField)).Splits) :=
    ⟨splits_in_splittingField_of_comp p q hq0⟩
  rw [isBlock_iff_smul_eq_of_nonempty]
  intro σ hne
  rw [smul_compRootFiber hp hq0 σ β] at hne ⊢
  by_contra hneq
  have hβ : restrictComp p q hq0 σ • β ≠ β := fun heq ↦ hneq (congrArg _ heq)
  exact hne.ne_empty (Set.disjoint_iff_inter_eq_empty.mp
    (pairwiseDisjoint_compRootFiber hp trivial trivial hβ))

/-- An automorphism `σ : (p.comp q).Gal` lies in `(restrictComp p q hq0).ker` if and only if `σ`
fixes every root of `p` in `(p.comp q).SplittingField`. -/
theorem mem_ker_restrictComp_iff_forall_rootSet (hq0 : q.natDegree ≠ 0)
    (σ : (p.comp q).Gal) :
    σ ∈ (restrictComp p q hq0).ker ↔
      ∀ β : p.rootSet (p.comp q).SplittingField, σ (β : (p.comp q).SplittingField) = β := by
  let _ : Fact ((p.map (algebraMap F (p.comp q).SplittingField)).Splits) :=
    ⟨splits_in_splittingField_of_comp p q hq0⟩
  rw [MonoidHom.mem_ker, ← (galActionHom_injective p (p.comp q).SplittingField).eq_iff,
    map_one, Equiv.Perm.ext_iff]
  refine ⟨fun h β ↦ ?_, fun h β ↦ Subtype.ext ?_⟩
  · have hβ := congrArg Subtype.val (h β)
    rwa [galActionHom, MulAction.toPermHom_apply, MulAction.toPerm_apply,
      coe_restrictComp_smul hq0 σ β] at hβ
  · rw [galActionHom, MulAction.toPermHom_apply, MulAction.toPerm_apply,
      coe_restrictComp_smul hq0 σ β]
    exact h β

/-- For `p ≠ 0` and `1 ≤ q.natDegree`, an automorphism `σ : (p.comp q).Gal` fixes every root of `p`
in `(p.comp q).SplittingField` if and only if `σ` stabilizes every composite root fiber setwise. -/
theorem forall_rootSet_eq_iff_forall_smul_compRootFiber (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (σ : (p.comp q).Gal) :
    (∀ β : p.rootSet (p.comp q).SplittingField, σ (β : (p.comp q).SplittingField) = β) ↔
      ∀ β : p.rootSet (p.comp q).SplittingField,
        σ • compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β =
          compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β := by
  have hq0 : q.natDegree ≠ 0 := Nat.ne_of_gt hq
  let _ : Fact ((p.map (algebraMap F (p.comp q).SplittingField)).Splits) :=
    ⟨splits_in_splittingField_of_comp p q hq0⟩
  refine ⟨fun h β ↦ ?_, fun h β ↦ ?_⟩
  · have hβ : restrictComp p q hq0 σ • β = β :=
      Subtype.ext ((coe_restrictComp_smul hq0 σ β).trans (h β))
    rw [smul_compRootFiber hp hq0 σ β, hβ]
  · have hne := nonempty_compRootFiber_of_splits_map_comp hp hq
      (SplittingField.splits (p.comp q)) β
    have hsmul := h β
    rw [smul_compRootFiber hp hq0 σ β] at hsmul
    have hβ : restrictComp p q hq0 σ • β = β := by
      by_contra hneq
      have hdisj : Disjoint (compRootFiber (q := q) (E := (p.comp q).SplittingField) hp
          (restrictComp p q hq0 σ • β))
          (compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β) :=
        pairwiseDisjoint_compRootFiber hp trivial trivial hneq
      rw [hsmul, disjoint_self, Set.bot_eq_empty] at hdisj
      exact hne.ne_empty hdisj
    have hval := congrArg Subtype.val hβ
    rwa [coe_restrictComp_smul hq0 σ β] at hval

/-- For `p ≠ 0` and `1 ≤ q.natDegree`, an automorphism `σ : (p.comp q).Gal` lies in
`(restrictComp p q hq0).ker` if and only if `σ` stabilizes every composite root fiber setwise. -/
theorem mem_ker_restrictComp_iff_forall_smul_compRootFiber (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hq0 : q.natDegree ≠ 0 := Nat.ne_of_gt hq) (σ : (p.comp q).Gal) :
    σ ∈ (restrictComp p q hq0).ker ↔
      ∀ β : p.rootSet (p.comp q).SplittingField,
        σ • compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β =
          compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β :=
  (mem_ker_restrictComp_iff_forall_rootSet hq0 σ).trans
    (forall_rootSet_eq_iff_forall_smul_compRootFiber hp hq σ)

/-- Three-way equivalence characterizing `σ ∈ (restrictComp p q hq0).ker` for `p ≠ 0` and
`1 ≤ q.natDegree`: (1) `σ ∈ (restrictComp p q hq0).ker`; (2) `σ` fixes every root in
`p.rootSet L`; (3) `σ` stabilizes every fiber `compRootFiber hp β` setwise. -/
theorem mem_ker_restrictComp_tfae (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hq0 : q.natDegree ≠ 0 := Nat.ne_of_gt hq) (σ : (p.comp q).Gal) :
    List.TFAE
      [σ ∈ (restrictComp p q hq0).ker,
       ∀ β : p.rootSet (p.comp q).SplittingField, σ (β : (p.comp q).SplittingField) = β,
       ∀ β : p.rootSet (p.comp q).SplittingField,
         σ • compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β =
           compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β] := by
  tfae_have 1 ↔ 2 := mem_ker_restrictComp_iff_forall_rootSet hq0 σ
  tfae_have 2 ↔ 3 := forall_rootSet_eq_iff_forall_smul_compRootFiber hp hq σ
  tfae_finish

/-- Every element of `(restrictComp p q hq0).ker` maps each composite root fiber into itself. -/
theorem smul_mem_compRootFiber_of_mem_ker (hp : p ≠ 0) (hq0 : q.natDegree ≠ 0)
    {σ : (p.comp q).Gal} (hσ : σ ∈ (restrictComp p q hq0).ker)
    {β : p.rootSet (p.comp q).SplittingField}
    {α : (p.comp q).rootSet (p.comp q).SplittingField}
    (hα : α ∈ compRootFiber hp β) : σ • α ∈ compRootFiber hp β := by
  let _ : Fact ((p.map (algebraMap F (p.comp q).SplittingField)).Splits) :=
    ⟨splits_in_splittingField_of_comp p q hq0⟩
  rw [mem_compRootFiber_iff, compRootProj_smul_eq_restrictComp_smul hp hq0,
    MonoidHom.mem_ker.mp hσ, one_smul]
  exact (mem_compRootFiber_iff hp β α).mp hα

/-- Fiberwise restriction group homomorphism embedding `(restrictComp p q hq0).ker` into the
product of fiber symmetric groups `∀ β : p.rootSet L, Equiv.Perm (compRootFiber hp β)`. -/
noncomputable def compKerToPiPerm (hp : p ≠ 0) (hq0 : q.natDegree ≠ 0) :
    (restrictComp p q hq0).ker →*
      ∀ β : p.rootSet (p.comp q).SplittingField,
        Equiv.Perm (compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β) where
  toFun σ β :=
    { toFun := fun α ↦ ⟨σ.val • α.val, smul_mem_compRootFiber_of_mem_ker hp hq0 σ.property
        α.property⟩
      invFun := fun α ↦ ⟨σ.val⁻¹ • α.val, smul_mem_compRootFiber_of_mem_ker hp hq0
        ((restrictComp p q hq0).ker.inv_mem σ.property) α.property⟩
      left_inv := fun α ↦ Subtype.ext (inv_smul_smul σ.val α.val)
      right_inv := fun α ↦ Subtype.ext (smul_inv_smul σ.val α.val) }
  map_one' := by
    funext β; exact Equiv.ext fun α ↦ Subtype.ext (one_smul (p.comp q).Gal α.val)
  map_mul' σ τ := by
    funext β; exact Equiv.ext fun α ↦ Subtype.ext (mul_smul σ.val τ.val α.val)

/-- Definitional unfolding of `Polynomial.Gal.compKerToPiPerm`. -/
theorem compKerToPiPerm_def (hp : p ≠ 0) (hq0 : q.natDegree ≠ 0)
    (σ : (restrictComp p q hq0).ker) (β : p.rootSet (p.comp q).SplittingField) :
    compKerToPiPerm hp hq0 σ β =
      { toFun := fun α ↦ ⟨σ.val • α.val, smul_mem_compRootFiber_of_mem_ker hp hq0 σ.property
          α.property⟩
        invFun := fun α ↦ ⟨σ.val⁻¹ • α.val, smul_mem_compRootFiber_of_mem_ker hp hq0
          ((restrictComp p q hq0).ker.inv_mem σ.property) α.property⟩
        left_inv := fun α ↦ Subtype.ext (inv_smul_smul σ.val α.val)
        right_inv := fun α ↦ Subtype.ext (smul_inv_smul σ.val α.val) } :=
  (rfl)

/-- Ambient root coercion of `Polynomial.Gal.compKerToPiPerm`. -/
@[simp, grind =]
theorem coe_compKerToPiPerm_apply (hp : p ≠ 0) (hq0 : q.natDegree ≠ 0)
    (σ : (restrictComp p q hq0).ker) (β : p.rootSet (p.comp q).SplittingField)
    (α : compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β) :
    ((compKerToPiPerm hp hq0 σ β α :
      compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β) :
      (p.comp q).rootSet (p.comp q).SplittingField) = σ.val • α.val := by
  rw [compKerToPiPerm_def]; simp only [Equiv.coe_fn_mk]

/-- Ambient root coercion of `(Polynomial.Gal.compKerToPiPerm ...).symm`. -/
@[simp, grind =]
theorem coe_compKerToPiPerm_symm_apply (hp : p ≠ 0) (hq0 : q.natDegree ≠ 0)
    (σ : (restrictComp p q hq0).ker) (β : p.rootSet (p.comp q).SplittingField)
    (α : compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β) :
    (((compKerToPiPerm hp hq0 σ β).symm α :
      compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β) :
      (p.comp q).rootSet (p.comp q).SplittingField) = σ.val⁻¹ • α.val := by
  rw [compKerToPiPerm_def]; simp only [Equiv.coe_fn_symm_mk]

/-- The fiberwise restriction homomorphism `Polynomial.Gal.compKerToPiPerm` is injective. -/
theorem compKerToPiPerm_injective (hp : p ≠ 0) (hq0 : q.natDegree ≠ 0) :
    Function.Injective (compKerToPiPerm hp hq0) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  refine Subtype.ext (Gal.ext (p.comp q) fun x hx ↦ ?_)
  let α : (p.comp q).rootSet (p.comp q).SplittingField := ⟨x, hx⟩
  let β := compRootProj hp α
  have hmem : α ∈ compRootFiber hp β := (mem_compRootFiber_iff hp β α).mpr rfl
  have hβ := congrArg (fun f ↦ (((f β ⟨α, hmem⟩ : compRootFiber hp β) :
    (p.comp q).rootSet (p.comp q).SplittingField) : (p.comp q).SplittingField)) hσ
  simp only [coe_compKerToPiPerm_apply, coe_smul, Pi.one_apply, Equiv.Perm.coe_one, id_eq] at hβ
  exact hβ

/-- When `p ≠ 0`, `1 ≤ q.natDegree`, and `p.comp q` is separable over `F`, the cardinality of
`(restrictComp p q hq0).ker` divides `(q.natDegree.factorial) ^ p.natDegree`. -/
theorem natCard_ker_restrictComp_dvd (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hsep : (p.comp q).Separable) (hq0 : q.natDegree ≠ 0 := Nat.ne_of_gt hq) :
    Nat.card (restrictComp p q hq0).ker ∣ (q.natDegree.factorial) ^ p.natDegree := by
  have hp_sep : p.Separable := hsep.of_comp_left hq
  have hp_split : (p.map (algebraMap F (p.comp q).SplittingField)).Splits :=
    splits_in_splittingField_of_comp p q hq0
  have hcard_p : Fintype.card (p.rootSet (p.comp q).SplittingField) = p.natDegree :=
    card_rootSet_eq_natDegree hp_sep hp_split
  have hdvd : Nat.card (restrictComp p q hq0).ker ∣
      Nat.card (∀ β : p.rootSet (p.comp q).SplittingField,
        Equiv.Perm (compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β)) := by
    rw [Nat.card_congr (MonoidHom.ofInjective (compKerToPiPerm_injective hp hq0)).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  refine hdvd.trans ?_
  rw [Nat.card_pi]
  have hprod : (∏ β : p.rootSet (p.comp q).SplittingField,
      Nat.card (Equiv.Perm (compRootFiber (q := q) (E := (p.comp q).SplittingField) hp β))) =
      (q.natDegree.factorial) ^ p.natDegree := by
    trans (∏ _β : p.rootSet (p.comp q).SplittingField, q.natDegree.factorial)
    · refine Finset.prod_congr rfl fun β _ ↦ ?_
      rw [Nat.card_perm, natCard_compRootFiber hp hq (SplittingField.splits (p.comp q)) hsep β]
    · rw [Finset.prod_const, Finset.card_univ, hcard_p]
  rw [hprod]

/-- When `p ≠ 0`, `1 ≤ q.natDegree`, and `p.comp q` is separable over `F`, the cardinality of
`(p.comp q).Gal` divides `(q.natDegree.factorial) ^ p.natDegree * Nat.card p.Gal`. -/
theorem natCard_gal_comp_dvd (hp : p ≠ 0) (hq : 1 ≤ q.natDegree)
    (hsep : (p.comp q).Separable) (hq0 : q.natDegree ≠ 0 := Nat.ne_of_gt hq) :
    Nat.card (p.comp q).Gal ∣ (q.natDegree.factorial) ^ p.natDegree * Nat.card p.Gal := by
  have hquot : Nat.card ((p.comp q).Gal ⧸ (restrictComp p q hq0).ker) = Nat.card p.Gal :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (restrictComp p q hq0)
      (restrictComp_surjective p q hq0)).toEquiv
  have hmul : Nat.card (p.comp q).Gal =
      Nat.card (restrictComp p q hq0).ker * Nat.card p.Gal := by
    rw [← hquot, mul_comm, Subgroup.card_eq_card_quotient_mul_card_subgroup]
  rw [hmul]
  exact mul_dvd_mul_right (natCard_ker_restrictComp_dvd hp hq hsep hq0) _

/-- If `p.comp q` is separable over `F` with `2 ≤ p.natDegree` and `2 ≤ q.natDegree`, then the
action of `(p.comp q).Gal` on `(p.comp q).rootSet (p.comp q).SplittingField` is not primitive. -/
theorem not_isPreprimitive_comp (hsep : (p.comp q).Separable) (hpdeg : 2 ≤ p.natDegree)
    (hqdeg : 2 ≤ q.natDegree) :
    ¬ IsPreprimitive (p.comp q).Gal ((p.comp q).rootSet (p.comp q).SplittingField) := by
  intro hprim
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hq1 : 1 ≤ q.natDegree := by omega
  have hq0 : q.natDegree ≠ 0 := by omega
  have hp_sep : p.Separable := hsep.of_comp_left hq1
  have hp_split : (p.map (algebraMap F (p.comp q).SplittingField)).Splits :=
    splits_in_splittingField_of_comp p q hq0
  have hcard_p : Fintype.card (p.rootSet (p.comp q).SplittingField) = p.natDegree :=
    card_rootSet_eq_natDegree hp_sep hp_split
  have hnt_p : Nontrivial (p.rootSet (p.comp q).SplittingField) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨β₁, β₂, hβ12⟩ := exists_pair_ne (p.rootSet (p.comp q).SplittingField)
  let B := compRootFiber (q := q) (E := (p.comp q).SplittingField) hp0 β₁
  have hB : IsBlock (p.comp q).Gal B := isBlock_compRootFiber hp0 hq1 β₁
  rcases hprim.isTrivialBlock_of_isBlock hB with hsub | huniv
  · have hncard : B.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hsub
    rw [ncard_compRootFiber hp0 hq1 (SplittingField.splits (p.comp q)) hsep β₁] at hncard
    omega
  · obtain ⟨α₂, hα₂⟩ := nonempty_compRootFiber_of_splits_map_comp hp0 hq1
      (SplittingField.splits (p.comp q)) β₂
    have hα₂B : α₂ ∈ B := by rw [huniv]; trivial
    exact hβ12 (((mem_compRootFiber_iff hp0 β₁ α₂).mp hα₂B).symm.trans
      ((mem_compRootFiber_iff hp0 β₂ α₂).mp hα₂))

end Gal

/-- Every separable polynomial `f : F[X]` whose Galois group `f.Gal` acts primitively on
`f.rootSet f.SplittingField` is functionally indecomposable (`Polynomial.IsIndecomposable`), in
particular whenever `1 ≤ f.natDegree` (and automatically when `f.natDegree = 0`). -/
theorem IsIndecomposable.of_isPreprimitive_gal {f : F[X]}
    (hsep : f.Separable) (hprim : IsPreprimitive f.Gal (f.rootSet f.SplittingField)) :
    f.IsIndecomposable := by
  rintro ⟨p, q, hpdeg, hqdeg, rfl⟩
  exact Gal.not_isPreprimitive_comp hsep hpdeg hqdeg hprim

/-! ### Concrete rational quartic witnesses over `ℚ` -/

/-- Over `ℚ`, `X ^ 4 - 2` is separable. -/
theorem separable_X_pow_four_sub_two : (X ^ 4 - 2 : ℚ[X]).Separable :=
  TauCeti.irreducible_X_pow_four_sub_two.separable

/-- Over `ℚ`, `X ^ 4 - 2 = (X ^ 2 - 2) ∘ X ^ 2` is functionally decomposable. -/
theorem isDecomposable_X_pow_four_sub_two : (X ^ 4 - 2 : ℚ[X]).IsDecomposable :=
  ⟨X ^ 2 - 2, X ^ 2, by rw [show (X ^ 2 - 2 : ℚ[X]).natDegree = 2 by compute_degree!],
    by rw [show (X ^ 2 : ℚ[X]).natDegree = 2 by compute_degree!],
    by simp [sub_comp, pow_comp, ← pow_mul]⟩

/-- Over `ℚ`, the Galois group of `X ^ 4 - 2` (dihedral of order `8`, label `4T3`) does not act
primitively on its root set. -/
theorem not_isPreprimitive_gal_X_pow_four_sub_two :
    ¬ IsPreprimitive (X ^ 4 - 2 : ℚ[X]).Gal
      ((X ^ 4 - 2 : ℚ[X]).rootSet (X ^ 4 - 2 : ℚ[X]).SplittingField) := by
  rw [TauCeti.hasGaloisLabel_X_pow_four_sub_two.isPreprimitive_gal_iff_ne_four_or_three_le
    (by decide)]
  decide

/-- Over `ℚ`, `X ^ 4 + X + 1` is separable. -/
theorem separable_X_pow_four_add_X_add_one : (X ^ 4 + X + 1 : ℚ[X]).Separable :=
  TauCeti.irreducible_X_pow_four_add_X_add_one.separable

/-- Over `ℚ`, the Galois group of `X ^ 4 + X + 1` (symmetric group `S₄` of order `24`, label
`4T5`) acts primitively on its root set. -/
theorem isPreprimitive_gal_X_pow_four_add_X_add_one :
    IsPreprimitive (X ^ 4 + X + 1 : ℚ[X]).Gal
      ((X ^ 4 + X + 1 : ℚ[X]).rootSet (X ^ 4 + X + 1 : ℚ[X]).SplittingField) := by
  rw [TauCeti.hasGaloisLabel_X_pow_four_add_X_add_one.isPreprimitive_gal_iff_ne_four_or_three_le
    (by decide)]
  decide

/-- Over `ℚ`, `X ^ 4 + X + 1` is functionally indecomposable. -/
theorem isIndecomposable_X_pow_four_add_X_add_one :
    (X ^ 4 + X + 1 : ℚ[X]).IsIndecomposable :=
  IsIndecomposable.of_isPreprimitive_gal separable_X_pow_four_add_X_add_one
    isPreprimitive_gal_X_pow_four_add_X_add_one

end SplittingFieldComp

/-! ### 4. Intermediate-field root blocks and wreath embeddings -/

section IntermediateFieldWreath

variable {F : Type*} [Field F] {f : F[X]}

/-- The intermediate-field root block `B_{f, x}(K)` attached to a root `x` of `f` in
`f.SplittingField` and an intermediate field `K` of `f.SplittingField / F`, consisting of the
roots of `f` in `f.SplittingField` annihilated by `minpoly K (x : f.SplittingField)`. -/
noncomputable def intermediateFieldRootBlock (f : F[X]) (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) : Set (f.rootSet f.SplittingField) :=
  Subtype.val ⁻¹' (minpoly K (x : f.SplittingField)).rootSet f.SplittingField

/-- Definitional unfolding of `Polynomial.intermediateFieldRootBlock`. -/
theorem intermediateFieldRootBlock_def (f : F[X]) (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) :
    intermediateFieldRootBlock f x K =
      Subtype.val ⁻¹' (minpoly K (x : f.SplittingField)).rootSet f.SplittingField :=
  (rfl)

/-- Membership in `Polynomial.intermediateFieldRootBlock` via `minpoly K x` root sets. -/
@[simp, grind =]
theorem mem_intermediateFieldRootBlock_iff (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) (α : f.rootSet f.SplittingField) :
    α ∈ intermediateFieldRootBlock f x K ↔
      (α : f.SplittingField) ∈ (minpoly K (x : f.SplittingField)).rootSet f.SplittingField := by
  rw [intermediateFieldRootBlock_def, Set.mem_preimage]

/-- Membership in `Polynomial.intermediateFieldRootBlock` via `aeval` of `minpoly K x`. -/
theorem mem_intermediateFieldRootBlock_iff_aeval (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) (α : f.rootSet f.SplittingField) :
    α ∈ intermediateFieldRootBlock f x K ↔
      aeval (α : f.SplittingField) (minpoly K (x : f.SplittingField)) = 0 := by
  rw [mem_intermediateFieldRootBlock_iff, (minpoly.monic (IsIntegral.of_finite K _)).mem_rootSet]

/-- Set-comprehension presentation of `Polynomial.intermediateFieldRootBlock`. -/
theorem intermediateFieldRootBlock_eq_setOf (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) :
    intermediateFieldRootBlock f x K =
      {α : f.rootSet f.SplittingField |
        aeval (α : f.SplittingField) (minpoly K (x : f.SplittingField)) = 0} :=
  Set.ext (mem_intermediateFieldRootBlock_iff_aeval x K)

/-- The chosen root `x` belongs to `intermediateFieldRootBlock f x K`. -/
theorem mem_intermediateFieldRootBlock_self (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) :
    x ∈ intermediateFieldRootBlock f x K :=
  (mem_intermediateFieldRootBlock_iff_aeval x K x).mpr (minpoly.aeval K _)

/-- The intermediate-field root block `intermediateFieldRootBlock f x K` is nonempty. -/
theorem nonempty_intermediateFieldRootBlock (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) :
    (intermediateFieldRootBlock f x K).Nonempty :=
  ⟨x, mem_intermediateFieldRootBlock_self x K⟩

/-- For irreducible separable `f : F[X]`, `x : f.rootSet f.SplittingField`, and
`K ≤ F⟮(x : f.SplittingField)⟯`, `intermediateFieldRootBlock f x K` is a block of imprimitivity for
`f.Gal` acting on `f.rootSet f.SplittingField`. -/
theorem isBlock_intermediateFieldRootBlock (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    IsBlock f.Gal (intermediateFieldRootBlock f x K) := by
  let Bmem : BlockMem f.Gal x :=
    (TauCeti.rootBlockIntermediateFieldOrderIso hirr hsep x).symm (OrderDual.toDual ⟨K, hK⟩)
  have hB : (Bmem : Set (f.rootSet f.SplittingField)) = intermediateFieldRootBlock f x K := by
    rw [intermediateFieldRootBlock_def]
    exact TauCeti.coe_rootBlockIntermediateFieldOrderIso_symm_apply_eq_preimage_rootSet_minpoly
      hirr hsep x ⟨K, hK⟩
  exact hB ▸ Bmem.property.2

/-- The block-system orbit `O_{f, x}(K) = orbit f.Gal (intermediateFieldRootBlock f x K)` of
translates of `intermediateFieldRootBlock f x K` under `f.Gal`. -/
noncomputable abbrev intermediateFieldBlockOrbit (f : F[X]) (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) : Set (Set (f.rootSet f.SplittingField)) :=
  orbit f.Gal (intermediateFieldRootBlock f x K)

/-- Definitional unfolding of `Polynomial.intermediateFieldBlockOrbit`. -/
theorem intermediateFieldBlockOrbit_def (f : F[X]) (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) :
    intermediateFieldBlockOrbit f x K = orbit f.Gal (intermediateFieldRootBlock f x K) :=
  rfl

/-- Membership in `Polynomial.intermediateFieldBlockOrbit`. -/
theorem mem_intermediateFieldBlockOrbit_iff (x : f.rootSet f.SplittingField)
    (K : IntermediateField F f.SplittingField) (C : Set (f.rootSet f.SplittingField)) :
    C ∈ intermediateFieldBlockOrbit f x K ↔
      ∃ σ : f.Gal, σ • intermediateFieldRootBlock f x K = C :=
  mem_orbit_iff

/-- The intermediate-field wreath homomorphism `f.Gal →* Sym(B_{f,x}(K)) ≀ Sym(O_{f,x}(K))`
associated to an irreducible separable polynomial `f`, a root `x`, and an intermediate field
`K ≤ F⟮(x : f.SplittingField)⟯`. -/
noncomputable def intermediateFieldWreathHom (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    f.Gal →* TauCeti.WreathProduct (Equiv.Perm (intermediateFieldRootBlock f x K))
      (intermediateFieldBlockOrbit f x K) :=
  let _ : IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
    Gal.galActionAux_isPretransitive hirr
  (isBlock_intermediateFieldRootBlock hirr hsep x K hK).toWreathProduct
    (nonempty_intermediateFieldRootBlock x K)

/-- Definitional unfolding of `Polynomial.intermediateFieldWreathHom`. -/
theorem intermediateFieldWreathHom_def (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    intermediateFieldWreathHom hirr hsep x K hK =
      (let _ : IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
         Gal.galActionAux_isPretransitive hirr
       (isBlock_intermediateFieldRootBlock hirr hsep x K hK).toWreathProduct
         (nonempty_intermediateFieldRootBlock x K)) :=
  (rfl)

/-- The cardinality of `intermediateFieldRootBlock f x K` equals the relative degree
`[F(x) : K] = Module.finrank K (IntermediateField.extendScalars hK)`. -/
theorem natCard_intermediateFieldRootBlock (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    Nat.card (intermediateFieldRootBlock f x K) =
      Module.finrank K (IntermediateField.extendScalars hK) := by
  have hx_int : IsIntegral K (x : f.SplittingField) := IsIntegral.of_finite K _
  have hdvd_f : minpoly K (x : f.SplittingField) ∣ f.map (algebraMap F K) := by
    refine minpoly.dvd K _ ?_
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def]
    exact aeval_eq_zero_of_mem_rootSet x.property
  have hsub : (minpoly K (x : f.SplittingField)).rootSet f.SplittingField ⊆
      f.rootSet f.SplittingField := by
    intro z hz
    rw [mem_rootSet_of_ne hirr.ne_zero]
    have hzfK := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd_f (aeval_eq_zero_of_mem_rootSet hz)
    rwa [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def] at hzfK
  have himg : Subtype.val '' intermediateFieldRootBlock f x K =
      (minpoly K (x : f.SplittingField)).rootSet f.SplittingField := by
    rw [intermediateFieldRootBlock_def]
    exact Set.image_preimage_eq_iff.mpr (by simpa using hsub)
  have hsep_min : (minpoly K (x : f.SplittingField)).Separable := hsep.map.of_dvd hdvd_f
  have hnormK : Normal K f.SplittingField := Normal.tower_top_of_normal F K f.SplittingField
  have hsplit_min :
      ((minpoly K (x : f.SplittingField)).map (algebraMap K f.SplittingField)).Splits :=
    Normal.splits hnormK (x : f.SplittingField)
  have hadj : IntermediateField.adjoin K {(x : f.SplittingField)} =
      IntermediateField.extendScalars hK := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.extendScalars_restrictScalars,
      IntermediateField.restrictScalars_adjoin_eq_sup, sup_eq_right.mpr hK]
  rw [Nat.card_congr (Equiv.Set.image Subtype.val _ Subtype.val_injective), himg,
    Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep_min hsplit_min,
    ← IntermediateField.adjoin.finrank hx_int, hadj]

/-- The setwise stabilizer of `intermediateFieldRootBlock f x K` in `f.Gal` coincides with the
fixing subgroup `K.fixingSubgroup`. -/
theorem stabilizer_intermediateFieldRootBlock (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    stabilizer f.Gal (intermediateFieldRootBlock f x K) = K.fixingSubgroup := by
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field hsep
  let Bmem : BlockMem f.Gal x :=
    (TauCeti.rootBlockIntermediateFieldOrderIso hirr hsep x).symm (OrderDual.toDual ⟨K, hK⟩)
  have hB : (Bmem : Set (f.rootSet f.SplittingField)) = intermediateFieldRootBlock f x K := by
    rw [intermediateFieldRootBlock_def]
    exact TauCeti.coe_rootBlockIntermediateFieldOrderIso_symm_apply_eq_preimage_rootSet_minpoly
      hirr hsep x ⟨K, hK⟩
  have hfix : FixedPoints.intermediateField
      (stabilizer f.Gal (intermediateFieldRootBlock f x K)) = K := by
    rw [← hB, ← TauCeti.rootBlockIntermediateFieldOrderIso_apply hirr hsep x Bmem,
      OrderIso.apply_symm_apply, OrderDual.ofDual_toDual]
  have h1 := IsGaloisGroup.fixingSubgroup_fixedPoints (G := f.Gal) (K := F)
    (L := f.SplittingField) (stabilizer f.Gal (intermediateFieldRootBlock f x K))
  rw [hfix] at h1
  exact h1.symm

/-- The block-system orbit `intermediateFieldBlockOrbit f x K` has cardinality
`[K : F] = Module.finrank F K`. -/
theorem natCard_intermediateFieldBlockOrbit (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    Nat.card (intermediateFieldBlockOrbit f x K) = Module.finrank F K := by
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field hsep
  have hcard : Nat.card (intermediateFieldBlockOrbit f x K) =
      (stabilizer f.Gal (intermediateFieldRootBlock f x K)).index := by
    rw [intermediateFieldBlockOrbit_def, Nat.card_congr (orbitEquivQuotientStabilizer f.Gal _),
      Subgroup.index_eq_card]
  have hidx : (stabilizer f.Gal (intermediateFieldRootBlock f x K)).index =
      K.fixingSubgroup.index := by
    have hstab := stabilizer_intermediateFieldRootBlock hirr hsep x K hK
    let e : f.Gal ≃ Gal(f.SplittingField/F) :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    refine Nat.card_congr (Quotient.congr e fun g₁ g₂ ↦ ?_)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hstab]
    exact Iff.rfl
  rw [hcard, hidx]
  exact (IntermediateField.finrank_eq_fixingSubgroup_index (E' := f.SplittingField) K).symm

/-- The intermediate-field wreath homomorphism `Polynomial.intermediateFieldWreathHom` is
injective. -/
theorem intermediateFieldWreathHom_injective (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    Function.Injective (intermediateFieldWreathHom hirr hsep x K hK) := by
  let _ : IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
    Gal.galActionAux_isPretransitive hirr
  rw [intermediateFieldWreathHom_def]
  refine (IsBlock.toWreathProduct_injective_iff _ _).mpr ⟨fun h ↦ ?_⟩
  exact Gal.ext f fun y hy ↦ congrArg Subtype.val (h ⟨y, hy⟩)

/-- The top component of `intermediateFieldWreathHom hirr hsep x K hK σ` is the permutation
action of `σ` on the block system `intermediateFieldBlockOrbit f x K`. -/
@[simp, grind =]
theorem intermediateFieldWreathHom_right (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) (σ : f.Gal) :
    (intermediateFieldWreathHom hirr hsep x K hK σ).right = MulAction.toPerm σ := by
  let _ : IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
    Gal.galActionAux_isPretransitive hirr
  rw [intermediateFieldWreathHom_def]
  exact IsBlock.toWreathProduct_right _ _ σ

/-- Evaluation of the base coordinate of `intermediateFieldWreathHom` along the imprimitivity grid
equivalence `MulAction.IsBlock.imprimitivityEquiv`. -/
theorem intermediateFieldWreathHom_left_apply (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) (σ : f.Gal)
    (C : intermediateFieldBlockOrbit f x K) (b : intermediateFieldRootBlock f x K) :
    let _ : IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
      Gal.galActionAux_isPretransitive hirr
    (intermediateFieldWreathHom hirr hsep x K hK σ).left C b =
      ((isBlock_intermediateFieldRootBlock hirr hsep x K hK).imprimitivityEquiv
        (nonempty_intermediateFieldRootBlock x K)
        (σ • (((isBlock_intermediateFieldRootBlock hirr hsep x K hK).imprimitivityEquiv
          (nonempty_intermediateFieldRootBlock x K)).symm (σ⁻¹ • C, b)))).2 := by
  let _ : IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
    Gal.galActionAux_isPretransitive hirr
  rw [intermediateFieldWreathHom_def]
  exact IsBlock.toWreathProduct_left_apply _ _ σ C b

/-- The preimage under `intermediateFieldWreathHom` of the base subgroup
`SemidirectProduct.inl.range` is the kernel of the permutation action on the block system
`intermediateFieldBlockOrbit f x K`. -/
theorem comap_intermediateFieldWreathHom_range_inl (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    (SemidirectProduct.inl.range).comap (intermediateFieldWreathHom hirr hsep x K hK) =
      (MulAction.toPermHom f.Gal (intermediateFieldBlockOrbit f x K)).ker := by
  let _ : IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
    Gal.galActionAux_isPretransitive hirr
  rw [intermediateFieldWreathHom_def]
  exact IsBlock.comap_toWreathProduct_range_inl _ _

/-- For irreducible `f : F[X]`, `x : f.rootSet f.SplittingField`, and
`K ≤ F⟮(x : f.SplittingField)⟯`, `f.natDegree` factors as
`Module.finrank K (IntermediateField.extendScalars hK) * Module.finrank F K`. -/
theorem natDegree_eq_finrank_mul_finrank_of_le_adjoin (hirr : Irreducible f)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    f.natDegree = Module.finrank K (IntermediateField.extendScalars hK) * Module.finrank F K := by
  have hx_int : IsIntegral F (x : f.SplittingField) := IsIntegral.of_finite F _
  have hmin : (minpoly F (x : f.SplittingField)).natDegree = f.natDegree := by
    rw [← minpoly.eq_of_irreducible hirr (aeval_eq_zero_of_mem_rootSet x.property),
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hirr.ne_zero))]
  rw [← hmin, ← IntermediateField.adjoin.finrank hx_int, mul_comm]
  let _ : Algebra K F⟮(x : f.SplittingField)⟯ := (IntermediateField.inclusion hK).toAlgebra
  have : IsScalarTower F K F⟮(x : f.SplittingField)⟯ := IsScalarTower.of_algebraMap_eq' rfl
  have heq : Module.finrank K F⟮(x : f.SplittingField)⟯ =
      Module.finrank K (IntermediateField.extendScalars hK) := by
    let e : F⟮(x : f.SplittingField)⟯ ≃ₐ[K] IntermediateField.extendScalars hK :=
      { toFun := fun y ↦ ⟨y.val, y.property⟩, invFun := fun y ↦ ⟨y.val, y.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact e.toLinearEquiv.finrank_eq
  rw [← heq, Module.finrank_mul_finrank F K F⟮(x : f.SplittingField)⟯]

/-- For irreducible separable `f : F[X]`, `x : f.rootSet f.SplittingField`, and
`K ≤ F⟮(x : f.SplittingField)⟯`, the Galois group order `Nat.card f.Gal` divides
`(m !) ^ k * k !`, where `m = [F(x) : K]` and `k = [K : F]`. -/
theorem natCard_gal_dvd_factorial_pow_mul_factorial (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet f.SplittingField) (K : IntermediateField F f.SplittingField)
    (hK : K ≤ F⟮(x : f.SplittingField)⟯) :
    Nat.card f.Gal ∣
      (Module.finrank K (IntermediateField.extendScalars hK)).factorial ^ (Module.finrank F K) *
        (Module.finrank F K).factorial := by
  have hdvd : Nat.card f.Gal ∣
      Nat.card (TauCeti.WreathProduct (Equiv.Perm (intermediateFieldRootBlock f x K))
        (intermediateFieldBlockOrbit f x K)) := by
    rw [Nat.card_congr
      (MonoidHom.ofInjective (intermediateFieldWreathHom_injective hirr hsep x K hK)).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  refine hdvd.trans ?_
  rw [TauCeti.WreathProduct.card, Nat.card_perm,
    natCard_intermediateFieldRootBlock hirr hsep x K hK,
    natCard_intermediateFieldBlockOrbit hirr hsep x K hK]

end IntermediateFieldWreath

end Polynomial
