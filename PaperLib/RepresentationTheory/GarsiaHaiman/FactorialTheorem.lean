module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.GarsiaHaiman.Defs
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RepresentationTheory.Equiv
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import PaperLib.RepresentationTheory.Character.Filtration
import PaperLib.RepresentationTheory.GarsiaHaiman.FrobeniusPillar

/-!
# Haiman's $n!$ Theorem and Representation Structure of Garsia–Haiman Modules

This module derives Haiman's $n!$ theorem (`YoungDiagram.garsiaHaimanModule_equiv_leftRegular`) on
the Garsia–Haiman module $\mathcal{H}_\mu = \mathbb{Q}[X, Y] / \mathfrak{I}_\mu$ as a
`@[megatheorem_corollary]` of Haiman's bigraded Frobenius-series theorem
(`PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`) and establishes
both structural results under standard Lean axioms and `@[megatheorem_corollary]` consequences:

1. **Finite-group regular invariants under standard Lean axioms (`Representation`)**:
   - `Representation.finrank_monoidAlgebra` and `Representation.finrank_invariants_leftRegular`
     (building on `Representation.char_leftRegular` and `Representation.char_directSum`).
2. **Semisimplicity, bigraded representation decomposition, base cases ($n \le 1$), and
   representation-level sharpness under standard Lean axioms (`YoungDiagram`)**:
   - Maschke semisimplicity `YoungDiagram.instIsSemisimpleRepresentationGarsiaHaimanRep` and
     `YoungDiagram.instIsSemisimpleRepresentationGarsiaHaimanBidegreeRep`.
   - Bigraded $\mathfrak{S}_{|\mu|}$-representation isomorphism
     `YoungDiagram.directSumGarsiaHaimanBidegreeRepEquiv` and graded character decomposition
     `YoungDiagram.garsiaHaimanRep_character_eq_sum_bidegree`.
   - Base-case proofs of Haiman's regular-representation isomorphism under standard Lean axioms for
     `⊥` (`YoungDiagram.garsiaHaimanModule_equiv_leftRegular_bot`) and for every single-cell Young
     diagram (`YoungDiagram.garsiaHaimanModule_equiv_leftRegular_of_card_eq_one`), together with the
     non-lower-set negative witness
     `YoungDiagram.isEmpty_linearEquiv_biexponentHarmonic_nonLowerSet` refuting isomorphism with
     `ℚ[Equiv.Perm (Fin 2)]` for `![(0, 0), (2, 0)]`.
3. **Haiman's $n!$ theorem and `@[megatheorem_corollary]` suite (`YoungDiagram`)**:
   - `YoungDiagram.garsiaHaimanModule_equiv_leftRegular` (`@[megatheorem_corollary]`; Haiman 2001,
     Theorem 2.1): for every Young diagram `μ`, `μ.garsiaHaimanRep` is isomorphic to the left
     regular representation `Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card))`, proved by
     combining `YoungDiagram.garsiaHaimanRep_character_eq_sum_bidegree`,
     `PaperLib.YoungDiagram.sum_garsiaHaimanBidegreeRep_character_eq_regular`, and character
     determination over `ℚ` (`Representation.nonempty_equiv_of_character_eq`).
   - `@[megatheorem_corollary]` consequences: `YoungDiagram.garsiaHaimanLeftRegularEquiv`,
     `YoungDiagram.finrank_garsiaHaimanModule`, `YoungDiagram.finrank_garsiaHaimanHarmonic`,
     `YoungDiagram.sum_finrank_garsiaHaimanBidegree`, `YoungDiagram.garsiaHaimanRep_character`,
     `YoungDiagram.sum_garsiaHaimanBidegreeRep_character`,
     `YoungDiagram.finrank_invariants_garsiaHaimanRep`,
     `YoungDiagram.garsiaHaimanIntertwiningEquiv`,
     `YoungDiagram.finrank_garsiaHaimanRep_intertwiningMap`, and
     `YoungDiagram.finrank_intertwiningMap_garsiaHaimanRep`.

## Main declarations

- `Representation.finrank_monoidAlgebra`, `Representation.finrank_invariants_leftRegular`
- `YoungDiagram.directSumGarsiaHaimanBidegreeRepEquiv`,
  `YoungDiagram.garsiaHaimanRep_character_eq_sum_bidegree`,
  `YoungDiagram.garsiaHaimanModule_equiv_leftRegular_bot`,
  `YoungDiagram.garsiaHaimanModule_equiv_leftRegular_of_card_eq_one`,
  `YoungDiagram.isEmpty_linearEquiv_biexponentHarmonic_nonLowerSet`
- `YoungDiagram.garsiaHaimanModule_equiv_leftRegular`,
  `YoungDiagram.finrank_garsiaHaimanModule`, `YoungDiagram.finrank_garsiaHaimanHarmonic`,
  `YoungDiagram.garsiaHaimanRep_character`, `YoungDiagram.finrank_intertwiningMap_garsiaHaimanRep`

## References

* Sam Armon, *A proof of the $\frac{n!}{2}$ conjecture for hook shapes*, arXiv:2203.15146 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Representation

/-! ### 1. Regular invariants and intertwining symmetry under standard Lean axioms -/

/-- Canonical `k`-linear equivalence between the group/monoid algebra `MonoidAlgebra k G` of a
finite type `G` and the function space `G → k`. -/
noncomputable def monoidAlgebraEquivFun (k G : Type*) [Semiring k] [Fintype G] :
    MonoidAlgebra k G ≃ₗ[k] (G → k) :=
  (MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k G)

@[simp, grind =] theorem monoidAlgebraEquivFun_apply (k G : Type*) [Semiring k] [Fintype G]
    (x : MonoidAlgebra k G) (g : G) : monoidAlgebraEquivFun k G x g = x.coeff g := by rfl

/-- Dimension of `MonoidAlgebra k G` over a division ring `k` equals `Fintype.card G`. -/
theorem finrank_monoidAlgebra (k G : Type*) [DivisionRing k] [Fintype G] :
    Module.finrank k (MonoidAlgebra k G) = Fintype.card G :=
  (monoidAlgebraEquivFun k G).finrank_eq.trans (Module.finrank_fintype_fun_eq_card k)

/-- Over `ℚ`, the invariant subspace of `Representation.leftRegular ℚ G` for any finite group `G`
has dimension `1`. -/
theorem finrank_invariants_leftRegular (G : Type*) [Group G] [Finite G] :
    Module.finrank ℚ (leftRegular ℚ G).invariants = 1 := by
  classical
  cases nonempty_fintype G
  have hcard_ne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  let _ : Invertible (Nat.card G : ℚ) := invertibleOfNonzero hcard_ne
  have hsum := card_inv_mul_sum_char_eq_finrank (leftRegular ℚ G)
  simp_rw [Representation.char_leftRegular] at hsum
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (1 : G)),
    inv_mul_cancel₀ hcard_ne] at hsum
  exact Nat.cast_injective (R := ℚ) hsum.symm

end Representation

namespace YoungDiagram

/-! ### 2. Semisimplicity, bigraded decomposition, and base/sharpness witnesses -/

/-- By Maschke's theorem over `ℚ`, every Garsia–Haiman representation `μ.garsiaHaimanRep` is
semisimple. -/
instance instIsSemisimpleRepresentationGarsiaHaimanRep (μ : YoungDiagram) :
    Representation.IsSemisimpleRepresentation μ.garsiaHaimanRep := by
  have : NeZero (Nat.card (Equiv.Perm (Fin μ.card)) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := Equiv.Perm (Fin μ.card))).ne'⟩
  infer_instance

/-- By Maschke's theorem over `ℚ`, each bigraded piece `μ.garsiaHaimanBidegreeRep i j` is a
semisimple representation of `Equiv.Perm (Fin μ.card)`. -/
instance instIsSemisimpleRepresentationGarsiaHaimanBidegreeRep (μ : YoungDiagram) (i j : ℕ) :
    Representation.IsSemisimpleRepresentation (μ.garsiaHaimanBidegreeRep i j) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin μ.card)) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := Equiv.Perm (Fin μ.card))).ne'⟩
  infer_instance

/-- Explicit `Equiv.Perm (Fin μ.card)`-equivariant linear isomorphism between the finite direct sum
of `μ.garsiaHaimanBidegreeRep p.1.val p.2.val` over `0 ≤ i ≤ b(μ)`, `0 ≤ j ≤ b(μ')` and
`μ.garsiaHaimanRep`. -/
noncomputable def directSumGarsiaHaimanBidegreeRepEquiv (μ : YoungDiagram) :
    (Representation.directSum
      (fun p : Fin (μ.garsiaHaimanBidegX + 1) × Fin (μ.garsiaHaimanBidegY + 1) ↦
        μ.garsiaHaimanBidegreeRep p.1.val p.2.val)).Equiv μ.garsiaHaimanRep :=
  let M : Fin (μ.garsiaHaimanBidegX + 1) × Fin (μ.garsiaHaimanBidegY + 1) → Type :=
    fun p ↦ μ.garsiaHaimanBidegree p.1.val p.2.val
  Representation.Equiv.mk
    (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap
        (fun p : Fin (μ.garsiaHaimanBidegX + 1) × Fin (μ.garsiaHaimanBidegY + 1) ↦
          μ.garsiaHaimanBidegree p.1.val p.2.val))
      μ.isInternal_garsiaHaimanBidegree_fin)
    fun σ ↦ by
      refine DirectSum.linearMap_ext ℚ fun p ↦ LinearMap.ext fun x ↦ ?_
      change DirectSum.coeLinearMap _
          (DirectSum.lmap (fun q ↦ μ.garsiaHaimanBidegreeRep q.1.val q.2.val σ)
            (DirectSum.lof ℚ _ M p x)) =
        μ.garsiaHaimanRep σ (DirectSum.coeLinearMap _ (DirectSum.lof ℚ _ M p x))
      simp [M, DirectSum.lof_eq_of]

/-- Graded character decomposition of `μ.garsiaHaimanRep` as the sum of the characters of its
bidegree subrepresentations `μ.garsiaHaimanBidegreeRep i j` over `0 ≤ i ≤ b(μ)` and
`0 ≤ j ≤ b(μ')`. -/
theorem garsiaHaimanRep_character_eq_sum_bidegree (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) :
    μ.garsiaHaimanRep.character σ =
      ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
        ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
          (μ.garsiaHaimanBidegreeRep i j).character σ := by
  classical
  rw [← Representation.char_iso μ.directSumGarsiaHaimanBidegreeRepEquiv,
    Representation.char_directSum, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ y : Fin (μ.garsiaHaimanBidegY + 1),
    (μ.garsiaHaimanBidegreeRep i y.val).character σ)]
  exact Finset.sum_congr rfl fun i _ ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ (μ.garsiaHaimanBidegreeRep i j).character σ) _

private lemma nonempty_equiv_leftRegular_of_subsingleton_of_finrank_eq_one {μ : YoungDiagram}
    (hsub : Subsingleton (Equiv.Perm (Fin μ.card)))
    (hfin : Module.finrank ℚ μ.GarsiaHaimanModule = 1) :
    Nonempty (μ.garsiaHaimanRep.Equiv
      (Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card)))) := by
  have hcard : Fintype.card (Equiv.Perm (Fin μ.card)) = 1 :=
    @Fintype.card_unique (Equiv.Perm (Fin μ.card))
      ⟨⟨1⟩, fun g ↦ hsub.elim g 1⟩ _
  have hreg : Module.finrank ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card))) = 1 := by
    rw [Representation.finrank_monoidAlgebra, hcard]
  let e : μ.GarsiaHaimanModule ≃ₗ[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card)) :=
    LinearEquiv.ofFinrankEq _ _ (hfin.trans hreg.symm)
  exact ⟨Representation.Equiv.mk e fun g ↦ by
    rw [hsub.elim g 1, map_one, map_one]
    ext x; rfl⟩

/-- Base case $n = 0$ under standard Lean axioms: for the empty Young diagram `⊥`,
`(⊥ : YoungDiagram).garsiaHaimanRep` is isomorphic to the left regular representation of
`Equiv.Perm (Fin (⊥ : YoungDiagram).card)`. -/
theorem garsiaHaimanModule_equiv_leftRegular_bot :
    Nonempty ((⊥ : YoungDiagram).garsiaHaimanRep.Equiv
      (Representation.leftRegular ℚ (Equiv.Perm (Fin (⊥ : YoungDiagram).card)))) := by
  have h0 : (⊥ : YoungDiagram).card = 0 := rfl
  have hsub : Subsingleton (Equiv.Perm (Fin (⊥ : YoungDiagram).card)) :=
    ⟨fun σ τ ↦ Equiv.ext fun i ↦ Fin.elim0 (h0 ▸ i)⟩
  exact nonempty_equiv_leftRegular_of_subsingleton_of_finrank_eq_one hsub
    finrank_garsiaHaimanModule_bot

/-- Base case $n = 1$ under standard Lean axioms: for every Young diagram `μ` with
`μ.card = 1`, `μ.garsiaHaimanRep` is isomorphic to the left regular representation of
`Equiv.Perm (Fin μ.card)`. -/
theorem garsiaHaimanModule_equiv_leftRegular_of_card_eq_one {μ : YoungDiagram} (h : μ.card = 1) :
    Nonempty (μ.garsiaHaimanRep.Equiv
      (Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card)))) := by
  have : Subsingleton (Fin μ.card) := by rw [h]; infer_instance
  exact nonempty_equiv_leftRegular_of_subsingleton_of_finrank_eq_one inferInstance
    (finrank_garsiaHaimanModule_of_card_eq_one h)

/-- Representation-level sharpness of the Young-diagram lower-set hypothesis: for the $2$-element
non-lower-set biexponent configuration `![(0, 0), (2, 0)]`, there is no `ℚ`-linear equivalence
between `MvPolynomial.biexponentHarmonic ![(0, 0), (2, 0)]` and the regular algebra
`MonoidAlgebra ℚ (Equiv.Perm (Fin 2))`. -/
theorem isEmpty_linearEquiv_biexponentHarmonic_nonLowerSet :
    IsEmpty (MvPolynomial.biexponentHarmonic ![(0, 0), (2, 0)] ≃ₗ[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 2))) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 := finrank_biexponentHarmonic_nonLowerSet_ne_factorial.2.2.1
  have h2 := e.finrank_eq
  rw [h1, Representation.finrank_monoidAlgebra, Fintype.card_perm, Fintype.card_fin] at h2
  exact absurd h2 (by decide)

/-! ### 3. Haiman's $n!$ theorem and `@[megatheorem_corollary]` suite -/

/-- **Haiman's $n!$ theorem** (Mark Haiman, *Hilbert schemes, polygraphs and the Macdonald
positivity conjecture*, J. Amer. Math. Soc. **14** (2001), no. 4, 941–1006, Theorem 2.1):
for every Young diagram `μ`, the Garsia–Haiman module `μ.GarsiaHaimanModule` carrying the diagonal
$\mathfrak{S}_{|\mu|}$-action `μ.garsiaHaimanRep` is isomorphic as a `ℚ`-linear representation of
`Equiv.Perm (Fin μ.card)` to the left regular representation
`Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card))`. -/
@[megatheorem_corollary]
theorem garsiaHaimanModule_equiv_leftRegular (μ : YoungDiagram) :
    Nonempty (μ.garsiaHaimanRep.Equiv
      (Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card)))) := by
  classical
  refine Representation.nonempty_equiv_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [μ.garsiaHaimanRep_character_eq_sum_bidegree,
    PaperLib.YoungDiagram.sum_garsiaHaimanBidegreeRep_character_eq_regular,
    Representation.char_leftRegular, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Chosen `Equiv.Perm (Fin μ.card)`-representation equivalence from `μ.garsiaHaimanRep` to the
left regular representation `Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card))`. -/
@[megatheorem_corollary]
noncomputable def garsiaHaimanLeftRegularEquiv (μ : YoungDiagram) :
    μ.garsiaHaimanRep.Equiv (Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card))) :=
  Classical.choice (garsiaHaimanModule_equiv_leftRegular μ)

/-- **Dimension form of Haiman's $n!$ theorem**: for every Young diagram `μ`,
`Module.finrank ℚ μ.GarsiaHaimanModule = μ.card.factorial`. -/
@[megatheorem_corollary]
theorem finrank_garsiaHaimanModule (μ : YoungDiagram) :
    Module.finrank ℚ μ.GarsiaHaimanModule = μ.card.factorial := by
  rw [μ.garsiaHaimanLeftRegularEquiv.toLinearEquiv.finrank_eq,
    Representation.finrank_monoidAlgebra, Fintype.card_perm, Fintype.card_fin]

/-- **Harmonic form of Haiman's $n!$ theorem**: for every Young diagram `μ`, the harmonic
derivative space `μ.garsiaHaimanHarmonic` has `ℚ`-dimension `μ.card.factorial`. -/
@[megatheorem_corollary]
theorem finrank_garsiaHaimanHarmonic (μ : YoungDiagram) :
    Module.finrank ℚ μ.garsiaHaimanHarmonic = μ.card.factorial := by
  rw [← μ.finrank_garsiaHaimanModule_eq_finrank_harmonic, μ.finrank_garsiaHaimanModule]

/-- Sum of the `ℚ`-dimensions of the bigraded pieces `μ.garsiaHaimanBidegree i j` over
`0 ≤ i ≤ μ.garsiaHaimanBidegX` and `0 ≤ j ≤ μ.garsiaHaimanBidegY` equals `μ.card.factorial`. -/
@[megatheorem_corollary]
theorem sum_finrank_garsiaHaimanBidegree (μ : YoungDiagram) :
    (∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
      ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
        Module.finrank ℚ (μ.garsiaHaimanBidegree i j)) = μ.card.factorial := by
  rw [← μ.finrank_garsiaHaimanModule_eq_sum_bidegree, μ.finrank_garsiaHaimanModule]

/-- Character of `μ.garsiaHaimanRep`: `(μ.card.factorial : ℚ)` at `σ = 1` and `0` at every non-unit
permutation `σ ≠ 1`. -/
@[megatheorem_corollary]
theorem garsiaHaimanRep_character (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card)) :
    μ.garsiaHaimanRep.character σ = if σ = 1 then (μ.card.factorial : ℚ) else 0 := by
  classical
  rw [Representation.char_iso μ.garsiaHaimanLeftRegularEquiv, Representation.char_leftRegular,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Sum of the characters of the bigraded subrepresentations `μ.garsiaHaimanBidegreeRep i j`
equals `(μ.card.factorial : ℚ)` at `σ = 1` and `0` for `σ ≠ 1`. -/
@[megatheorem_corollary]
theorem sum_garsiaHaimanBidegreeRep_character (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) :
    (∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
      ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
        (μ.garsiaHaimanBidegreeRep i j).character σ) =
      if σ = 1 then (μ.card.factorial : ℚ) else 0 := by
  rw [← μ.garsiaHaimanRep_character_eq_sum_bidegree, μ.garsiaHaimanRep_character]

/-- The diagonal $\mathfrak{S}_{|\mu|}$-invariant subspace of `μ.GarsiaHaimanModule` has dimension
`1`. -/
@[megatheorem_corollary]
theorem finrank_invariants_garsiaHaimanRep (μ : YoungDiagram) :
    Module.finrank ℚ μ.garsiaHaimanRep.invariants = 1 := by
  classical
  have hcard_ne : (Nat.card (Equiv.Perm (Fin μ.card)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := Equiv.Perm (Fin μ.card))).ne'
  let _ : Invertible (Nat.card (Equiv.Perm (Fin μ.card)) : ℚ) := invertibleOfNonzero hcard_ne
  have h1 := Representation.card_inv_mul_sum_char_eq_finrank μ.garsiaHaimanRep
  have h2 := Representation.card_inv_mul_sum_char_eq_finrank
    (Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card)))
  rw [Representation.char_iso μ.garsiaHaimanLeftRegularEquiv] at h1
  rw [Representation.finrank_invariants_leftRegular] at h2
  exact Nat.cast_injective (R := ℚ) (h1.symm.trans h2)

/-- Linear equivalence `IntertwiningMap μ.garsiaHaimanRep ρ ≃ₗ[ℚ] W` for any
`Equiv.Perm (Fin μ.card)`-representation `ρ` on a `ℚ`-vector space `W`. -/
@[megatheorem_corollary]
noncomputable def garsiaHaimanIntertwiningEquiv (μ : YoungDiagram) {W : Type*} [AddCommGroup W]
    [Module ℚ W] (ρ : Representation ℚ (Equiv.Perm (Fin μ.card)) W) :
    Representation.IntertwiningMap μ.garsiaHaimanRep ρ ≃ₗ[ℚ] W :=
  let φ := μ.garsiaHaimanLeftRegularEquiv
  let eCongr : Representation.IntertwiningMap μ.garsiaHaimanRep ρ ≃ₗ[ℚ]
      Representation.IntertwiningMap
        (Representation.leftRegular ℚ (Equiv.Perm (Fin μ.card))) ρ :=
    { toFun := fun f ↦ f.comp φ.symm.toIntertwiningMap
      invFun := fun g ↦ g.comp φ.toIntertwiningMap
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }
  eCongr.trans (Representation.leftRegularMapEquiv ρ)

/-- Dimension of `IntertwiningMap μ.garsiaHaimanRep ρ` equals `Module.finrank ℚ W` for every
`Equiv.Perm (Fin μ.card)`-representation `ρ` on `W`. -/
@[megatheorem_corollary]
theorem finrank_garsiaHaimanRep_intertwiningMap (μ : YoungDiagram) {W : Type*} [AddCommGroup W]
    [Module ℚ W] (ρ : Representation ℚ (Equiv.Perm (Fin μ.card)) W) :
    Module.finrank ℚ (Representation.IntertwiningMap μ.garsiaHaimanRep ρ) =
      Module.finrank ℚ W :=
  (μ.garsiaHaimanIntertwiningEquiv ρ).finrank_eq

/-- Multiplicity / intertwining-space dimension formula: for every finite-dimensional
`Equiv.Perm (Fin μ.card)`-representation `ρ` on `W` (and in particular every irreducible symmetric
group representation over `ℚ`, where `End_{S_n}(W) ≅ ℚ`), the space of equivariant maps
`IntertwiningMap ρ μ.garsiaHaimanRep` has `ℚ`-dimension `Module.finrank ℚ W`. -/
@[megatheorem_corollary]
theorem finrank_intertwiningMap_garsiaHaimanRep (μ : YoungDiagram) {W : Type*} [AddCommGroup W]
    [Module ℚ W] [FiniteDimensional ℚ W]
    (ρ : Representation ℚ (Equiv.Perm (Fin μ.card)) W) :
    Module.finrank ℚ (Representation.IntertwiningMap ρ μ.garsiaHaimanRep) =
      Module.finrank ℚ W := by
  have : NeZero (Nat.card (Equiv.Perm (Fin μ.card)) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := Equiv.Perm (Fin μ.card))).ne'⟩
  rw [Representation.finrank_intertwiningMap_comm, μ.finrank_garsiaHaimanRep_intertwiningMap]

end YoungDiagram
