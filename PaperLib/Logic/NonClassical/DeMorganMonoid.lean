module

public import PaperLib.Logic.NonClassical.ResiduatedLattice

/-!
# De Morgan Monoids, Belnap's Eight-Element Matrix, and Brady's Depth-Graded Matrices

This module develops the algebraic and matrix semantics of Anderson–Belnap relevant logic
$\mathbf{R}$ and Brady's depth-relevant logic $\mathbf{DR}$, building on commutative residuated
lattices (`CommResiduatedLattice`):

1. **De Morgan monoids (`DeMorganMonoid`)**: bounded distributive commutative residuated lattices
   equipped with an order-reversing involution `dneg` satisfying `x ⇨ y = dneg (x * dneg y)`,
   square-increasingness `x ≤ x * x`, and relative excluded middle `1 ≤ x ⊔ dneg x`, together with
   involution duality, the universal algebraic laws of $\mathbf{R}$, and preservation of
   `{x | 1 ≤ x}` under basic and (for prime cones) disjunctive rules.
2. **Belnap's eight-element matrix $M_0$ (`BelnapM0`)**: Boolean-triple realization of Belnap's
   De Morgan monoid $\{-3, -2, -1, -0, +0, +1, +2, +3\}$, prime designated cone `{x | x.b2 = true}`,
   closed two-element subalgebras `BelnapM0.subalgZero = {-0, +0}` and
   `BelnapM0.subalgOne = {-1, +1}`, and Belnap's variable-sharing separation `¬ x ≤ y` for
   `x ∈ subalgZero`, `y ∈ subalgOne`.
3. **Brady's $\mathbb{Z}$-graded depth-relevance matrix (`BradyDepthMatrix`)**: carrier
   `Bool × (ℤ → L)` with pointwise negation/conjunction/disjunction and index-shifting implication
   `imp`, complete soundness for all $\mathbf{DR}$ axioms (`A1`–`A12`), basic rules (`R1`–`R7`),
   and disjunctive meta-rules (`R8`–`R10`), and concrete refutations of contraction, assertion, and
   axiom reductio on `BradyDepthMatrix BelnapM0`.

## Main declarations

- `DeMorganMonoid`, `DeMorganMonoid.dneg`, `DeMorganMonoid.dneg_inf`, `DeMorganMonoid.dneg_top`,
  `DeMorganMonoid.dneg_bot`, `DeMorganMonoid.himp_dneg_comm`, `DeMorganMonoid.dneg_himp_dneg`,
  `DeMorganMonoid.one_le_conjunctive_syllogism`, `DeMorganMonoid.one_le_contraction`,
  `DeMorganMonoid.one_le_reductio`, `DeMorganMonoid.disj_modus_ponens`,
  `DeMorganMonoid.disj_dneg_himp_dneg`, `DeMorganMonoid.disj_affixing`.
- `BelnapM0`, `BelnapM0.instDeMorganMonoid`, `BelnapM0.one_le_iff`, `BelnapM0.one_le_sup_iff`,
  `BelnapM0.posZero`, `BelnapM0.negZero`, `BelnapM0.posOne`, `BelnapM0.negOne`,
  `BelnapM0.subalgZero`, `BelnapM0.subalgOne`,
  `BelnapM0.not_le_of_mem_subalgZero_of_mem_subalgOne`,
  `BelnapM0.not_one_le_himp_of_mem_subalgZero_of_mem_subalgOne`.
- `BradyDepthMatrix`, `BradyDepthMatrix.neg`, `BradyDepthMatrix.conj`, `BradyDepthMatrix.disj`,
  `BradyDepthMatrix.imp`, `BradyDepthMatrix.IsDesignated`,
  `BradyDepthMatrix.isDesignated_conjunctive_syllogism`, `BradyDepthMatrix.disj_modus_ponens`,
  `BradyDepthMatrix.disj_specialized_assertion`, `BradyDepthMatrix.disj_affixing`,
  `BradyDepthMatrix.not_forall_isDesignated_contraction_belnapM0`.

## References

* Anderson, A. R. & Belnap, N. D. (1975), Entailment: The Logic of Relevance and Necessity, Vol.
  1, Princeton University Press — standard reference for relevant logic R, De Morgan monoids,
  Belnap's eight-element matrix M_0, and variable-sharing separation.
* Brady, R. T. (1984), 'Depth relevance of some paraconsistent logics', Studia Logica 43(1-2),
  63-73 — introduces the depth-relevant logic DR and the Z-graded depth-relevance matrix
  semantics.
* Dunn, J. M. & Restall, G. (2002), 'Relevance Logic', in Handbook of Philosophical Logic, Vol.
  6, Springer — standard reference for the algebraic semantics of R via De Morgan monoids.
* Shay Allen Logan, Blane Worley, *Hyperformalism for Bunched Natural Deduction Systems*,
  arXiv:2409.10418 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: De Morgan Monoids and Algebraic Laws of Relevant Logic $\mathbf{R}$ -/

/-- A De Morgan monoid is a bounded distributive commutative residuated lattice equipped with an
order-reversing involution `dneg` satisfying classical residual–fusion duality
`x ⇨ y = dneg (x * dneg y)`, square-increasingness `x ≤ x * x`, and excluded middle
`1 ≤ x ⊔ dneg x` relative to the monoid unit `1`. -/
class DeMorganMonoid (L : Type*) extends
    DistribLattice L, BoundedOrder L, CommResiduatedLattice L where
  /-- Order-reversing De Morgan involution `¬x` on `L`. -/
  dneg : L → L
  /-- Double-negation involution law: `dneg (dneg x) = x`. -/
  dneg_dneg (x : L) : dneg (dneg x) = x
  /-- De Morgan law for binary joins: `dneg (x ⊔ y) = dneg x ⊓ dneg y`. -/
  dneg_sup (x y : L) : dneg (x ⊔ y) = dneg x ⊓ dneg y
  /-- Classical duality between residual implication and fusion: `x ⇨ y = dneg (x * dneg y)`. -/
  himp_eq_dneg_mul_dneg (x y : L) : x ⇨ y = dneg (x * dneg y)
  /-- Square-increasingness (fusion contraction): `x ≤ x * x`. -/
  le_mul_self (x : L) : x ≤ x * x
  /-- Excluded middle relative to the monoid unit: `1 ≤ x ⊔ dneg x`. -/
  one_le_sup_dneg (x : L) : (1 : L) ≤ x ⊔ dneg x

namespace DeMorganMonoid

attribute [simp, grind =] dneg_dneg dneg_sup

variable {L : Type*} [DeMorganMonoid L]

/-- De Morgan negation `dneg` is order-reversing (`Antitone`). -/
theorem dneg_anti : Antitone (dneg : L → L) := fun x y hxy ↦ by
  have hsup : y = x ⊔ y := (sup_eq_right.mpr hxy).symm
  rw [hsup, dneg_sup]; exact inf_le_left

/-- Order-reversal equivalence `dneg x ≤ dneg y ↔ y ≤ x`. -/
@[simp, grind =] theorem dneg_le_dneg_iff {x y : L} : dneg x ≤ dneg y ↔ y ≤ x :=
  ⟨fun h ↦ by simpa using dneg_anti h, fun h ↦ dneg_anti h⟩

/-- Galois symmetry `x ≤ dneg y ↔ y ≤ dneg x` for De Morgan negation. -/
theorem le_dneg_iff {x y : L} : x ≤ dneg y ↔ y ≤ dneg x := by rw [← dneg_le_dneg_iff, dneg_dneg]

/-- Dual Galois symmetry `dneg x ≤ y ↔ dneg y ≤ x` for De Morgan negation. -/
theorem dneg_le_iff {x y : L} : dneg x ≤ y ↔ dneg y ≤ x := by rw [← dneg_le_dneg_iff, dneg_dneg]

/-- Dual De Morgan law for binary meets: `dneg (x ⊓ y) = dneg x ⊔ dneg y`. -/
@[simp, grind =] theorem dneg_inf (x y : L) : dneg (x ⊓ y) = dneg x ⊔ dneg y := by
  rw [← dneg_dneg (dneg x ⊔ dneg y), dneg_sup, dneg_dneg, dneg_dneg]

/-- De Morgan negation maps `⊤` to `⊥`. -/
@[simp, grind =] theorem dneg_top : dneg (⊤ : L) = ⊥ := eq_bot_iff.mpr (dneg_le_iff.mpr le_top)

/-- De Morgan negation maps `⊥` to `⊤`. -/
@[simp, grind =] theorem dneg_bot : dneg (⊥ : L) = ⊤ := by rw [← dneg_top, dneg_dneg]

/-- Fusion recovered from residual implication and negation: `x * y = dneg (x ⇨ dneg y)`. -/
theorem mul_eq_dneg_himp_dneg (x y : L) : x * y = dneg (x ⇨ dneg y) := by
  rw [himp_eq_dneg_mul_dneg, dneg_dneg, dneg_dneg]

/-- Right annihilation of `⊥` under fusion: `x * ⊥ = ⊥`. -/
@[simp, grind =] theorem mul_bot (x : L) : x * (⊥ : L) = ⊥ :=
  eq_bot_iff.mpr (CommResiduatedLattice.mul_le_iff_le_himp.mpr bot_le)

/-- Left annihilation of `⊥` under fusion: `⊥ * x = ⊥`. -/
@[simp, grind =] theorem bot_mul (x : L) : (⊥ : L) * x = ⊥ := by rw [mul_comm, mul_bot]

/-- Implication from `⊥` equals `⊤`. -/
@[simp, grind =] theorem bot_himp (x : L) : (⊥ : L) ⇨ x = ⊤ :=
  eq_top_iff.mpr (CommResiduatedLattice.mul_le_iff_le_himp.mp (by simp))

/-- Implication into `⊤` equals `⊤`. -/
@[simp, grind =] theorem himp_top (x : L) : x ⇨ (⊤ : L) = ⊤ :=
  eq_top_iff.mpr (CommResiduatedLattice.mul_le_iff_le_himp.mp le_top)

/-- In any De Morgan monoid, `⊤ ⇨ ⊥ = ⊥`. -/
@[simp, grind =] theorem top_himp_bot : (⊤ : L) ⇨ (⊥ : L) = ⊥ := by
  have htop : (⊤ : L) * ⊤ = ⊤ := le_antisymm le_top (le_mul_self ⊤)
  rw [himp_eq_dneg_mul_dneg, dneg_bot, htop, dneg_top]

/-- Residual implication preserves binary meets in its second argument. -/
@[simp, grind =] theorem himp_inf (x y z : L) : x ⇨ (y ⊓ z) = (x ⇨ y) ⊓ (x ⇨ z) := by
  simpa using ResiduatedLattice.ldiv_inf x y z

/-- Residual implication converts binary joins in its first argument into meets. -/
@[simp, grind =] theorem sup_himp (x y z : L) : (x ⊔ y) ⇨ z = (x ⇨ z) ⊓ (y ⇨ z) := by
  simpa using ResiduatedLattice.sup_ldiv x y z

/-- Currying law `x ⇨ (y ⇨ z) = (x * y) ⇨ z` in a De Morgan monoid. -/
theorem himp_himp (x y z : L) : x ⇨ (y ⇨ z) = (x * y) ⇨ z := by
  simpa [mul_comm] using ResiduatedLattice.ldiv_ldiv y x z

/-- Variance of residual implication: antitone in its first argument and monotone in its second. -/
theorem himp_mono {w x y z : L} (hxw : x ≤ w) (hyz : y ≤ z) : w ⇨ y ≤ x ⇨ z := by
  simpa using (ResiduatedLattice.ldiv_anti_left hxw y).trans
    (ResiduatedLattice.ldiv_mono_right x hyz)

/-- Reflexivity law `1 ≤ x ⇨ x` in a De Morgan monoid. -/
theorem one_le_himp_self (x : L) : (1 : L) ≤ x ⇨ x := CommResiduatedLattice.himp_self_ge_one x

/-- Left meet-projection law `1 ≤ (x ⊓ y) ⇨ x`. -/
theorem one_le_inf_himp_left (x y : L) : (1 : L) ≤ (x ⊓ y) ⇨ x :=
  CommResiduatedLattice.one_le_himp_iff.mpr inf_le_left

/-- Right meet-projection law `1 ≤ (x ⊓ y) ⇨ y`. -/
theorem one_le_inf_himp_right (x y : L) : (1 : L) ≤ (x ⊓ y) ⇨ y :=
  CommResiduatedLattice.one_le_himp_iff.mpr inf_le_right

/-- Order form of meet-introduction: `(x ⇨ y) ⊓ (x ⇨ z) ≤ x ⇨ (y ⊓ z)`. -/
theorem inf_himp_le_himp_inf (x y z : L) : (x ⇨ y) ⊓ (x ⇨ z) ≤ x ⇨ (y ⊓ z) :=
  (himp_inf x y z).symm.le

/-- Internal meet-introduction law `1 ≤ ((x ⇨ y) ⊓ (x ⇨ z)) ⇨ (x ⇨ (y ⊓ z))`. -/
theorem one_le_inf_himp_himp_inf (x y z : L) : (1 : L) ≤ ((x ⇨ y) ⊓ (x ⇨ z)) ⇨ (x ⇨ (y ⊓ z)) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (inf_himp_le_himp_inf x y z)

/-- Left join-introduction law `1 ≤ x ⇨ (x ⊔ y)`. -/
theorem one_le_himp_sup_left (x y : L) : (1 : L) ≤ x ⇨ (x ⊔ y) :=
  CommResiduatedLattice.one_le_himp_iff.mpr le_sup_left

/-- Right join-introduction law `1 ≤ y ⇨ (x ⊔ y)`. -/
theorem one_le_himp_sup_right (x y : L) : (1 : L) ≤ y ⇨ (x ⊔ y) :=
  CommResiduatedLattice.one_le_himp_iff.mpr le_sup_right

/-- Order form of join-elimination: `(x ⇨ z) ⊓ (y ⇨ z) ≤ (x ⊔ y) ⇨ z`. -/
theorem inf_himp_le_sup_himp (x y z : L) : (x ⇨ z) ⊓ (y ⇨ z) ≤ (x ⊔ y) ⇨ z :=
  (sup_himp x y z).symm.le

/-- Internal join-elimination law `1 ≤ ((x ⇨ z) ⊓ (y ⇨ z)) ⇨ ((x ⊔ y) ⇨ z)`. -/
theorem one_le_inf_himp_sup_himp (x y z : L) : (1 : L) ≤ ((x ⇨ z) ⊓ (y ⇨ z)) ⇨ ((x ⊔ y) ⇨ z) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (inf_himp_le_sup_himp x y z)

/-- Order form of lattice distributivity: `x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem inf_sup_le_sup_inf (x y z : L) : x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z) := (inf_sup_left x y z).le

/-- Internal distributivity law `1 ≤ (x ⊓ (y ⊔ z)) ⇨ ((x ⊓ y) ⊔ (x ⊓ z))`. -/
theorem one_le_inf_sup_distrib (x y z : L) : (1 : L) ≤ (x ⊓ (y ⊔ z)) ⇨ ((x ⊓ y) ⊔ (x ⊓ z)) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (inf_sup_le_sup_inf x y z)

/-- Double-negation elimination law `1 ≤ dneg (dneg x) ⇨ x`. -/
theorem one_le_dneg_dneg_himp (x : L) : (1 : L) ≤ dneg (dneg x) ⇨ x :=
  CommResiduatedLattice.one_le_himp_iff.mpr (dneg_dneg x).le

/-- Double-negation introduction law `1 ≤ x ⇨ dneg (dneg x)`. -/
theorem one_le_himp_dneg_dneg (x : L) : (1 : L) ≤ x ⇨ dneg (dneg x) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (dneg_dneg x).ge

/-- Algebraic contraposition identity `x ⇨ dneg y = y ⇨ dneg x`. -/
theorem himp_dneg_comm (x y : L) : x ⇨ dneg y = y ⇨ dneg x := by
  rw [himp_eq_dneg_mul_dneg, himp_eq_dneg_mul_dneg, dneg_dneg, dneg_dneg, mul_comm]

/-- Internal contraposition law `1 ≤ (x ⇨ dneg y) ⇨ (y ⇨ dneg x)`. -/
theorem one_le_contrapos (x y : L) : (1 : L) ≤ (x ⇨ dneg y) ⇨ (y ⇨ dneg x) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (himp_dneg_comm x y).le

/-- Double-negated contraposition identity `dneg x ⇨ dneg y = y ⇨ x`. -/
@[simp, grind =] theorem dneg_himp_dneg (x y : L) : dneg x ⇨ dneg y = y ⇨ x := by
  rw [himp_dneg_comm, dneg_dneg]

/-- Contraposition identity `x ⇨ y = dneg y ⇨ dneg x`. -/
theorem himp_eq_dneg_himp_dneg (x y : L) : x ⇨ y = dneg y ⇨ dneg x := (dneg_himp_dneg y x).symm

/-- Order form of prefixing: `x ⇨ y ≤ (z ⇨ x) ⇨ (z ⇨ y)`. -/
theorem himp_le_himp_himp_left (x y z : L) : x ⇨ y ≤ (z ⇨ x) ⇨ (z ⇨ y) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp, ← CommResiduatedLattice.mul_le_iff_le_himp,
    ← mul_assoc]
  exact (ResiduatedLattice.mul_mono (CommResiduatedLattice.mul_himp_le z x) le_rfl).trans
    (CommResiduatedLattice.mul_himp_le x y)

/-- Internal prefixing law `1 ≤ (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y))`. -/
theorem one_le_prefixing (x y z : L) : (1 : L) ≤ (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (himp_le_himp_himp_left x y z)

/-- Order form of suffixing: `x ⇨ y ≤ (y ⇨ z) ⇨ (x ⇨ z)`. -/
theorem himp_le_himp_himp_right (x y z : L) : x ⇨ y ≤ (y ⇨ z) ⇨ (x ⇨ z) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp, ← CommResiduatedLattice.mul_le_iff_le_himp,
    mul_comm (y ⇨ z) (x ⇨ y), ← mul_assoc]
  exact (ResiduatedLattice.mul_mono (CommResiduatedLattice.mul_himp_le x y) le_rfl).trans
    (CommResiduatedLattice.mul_himp_le y z)

/-- Internal suffixing law `1 ≤ (x ⇨ y) ⇨ ((y ⇨ z) ⇨ (x ⇨ z))`. -/
theorem one_le_suffixing (x y z : L) : (1 : L) ≤ (x ⇨ y) ⇨ ((y ⇨ z) ⇨ (x ⇨ z)) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (himp_le_himp_himp_right x y z)

/-- Order form of conjunctive syllogism: `(x ⇨ y) ⊓ (y ⇨ z) ≤ x ⇨ z`, proved via `m ≤ m * m`. -/
theorem inf_himp_le_himp_trans (x y z : L) : (x ⇨ y) ⊓ (y ⇨ z) ≤ x ⇨ z := by
  have hmul : (x ⇨ y) * (y ⇨ z) ≤ x ⇨ z := by
    rw [← CommResiduatedLattice.mul_le_iff_le_himp, ← mul_assoc]
    exact (ResiduatedLattice.mul_mono (CommResiduatedLattice.mul_himp_le x y) le_rfl).trans
      (CommResiduatedLattice.mul_himp_le y z)
  exact (le_mul_self _).trans ((ResiduatedLattice.mul_mono inf_le_left inf_le_right).trans hmul)

/-- Internal conjunctive syllogism law `1 ≤ ((x ⇨ y) ⊓ (y ⇨ z)) ⇨ (x ⇨ z)`. -/
theorem one_le_conjunctive_syllogism (x y z : L) : (1 : L) ≤ ((x ⇨ y) ⊓ (y ⇨ z)) ⇨ (x ⇨ z) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (inf_himp_le_himp_trans x y z)

/-- Algebraic permutation identity `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)`. -/
theorem himp_left_comm (x y z : L) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  rw [himp_himp, himp_himp, mul_comm]

/-- Order form of permutation: `x ⇨ (y ⇨ z) ≤ y ⇨ (x ⇨ z)`. -/
theorem himp_himp_le_himp_comm (x y z : L) : x ⇨ (y ⇨ z) ≤ y ⇨ (x ⇨ z) := (himp_left_comm x y z).le

/-- Internal permutation law `1 ≤ (x ⇨ (y ⇨ z)) ⇨ (y ⇨ (x ⇨ z))`. -/
theorem one_le_permutation (x y z : L) : (1 : L) ≤ (x ⇨ (y ⇨ z)) ⇨ (y ⇨ (x ⇨ z)) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (himp_himp_le_himp_comm x y z)

/-- Order form of assertion: `x ≤ (x ⇨ y) ⇨ y`. -/
theorem le_himp_himp (x y : L) : x ≤ (x ⇨ y) ⇨ y :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp (CommResiduatedLattice.himp_mul_le x y)

/-- Internal assertion law `1 ≤ x ⇨ ((x ⇨ y) ⇨ y)`. -/
theorem one_le_assertion (x y : L) : (1 : L) ≤ x ⇨ ((x ⇨ y) ⇨ y) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (le_himp_himp x y)

/-- Order form of contraction: `x ⇨ (x ⇨ y) ≤ x ⇨ y`, proved from `x ≤ x * x`. -/
theorem himp_himp_le_himp (x y : L) : x ⇨ (x ⇨ y) ≤ x ⇨ y := by
  rw [himp_himp]; exact himp_mono (le_mul_self x) le_rfl

/-- Internal contraction law `1 ≤ (x ⇨ (x ⇨ y)) ⇨ (x ⇨ y)`. -/
theorem one_le_contraction (x y : L) : (1 : L) ≤ (x ⇨ (x ⇨ y)) ⇨ (x ⇨ y) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (himp_himp_le_himp x y)

/-- Order form of reductio ad absurdum: `x ⇨ dneg x ≤ dneg x`. -/
theorem himp_dneg_self_le_dneg (x : L) : x ⇨ dneg x ≤ dneg x := by
  rw [himp_eq_dneg_mul_dneg, dneg_dneg]; exact dneg_anti (le_mul_self x)

/-- Internal reductio ad absurdum law `1 ≤ (x ⇨ dneg x) ⇨ dneg x`. -/
theorem one_le_reductio (x : L) : (1 : L) ≤ (x ⇨ dneg x) ⇨ dneg x :=
  CommResiduatedLattice.one_le_himp_iff.mpr (himp_dneg_self_le_dneg x)

/-- Order form of introductive reductio (specialized assertion): `x ≤ dneg (x ⇨ dneg x)`. -/
theorem le_dneg_himp_dneg_self (x : L) : x ≤ dneg (x ⇨ dneg x) := by
  rw [himp_eq_dneg_mul_dneg, dneg_dneg, dneg_dneg]; exact le_mul_self x

/-- Internal introductive reductio law `1 ≤ x ⇨ dneg (x ⇨ dneg x)`. -/
theorem one_le_reductio_intro (x : L) : (1 : L) ≤ x ⇨ dneg (x ⇨ dneg x) :=
  CommResiduatedLattice.one_le_himp_iff.mpr (le_dneg_himp_dneg_self x)

/-- Adjunction rule preservation for `{x : L | 1 ≤ x}`. -/
theorem one_le_inf {x y : L} (hx : (1 : L) ≤ x) (hy : (1 : L) ≤ y) : (1 : L) ≤ x ⊓ y := le_inf hx hy

/-- Modus ponens preservation: `1 ≤ x ⇨ y` and `1 ≤ x` imply `1 ≤ y`. -/
theorem modus_ponens {x y : L} (hxy : (1 : L) ≤ x ⇨ y) (hx : (1 : L) ≤ x) : (1 : L) ≤ y :=
  hx.trans (CommResiduatedLattice.one_le_himp_iff.mp hxy)

/-- Contraposition rule preservation: `1 ≤ x ⇨ dneg y` implies `1 ≤ y ⇨ dneg x`. -/
theorem contrapos_rule {x y : L} (h : (1 : L) ≤ x ⇨ dneg y) : (1 : L) ≤ y ⇨ dneg x :=
  himp_dneg_comm x y ▸ h

/-- Combined affixing rule preservation: `1 ≤ x ⇨ y` and `1 ≤ z ⇨ w` imply
`1 ≤ (y ⇨ z) ⇨ (x ⇨ w)`. -/
theorem affixing_rule {x y z w : L} (hxy : (1 : L) ≤ x ⇨ y) (hzw : (1 : L) ≤ z ⇨ w) :
    (1 : L) ≤ (y ⇨ z) ⇨ (x ⇨ w) :=
  CommResiduatedLattice.one_le_himp_iff.mpr
    (himp_mono (CommResiduatedLattice.one_le_himp_iff.mp hxy)
      (CommResiduatedLattice.one_le_himp_iff.mp hzw))

/-- Prefixing rule preservation: `1 ≤ x ⇨ y` implies `1 ≤ (z ⇨ x) ⇨ (z ⇨ y)`. -/
theorem prefixing_rule {x y : L} (z : L) (hxy : (1 : L) ≤ x ⇨ y) : (1 : L) ≤ (z ⇨ x) ⇨ (z ⇨ y) :=
  affixing_rule (one_le_himp_self z) hxy

/-- Suffixing rule preservation: `1 ≤ x ⇨ y` implies `1 ≤ (y ⇨ z) ⇨ (x ⇨ z)`. -/
theorem suffixing_rule {x y : L} (z : L) (hxy : (1 : L) ≤ x ⇨ y) : (1 : L) ≤ (y ⇨ z) ⇨ (x ⇨ z) :=
  affixing_rule hxy (one_le_himp_self z)

/-- Specialized assertion rule preservation: `1 ≤ x` implies `1 ≤ dneg (x ⇨ dneg x)`. -/
theorem dneg_himp_dneg_rule {x : L} (hx : (1 : L) ≤ x) : (1 : L) ≤ dneg (x ⇨ dneg x) :=
  hx.trans (le_dneg_himp_dneg_self x)

/-- Disjunctive modus ponens preservation under a prime designated cone. -/
theorem disj_modus_ponens
    (hprime : ∀ u v : L, (1 : L) ≤ u ⊔ v ↔ (1 : L) ≤ u ∨ (1 : L) ≤ v)
    {c x y : L} (hcxy : (1 : L) ≤ c ⊔ (x ⇨ y)) (hcx : (1 : L) ≤ c ⊔ x) : (1 : L) ≤ c ⊔ y := by
  refine (hprime c y).mpr ?_
  rcases (hprime c (x ⇨ y)).mp hcxy with hc | hxy
  · exact Or.inl hc
  · exact ((hprime c x).mp hcx).imp id (modus_ponens hxy)

/-- Disjunctive specialized assertion preservation under a prime designated cone. -/
theorem disj_dneg_himp_dneg
    (hprime : ∀ u v : L, (1 : L) ≤ u ⊔ v ↔ (1 : L) ≤ u ∨ (1 : L) ≤ v)
    {c x : L} (hcx : (1 : L) ≤ c ⊔ x) : (1 : L) ≤ c ⊔ dneg (x ⇨ dneg x) :=
  (hprime c _).mpr (((hprime c x).mp hcx).imp id dneg_himp_dneg_rule)

/-- Disjunctive affixing preservation under a prime designated cone. -/
theorem disj_affixing
    (hprime : ∀ u v : L, (1 : L) ≤ u ⊔ v ↔ (1 : L) ≤ u ∨ (1 : L) ≤ v)
    {e x y z w : L} (hexy : (1 : L) ≤ e ⊔ (x ⇨ y)) (hezw : (1 : L) ≤ e ⊔ (z ⇨ w)) :
    (1 : L) ≤ e ⊔ ((y ⇨ z) ⇨ (x ⇨ w)) := by
  refine (hprime e _).mpr ?_
  rcases (hprime e (x ⇨ y)).mp hexy with he | hxy
  · exact Or.inl he
  · exact ((hprime e (z ⇨ w)).mp hezw).imp id (affixing_rule hxy)

end DeMorganMonoid

/-! ### Section 2: Belnap's Eight-Element Matrix $M_0$ and Variable-Sharing Subalgebras -/

/-- Belnap's eight-element relevant matrix $M_0$, realized as Boolean triples `(b0, b1, b2)`
representing joins of the three atoms `negOne = (true, false, false)` (`-1`),
`negZero = (false, true, false)` (`-0`), and `1 = (false, false, true)` (`+2`). -/
@[ext]
structure BelnapM0 : Type where
  /-- First Boolean coordinate (`-1` atom component). -/
  b0 : Bool
  /-- Second Boolean coordinate (`-0` atom component). -/
  b1 : Bool
  /-- Third Boolean coordinate (`+2` monoid-unit atom component). -/
  b2 : Bool
  deriving DecidableEq

namespace BelnapM0

/-- Coordinatewise order, lattice, and bounded-order operations on `BelnapM0`. -/
instance instLE : LE BelnapM0 := ⟨fun x y ↦ x.b0 ≤ y.b0 ∧ x.b1 ≤ y.b1 ∧ x.b2 ≤ y.b2⟩

/-- Coordinatewise join (`||`) on `BelnapM0`. -/
instance instMax : Max BelnapM0 := ⟨fun x y ↦ ⟨x.b0 || y.b0, x.b1 || y.b1, x.b2 || y.b2⟩⟩

/-- Coordinatewise meet (`&&`) on `BelnapM0`. -/
instance instMin : Min BelnapM0 := ⟨fun x y ↦ ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2⟩⟩

/-- Top element `(true, true, true)` (`+3`) of `BelnapM0`. -/
instance instTop : Top BelnapM0 := ⟨⟨true, true, true⟩⟩

/-- Bottom element `(false, false, false)` (`-3`) of `BelnapM0`. -/
instance instBot : Bot BelnapM0 := ⟨⟨false, false, false⟩⟩

/-- Coordinatewise characterization of `x ≤ y` in `BelnapM0`. -/
theorem le_iff (x y : BelnapM0) : x ≤ y ↔ x.b0 ≤ y.b0 ∧ x.b1 ≤ y.b1 ∧ x.b2 ≤ y.b2 := Iff.rfl

/-- Decidable order relation `≤` on `BelnapM0`. -/
instance instDecidableLE : DecidableLE BelnapM0 :=
  fun x y ↦ decidable_of_iff _ (le_iff x y).symm

@[simp, grind =] theorem b0_sup (x y : BelnapM0) : (x ⊔ y).b0 = (x.b0 || y.b0) := rfl

@[simp, grind =] theorem b1_sup (x y : BelnapM0) : (x ⊔ y).b1 = (x.b1 || y.b1) := rfl

@[simp, grind =] theorem b2_sup (x y : BelnapM0) : (x ⊔ y).b2 = (x.b2 || y.b2) := rfl

@[simp, grind =] theorem b0_inf (x y : BelnapM0) : (x ⊓ y).b0 = (x.b0 && y.b0) := rfl

@[simp, grind =] theorem b1_inf (x y : BelnapM0) : (x ⊓ y).b1 = (x.b1 && y.b1) := rfl

@[simp, grind =] theorem b2_inf (x y : BelnapM0) : (x ⊓ y).b2 = (x.b2 && y.b2) := rfl

@[simp, grind =] theorem b0_bot : (⊥ : BelnapM0).b0 = false := rfl

@[simp, grind =] theorem b1_bot : (⊥ : BelnapM0).b1 = false := rfl

@[simp, grind =] theorem b2_bot : (⊥ : BelnapM0).b2 = false := rfl

@[simp, grind =] theorem b0_top : (⊤ : BelnapM0).b0 = true := rfl

@[simp, grind =] theorem b1_top : (⊤ : BelnapM0).b1 = true := rfl

@[simp, grind =] theorem b2_top : (⊤ : BelnapM0).b2 = true := rfl

/-- Coordinatewise distributive lattice structure on `BelnapM0`. -/
instance instDistribLattice : DistribLattice BelnapM0 where
  le := (· ≤ ·)
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl _ := by exact ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := by
    exact ⟨hxy.1.trans hyz.1, hxy.2.1.trans hyz.2.1, hxy.2.2.trans hyz.2.2⟩
  le_antisymm _ _ hxy hyx := by
    exact BelnapM0.ext (le_antisymm hxy.1 hyx.1)
      (le_antisymm hxy.2.1 hyx.2.1) (le_antisymm hxy.2.2 hyx.2.2)
  le_sup_left _ _ := by simp only [le_iff, b0_sup, b1_sup, b2_sup, Bool.le_iff_imp]; grind
  le_sup_right _ _ := by simp only [le_iff, b0_sup, b1_sup, b2_sup, Bool.le_iff_imp]; grind
  sup_le _ _ _ _ _ := by simp only [le_iff, b0_sup, b1_sup, b2_sup, Bool.le_iff_imp] at *; grind
  inf_le_left _ _ := by simp only [le_iff, b0_inf, b1_inf, b2_inf, Bool.le_iff_imp]; grind
  inf_le_right _ _ := by simp only [le_iff, b0_inf, b1_inf, b2_inf, Bool.le_iff_imp]; grind
  le_inf _ _ _ _ _ := by simp only [le_iff, b0_inf, b1_inf, b2_inf, Bool.le_iff_imp] at *; grind
  le_sup_inf _ _ _ := by
    simp only [le_iff, b0_sup, b1_sup, b2_sup, b0_inf, b1_inf, b2_inf, Bool.le_iff_imp]; grind

/-- Bounded lattice structure on `BelnapM0` with `⊥ = (false, false, false)` (`-3`) and
`⊤ = (true, true, true)` (`+3`). -/
instance instBoundedOrder : BoundedOrder BelnapM0 where
  top := ⊤
  le_top x := by exact ⟨Bool.le_true x.b0, Bool.le_true x.b1, Bool.le_true x.b2⟩
  bot := ⊥
  bot_le x := by exact ⟨Bool.false_le x.b0, Bool.false_le x.b1, Bool.false_le x.b2⟩

/-- `BelnapM0` is nontrivial, witnessed by `⊥ ≠ ⊤`. -/
instance instNontrivial : Nontrivial BelnapM0 := ⟨⊥, ⊤, by decide⟩

/-- Multiplicative unit `1 = (false, false, true)` (`+2`) of `BelnapM0`. -/
instance instOne : One BelnapM0 := ⟨⟨false, false, true⟩⟩

/-- Join-bilinear fusion `*` on `BelnapM0` generated on atoms `a = (-1)`, `b = (-0)`, `e = (+2)` by
`e * u = u`, `a * a = a`, `b * b = b`, and `a * b = ⊤`. -/
instance instMul : Mul BelnapM0 where
  mul x y :=
    let cross := (x.b0 && y.b1) || (x.b1 && y.b0)
    ⟨(x.b0 && y.b0) || (x.b0 && y.b2) || (x.b2 && y.b0) || cross,
     (x.b1 && y.b1) || (x.b1 && y.b2) || (x.b2 && y.b1) || cross,
     (x.b2 && y.b2) || cross⟩

@[simp, grind =] theorem b0_one : (1 : BelnapM0).b0 = false := rfl

@[simp, grind =] theorem b1_one : (1 : BelnapM0).b1 = false := rfl

@[simp, grind =] theorem b2_one : (1 : BelnapM0).b2 = true := rfl

/-- Commutative monoid structure on `BelnapM0`. -/
instance instCommMonoid : CommMonoid BelnapM0 where
  one := 1
  mul := (· * ·)
  mul_assoc x y z := by
    rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
      rcases z with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> ext <;> simp [HMul.hMul, Mul.mul] <;> grind
  one_mul x := by rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rfl
  mul_comm x y := by
    rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rcases y with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rfl
  mul_one x := by rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rfl

/-- Residual implication `x ⇨ z = ¬(x * ¬z)` on `BelnapM0`. -/
instance instHImp : HImp BelnapM0 where
  himp x z :=
    let w : BelnapM0 := x * ⟨!z.b1, !z.b0, !z.b2⟩
    ⟨!w.b1, !w.b0, !w.b2⟩

private theorem mul_le_iff_le_himp_aux {x y z : BelnapM0} : x * y ≤ z ↔ y ≤ x ⇨ z := by
  rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
    rcases z with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
    simp [le_iff, Bool.le_iff_imp, HMul.hMul, Mul.mul, HImp.himp] <;> grind

/-- Commutative residuated lattice structure on `BelnapM0`. -/
instance instCommResiduatedLattice : CommResiduatedLattice BelnapM0 where
  toLattice := instDistribLattice.toLattice
  toCommMonoid := instCommMonoid
  toHImp := instHImp
  mul_le_iff_le_himp := by exact mul_le_iff_le_himp_aux

/-- De Morgan monoid structure on Belnap's eight-element matrix `BelnapM0`. -/
instance instDeMorganMonoid : DeMorganMonoid BelnapM0 where
  toDistribLattice := instDistribLattice
  toBoundedOrder := instBoundedOrder
  toCommMonoid := instCommMonoid
  toHImp := instHImp
  mul_le_iff_le_himp := by exact mul_le_iff_le_himp_aux
  dneg x := ⟨!x.b1, !x.b0, !x.b2⟩
  dneg_dneg x := by rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rfl
  dneg_sup x y := by rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> ext <;> simp
  himp_eq_dneg_mul_dneg _ _ := by rfl
  le_mul_self x := by rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> decide
  one_le_sup_dneg x := by rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> decide

@[simp, grind =] theorem b0_dneg (x : BelnapM0) : (DeMorganMonoid.dneg x).b0 = !x.b1 := rfl

@[simp, grind =] theorem b1_dneg (x : BelnapM0) : (DeMorganMonoid.dneg x).b1 = !x.b0 := rfl

@[simp, grind =] theorem b2_dneg (x : BelnapM0) : (DeMorganMonoid.dneg x).b2 = !x.b2 := rfl

/-- Characterization of the designated cone of `BelnapM0`: `1 ≤ x ↔ x.b2 = true`. -/
@[simp, grind =] theorem one_le_iff (x : BelnapM0) : (1 : BelnapM0) ≤ x ↔ x.b2 = true := by
  rcases x with ⟨x0, x1, x2⟩; cases x0 <;> cases x1 <;> cases x2 <;> decide

/-- The designated cone `{x : BelnapM0 | 1 ≤ x}` of `BelnapM0` is prime. -/
theorem one_le_sup_iff (x y : BelnapM0) :
    (1 : BelnapM0) ≤ x ⊔ y ↔ (1 : BelnapM0) ≤ x ∨ (1 : BelnapM0) ≤ y := by simp [one_le_iff]

/-- Internal implication designation in `BelnapM0` characterizes the lattice order. -/
theorem one_le_himp_iff (x y : BelnapM0) : (1 : BelnapM0) ≤ x ⇨ y ↔ x ≤ y :=
  CommResiduatedLattice.one_le_himp_iff

/-- Belnap's designated zero element `+0 = (false, true, true)`. -/
def posZero : BelnapM0 := ⟨false, true, true⟩

/-- Definitional unfolding of `BelnapM0.posZero`. -/
theorem posZero_def : posZero = ⟨false, true, true⟩ := rfl

/-- Belnap's undesignated zero atom `-0 = (false, true, false)`. -/
def negZero : BelnapM0 := ⟨false, true, false⟩

/-- Definitional unfolding of `BelnapM0.negZero`. -/
theorem negZero_def : negZero = ⟨false, true, false⟩ := rfl

/-- Belnap's designated one element `+1 = (true, false, true)`. -/
def posOne : BelnapM0 := ⟨true, false, true⟩

/-- Definitional unfolding of `BelnapM0.posOne`. -/
theorem posOne_def : posOne = ⟨true, false, true⟩ := rfl

/-- Belnap's undesignated one atom `-1 = (true, false, false)`. -/
def negOne : BelnapM0 := ⟨true, false, false⟩

/-- Definitional unfolding of `BelnapM0.negOne`. -/
theorem negOne_def : negOne = ⟨true, false, false⟩ := rfl

@[simp, grind =] theorem negOne_mul_self : negOne * negOne = negOne := rfl

@[simp, grind =] theorem negZero_mul_self : negZero * negZero = negZero := rfl

@[simp, grind =] theorem negOne_mul_negZero : negOne * negZero = ⊤ := rfl

@[simp, grind =] theorem negZero_mul_negOne : negZero * negOne = ⊤ := rfl

@[simp, grind =] theorem dneg_negZero : DeMorganMonoid.dneg negZero = posZero := rfl

@[simp, grind =] theorem dneg_posZero : DeMorganMonoid.dneg posZero = negZero := rfl

@[simp, grind =] theorem dneg_negOne : DeMorganMonoid.dneg negOne = posOne := rfl

@[simp, grind =] theorem dneg_posOne : DeMorganMonoid.dneg posOne = negOne := rfl

/-- Two-element zero subalgebra `{-0, +0}` inside `BelnapM0`. -/
def subalgZero : Set BelnapM0 := {negZero, posZero}

/-- Definitional unfolding of `BelnapM0.subalgZero`. -/
theorem subalgZero_def : subalgZero = {negZero, posZero} := rfl

/-- Two-element one subalgebra `{-1, +1}` inside `BelnapM0`. -/
def subalgOne : Set BelnapM0 := {negOne, posOne}

/-- Definitional unfolding of `BelnapM0.subalgOne`. -/
theorem subalgOne_def : subalgOne = {negOne, posOne} := rfl

@[simp, grind =] theorem mem_subalgZero_iff {x : BelnapM0} :
    x ∈ subalgZero ↔ x = negZero ∨ x = posZero := by simp [subalgZero_def]

@[simp, grind =] theorem mem_subalgOne_iff {x : BelnapM0} :
    x ∈ subalgOne ↔ x = negOne ∨ x = posOne := by simp [subalgOne_def]

/-- `negZero` belongs to `subalgZero`. -/
theorem negZero_mem_subalgZero : negZero ∈ subalgZero := by simp

/-- `posZero` belongs to `subalgZero`. -/
theorem posZero_mem_subalgZero : posZero ∈ subalgZero := by simp

/-- `negOne` belongs to `subalgOne`. -/
theorem negOne_mem_subalgOne : negOne ∈ subalgOne := by simp

/-- `posOne` belongs to `subalgOne`. -/
theorem posOne_mem_subalgOne : posOne ∈ subalgOne := by simp

/-- `posZero` (`+0`) is designated in `BelnapM0`. -/
theorem one_le_posZero : (1 : BelnapM0) ≤ posZero := by decide

/-- `posOne` (`+1`) is designated in `BelnapM0`. -/
theorem one_le_posOne : (1 : BelnapM0) ≤ posOne := by decide

/-- `negZero` (`-0`) is undesignated in `BelnapM0`. -/
theorem not_one_le_negZero : ¬ ((1 : BelnapM0) ≤ negZero) := by decide

/-- `negOne` (`-1`) is undesignated in `BelnapM0`. -/
theorem not_one_le_negOne : ¬ ((1 : BelnapM0) ≤ negOne) := by decide

/-- `subalgZero` is closed under De Morgan negation `dneg`. -/
theorem dneg_mem_subalgZero {x : BelnapM0} (hx : x ∈ subalgZero) :
    DeMorganMonoid.dneg x ∈ subalgZero := by
  rw [mem_subalgZero_iff] at hx ⊢; rcases hx with rfl | rfl <;> decide

/-- `subalgZero` is closed under binary meets `⊓`. -/
theorem inf_mem_subalgZero {x y : BelnapM0} (hx : x ∈ subalgZero) (hy : y ∈ subalgZero) :
    x ⊓ y ∈ subalgZero := by
  rw [mem_subalgZero_iff] at hx hy ⊢; rcases hx, hy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- `subalgZero` is closed under binary joins `⊔`. -/
theorem sup_mem_subalgZero {x y : BelnapM0} (hx : x ∈ subalgZero) (hy : y ∈ subalgZero) :
    x ⊔ y ∈ subalgZero := by
  rw [mem_subalgZero_iff] at hx hy ⊢; rcases hx, hy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- `subalgZero` is closed under fusion `*`. -/
theorem mul_mem_subalgZero {x y : BelnapM0} (hx : x ∈ subalgZero) (hy : y ∈ subalgZero) :
    x * y ∈ subalgZero := by
  rw [mem_subalgZero_iff] at hx hy ⊢; rcases hx, hy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- `subalgZero` is closed under residual implication `⇨`. -/
theorem himp_mem_subalgZero {x y : BelnapM0} (hx : x ∈ subalgZero) (hy : y ∈ subalgZero) :
    x ⇨ y ∈ subalgZero := by
  rw [mem_subalgZero_iff] at hx hy ⊢; rcases hx, hy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- `subalgOne` is closed under De Morgan negation `dneg`. -/
theorem dneg_mem_subalgOne {x : BelnapM0} (hx : x ∈ subalgOne) :
    DeMorganMonoid.dneg x ∈ subalgOne := by
  rw [mem_subalgOne_iff] at hx ⊢; rcases hx with rfl | rfl <;> decide

/-- `subalgOne` is closed under binary meets `⊓`. -/
theorem inf_mem_subalgOne {x y : BelnapM0} (hx : x ∈ subalgOne) (hy : y ∈ subalgOne) :
    x ⊓ y ∈ subalgOne := by
  rw [mem_subalgOne_iff] at hx hy ⊢; rcases hx, hy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- `subalgOne` is closed under binary joins `⊔`. -/
theorem sup_mem_subalgOne {x y : BelnapM0} (hx : x ∈ subalgOne) (hy : y ∈ subalgOne) :
    x ⊔ y ∈ subalgOne := by
  rw [mem_subalgOne_iff] at hx hy ⊢; rcases hx, hy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- `subalgOne` is closed under fusion `*`. -/
theorem mul_mem_subalgOne {x y : BelnapM0} (hx : x ∈ subalgOne) (hy : y ∈ subalgOne) :
    x * y ∈ subalgOne := by
  rw [mem_subalgOne_iff] at hx hy ⊢; rcases hx, hy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- `subalgOne` is closed under residual implication `⇨`. -/
theorem himp_mem_subalgOne {x y : BelnapM0} (hx : x ∈ subalgOne) (hy : y ∈ subalgOne) :
    x ⇨ y ∈ subalgOne := by
  rw [mem_subalgOne_iff] at hx hy ⊢; rcases hx, hy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- Belnap's order separation: no element of `subalgZero` lies below any element of `subalgOne`. -/
theorem not_le_of_mem_subalgZero_of_mem_subalgOne {x y : BelnapM0}
    (hx : x ∈ subalgZero) (hy : y ∈ subalgOne) : ¬ x ≤ y := by
  rw [mem_subalgZero_iff] at hx; rw [mem_subalgOne_iff] at hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Belnap's implication separation: `x ⇨ y` is never designated for `x ∈ subalgZero` and
`y ∈ subalgOne`. -/
theorem not_one_le_himp_of_mem_subalgZero_of_mem_subalgOne {x y : BelnapM0}
    (hx : x ∈ subalgZero) (hy : y ∈ subalgOne) : ¬ ((1 : BelnapM0) ≤ x ⇨ y) := by
  rw [one_le_himp_iff]; exact not_le_of_mem_subalgZero_of_mem_subalgOne hx hy

end BelnapM0

/-! ### Section 3: Brady's $\mathbb{Z}$-Graded Depth-Relevance Matrix -/

/-- Brady's $\mathbb{Z}$-graded depth-relevance matrix $\mathfrak{M}_{\mathbb{Z}}(L)$ over a carrier
`L`, consisting of a root truth bit `rootBit : Bool` together with a two-sided sequence
`seq : ℤ → L`. -/
@[ext]
structure BradyDepthMatrix (L : Type*) : Type _ where
  /-- Root designation bit `r_u ∈ {false, true}`. -/
  rootBit : Bool
  /-- Integer-graded sequence `(u_n)_{n ∈ ℤ}` of values in `L`. -/
  seq : ℤ → L

namespace BradyDepthMatrix

section Base
variable {L : Type*}

/-- An element `u : BradyDepthMatrix L` is designated if its root truth bit equals `true`. -/
def IsDesignated (u : BradyDepthMatrix L) : Prop := u.rootBit = true

/-- Definitional unfolding of `BradyDepthMatrix.IsDesignated`. -/
theorem isDesignated_def (u : BradyDepthMatrix L) : IsDesignated u ↔ u.rootBit = true := Iff.rfl

@[simp, grind =] theorem isDesignated_mk (b : Bool) (s : ℤ → L) :
    IsDesignated (⟨b, s⟩ : BradyDepthMatrix L) ↔ b = true := Iff.rfl
end Base

section PartialOrder
variable {L : Type*} [PartialOrder L]

/-- Product partial order on `BradyDepthMatrix L`: `u ≤ v` iff `u.rootBit ≤ v.rootBit` and
`∀ n : ℤ, u.seq n ≤ v.seq n`. -/
instance instPartialOrder : PartialOrder (BradyDepthMatrix L) where
  le u v := u.rootBit ≤ v.rootBit ∧ ∀ n : ℤ, u.seq n ≤ v.seq n
  le_refl _ := ⟨le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ huv hvw := ⟨huv.1.trans hvw.1, fun n ↦ (huv.2 n).trans (hvw.2 n)⟩
  le_antisymm _ _ huv hvu :=
    BradyDepthMatrix.ext (le_antisymm huv.1 hvu.1)
      (funext fun n ↦ le_antisymm (huv.2 n) (hvu.2 n))

/-- Characterization of `u ≤ v` on `BradyDepthMatrix L`. -/
theorem le_iff (u v : BradyDepthMatrix L) :
    u ≤ v ↔ u.rootBit ≤ v.rootBit ∧ ∀ n : ℤ, u.seq n ≤ v.seq n := Iff.rfl
end PartialOrder

section DeMorganMonoid
variable {L : Type*} [DeMorganMonoid L]

/-- Pointwise De Morgan negation on `BradyDepthMatrix L`. -/
def neg (u : BradyDepthMatrix L) : BradyDepthMatrix L :=
  ⟨!u.rootBit, fun n ↦ DeMorganMonoid.dneg (u.seq n)⟩

/-- Definitional unfolding of `BradyDepthMatrix.neg`. -/
theorem neg_def (u : BradyDepthMatrix L) :
    neg u = ⟨!u.rootBit, fun n ↦ DeMorganMonoid.dneg (u.seq n)⟩ := rfl

/-- Pointwise lattice conjunction on `BradyDepthMatrix L`. -/
def conj (u v : BradyDepthMatrix L) : BradyDepthMatrix L :=
  ⟨u.rootBit && v.rootBit, fun n ↦ u.seq n ⊓ v.seq n⟩

/-- Definitional unfolding of `BradyDepthMatrix.conj`. -/
theorem conj_def (u v : BradyDepthMatrix L) :
    conj u v = ⟨u.rootBit && v.rootBit, fun n ↦ u.seq n ⊓ v.seq n⟩ := rfl

/-- Pointwise lattice disjunction on `BradyDepthMatrix L`. -/
def disj (u v : BradyDepthMatrix L) : BradyDepthMatrix L :=
  ⟨u.rootBit || v.rootBit, fun n ↦ u.seq n ⊔ v.seq n⟩

/-- Definitional unfolding of `BradyDepthMatrix.disj`. -/
theorem disj_def (u v : BradyDepthMatrix L) :
    disj u v = ⟨u.rootBit || v.rootBit, fun n ↦ u.seq n ⊔ v.seq n⟩ := rfl

/-- Brady's depth-shifting implication on `BradyDepthMatrix L`: the root bit tests global order
`u ≤ v`, while sequence coordinate `n` evaluates `u.seq (n + 1) ⇨ v.seq (n + 1)`. -/
noncomputable def imp (u v : BradyDepthMatrix L) : BradyDepthMatrix L := by
  classical
  exact ⟨decide ((u.rootBit ≤ v.rootBit) ∧ ∀ n : ℤ, u.seq n ≤ v.seq n),
    fun n ↦ u.seq (n + 1) ⇨ v.seq (n + 1)⟩

@[simp, grind =] theorem rootBit_neg (u : BradyDepthMatrix L) : (neg u).rootBit = !u.rootBit := rfl

@[simp, grind =] theorem seq_neg (u : BradyDepthMatrix L) (n : ℤ) :
    (neg u).seq n = DeMorganMonoid.dneg (u.seq n) := rfl

@[simp, grind =] theorem rootBit_conj (u v : BradyDepthMatrix L) :
    (conj u v).rootBit = (u.rootBit && v.rootBit) := rfl

@[simp, grind =] theorem seq_conj (u v : BradyDepthMatrix L) (n : ℤ) :
    (conj u v).seq n = u.seq n ⊓ v.seq n := rfl

@[simp, grind =] theorem rootBit_disj (u v : BradyDepthMatrix L) :
    (disj u v).rootBit = (u.rootBit || v.rootBit) := rfl

@[simp, grind =] theorem seq_disj (u v : BradyDepthMatrix L) (n : ℤ) :
    (disj u v).seq n = u.seq n ⊔ v.seq n := rfl

@[simp, grind =] theorem rootBit_imp_eq_true_iff (u v : BradyDepthMatrix L) :
    (imp u v).rootBit = true ↔ (u.rootBit ≤ v.rootBit ∧ ∀ n : ℤ, u.seq n ≤ v.seq n) := by
  classical simp [imp]

@[simp, grind =] theorem seq_imp (u v : BradyDepthMatrix L) (n : ℤ) :
    (imp u v).seq n = u.seq (n + 1) ⇨ v.seq (n + 1) := rfl

/-- Designation of `neg u` holds iff `u` is undesignated. -/
@[simp, grind =] theorem isDesignated_neg_iff (u : BradyDepthMatrix L) :
    IsDesignated (neg u) ↔ ¬ IsDesignated u := by
  rw [isDesignated_def, isDesignated_def, rootBit_neg]; cases u.rootBit <;> decide

/-- Designation of `conj u v` holds iff both `u` and `v` are designated. -/
@[simp, grind =] theorem isDesignated_conj_iff (u v : BradyDepthMatrix L) :
    IsDesignated (conj u v) ↔ IsDesignated u ∧ IsDesignated v := by simp [isDesignated_def]

/-- Designation of `disj u v` holds iff `u` is designated or `v` is designated. -/
@[simp, grind =] theorem isDesignated_disj_iff (u v : BradyDepthMatrix L) :
    IsDesignated (disj u v) ↔ IsDesignated u ∨ IsDesignated v := by simp [isDesignated_def]

/-- Designation of `imp u v` holds iff `u.rootBit ≤ v.rootBit` and `∀ n, u.seq n ≤ v.seq n`. -/
@[simp, grind =] theorem isDesignated_imp_iff (u v : BradyDepthMatrix L) :
    IsDesignated (imp u v) ↔ (u.rootBit ≤ v.rootBit ∧ ∀ n : ℤ, u.seq n ≤ v.seq n) :=
  rootBit_imp_eq_true_iff u v

/-- Designation of `imp u v` coincides with the product partial order `u ≤ v`. -/
theorem isDesignated_imp_iff_le (u v : BradyDepthMatrix L) : IsDesignated (imp u v) ↔ u ≤ v :=
  isDesignated_imp_iff u v

@[simp, grind =] theorem neg_neg (u : BradyDepthMatrix L) : neg (neg u) = u := by ext n <;> simp

private lemma le_neg_iff {u v : BradyDepthMatrix L} : u ≤ neg v ↔ v ≤ neg u := by
  refine and_congr ?_ (forall_congr' fun _ ↦ DeMorganMonoid.le_dneg_iff)
  dsimp only [rootBit_neg]; simp only [Bool.le_iff_imp]; grind

/-- Exact contraposition identity `imp u (neg v) = imp v (neg u)` on `BradyDepthMatrix L`. -/
theorem imp_neg_comm (u v : BradyDepthMatrix L) : imp u (neg v) = imp v (neg u) := by
  ext n
  · rw [Bool.eq_iff_iff, rootBit_imp_eq_true_iff, rootBit_imp_eq_true_iff]; exact le_neg_iff
  · exact DeMorganMonoid.himp_dneg_comm (u.seq (n + 1)) (v.seq (n + 1))

/-- Double-negated contraposition identity `imp (neg u) (neg v) = imp v u` on
`BradyDepthMatrix L`. -/
@[simp, grind =]
theorem neg_imp_neg (u v : BradyDepthMatrix L) : imp (neg u) (neg v) = imp v u := by
  rw [imp_neg_comm, neg_neg]

/-! #### Soundness of All $\mathbf{DR}$ Axioms (`A1`–`A12`) on `BradyDepthMatrix L` -/

/-- $\mathbf{DR}$ axiom `A1` (identity): `imp u u` is designated. -/
theorem isDesignated_imp_self (u : BradyDepthMatrix L) : IsDesignated (imp u u) :=
  (isDesignated_imp_iff_le u u).mpr le_rfl

/-- $\mathbf{DR}$ axiom `A2` (left conjunction elimination): `imp (conj u v) u` is designated. -/
theorem isDesignated_conj_imp_left (u v : BradyDepthMatrix L) : IsDesignated (imp (conj u v) u) :=
  (isDesignated_imp_iff_le _ _).mpr
    ⟨by dsimp only [rootBit_conj]; simp only [Bool.le_iff_imp]; grind, fun _ ↦ inf_le_left⟩

/-- $\mathbf{DR}$ axiom `A3` (right conjunction elimination): `imp (conj u v) v` is designated. -/
theorem isDesignated_conj_imp_right (u v : BradyDepthMatrix L) : IsDesignated (imp (conj u v) v) :=
  (isDesignated_imp_iff_le _ _).mpr
    ⟨by dsimp only [rootBit_conj]; simp only [Bool.le_iff_imp]; grind, fun _ ↦ inf_le_right⟩

/-- $\mathbf{DR}$ axiom `A4` (conjunction introduction):
`imp (conj (imp u v) (imp u w)) (imp u (conj v w))` is designated. -/
theorem isDesignated_conj_imp_imp_conj (u v w : BradyDepthMatrix L) :
    IsDesignated (imp (conj (imp u v) (imp u w)) (imp u (conj v w))) := by
  rw [isDesignated_imp_iff]
  refine ⟨?_, fun _ ↦ (DeMorganMonoid.himp_inf _ _ _).symm.le⟩
  rw [Bool.le_iff_imp, rootBit_conj, Bool.and_eq_true, rootBit_imp_eq_true_iff,
    rootBit_imp_eq_true_iff, rootBit_imp_eq_true_iff]
  rintro ⟨⟨hr1, hs1⟩, ⟨hr2, hs2⟩⟩
  exact ⟨by dsimp only [rootBit_conj]; simp only [Bool.le_iff_imp] at *; grind,
    fun n ↦ le_inf (hs1 n) (hs2 n)⟩

/-- $\mathbf{DR}$ axiom `A5` (left disjunction introduction): `imp u (disj u v)` is designated. -/
theorem isDesignated_imp_disj_left (u v : BradyDepthMatrix L) : IsDesignated (imp u (disj u v)) :=
  (isDesignated_imp_iff_le _ _).mpr
    ⟨by dsimp only [rootBit_disj]; simp only [Bool.le_iff_imp]; grind, fun _ ↦ le_sup_left⟩

/-- $\mathbf{DR}$ axiom `A6` (right disjunction introduction): `imp v (disj u v)` is designated. -/
theorem isDesignated_imp_disj_right (u v : BradyDepthMatrix L) : IsDesignated (imp v (disj u v)) :=
  (isDesignated_imp_iff_le _ _).mpr
    ⟨by dsimp only [rootBit_disj]; simp only [Bool.le_iff_imp]; grind, fun _ ↦ le_sup_right⟩

/-- $\mathbf{DR}$ axiom `A7` (disjunction elimination):
`imp (conj (imp u w) (imp v w)) (imp (disj u v) w)` is designated. -/
theorem isDesignated_conj_imp_disj_imp (u v w : BradyDepthMatrix L) :
    IsDesignated (imp (conj (imp u w) (imp v w)) (imp (disj u v) w)) := by
  rw [isDesignated_imp_iff]
  refine ⟨?_, fun _ ↦ (DeMorganMonoid.sup_himp _ _ _).symm.le⟩
  rw [Bool.le_iff_imp, rootBit_conj, Bool.and_eq_true, rootBit_imp_eq_true_iff,
    rootBit_imp_eq_true_iff, rootBit_imp_eq_true_iff]
  rintro ⟨⟨hr1, hs1⟩, ⟨hr2, hs2⟩⟩
  exact ⟨by dsimp only [rootBit_disj]; simp only [Bool.le_iff_imp] at *; grind,
    fun n ↦ sup_le (hs1 n) (hs2 n)⟩

/-- $\mathbf{DR}$ axiom `A8` (distributivity):
`imp (conj u (disj v w)) (disj (conj u v) (conj u w))` is designated. -/
theorem isDesignated_distrib (u v w : BradyDepthMatrix L) :
    IsDesignated (imp (conj u (disj v w)) (disj (conj u v) (conj u w))) :=
  (isDesignated_imp_iff_le _ _).mpr
    ⟨by dsimp only [rootBit_conj, rootBit_disj]; simp only [Bool.le_iff_imp]; grind,
     fun n ↦ (inf_sup_left (u.seq n) (v.seq n) (w.seq n)).le⟩

/-- $\mathbf{DR}$ axiom `A9` (double-negation elimination): `imp (neg (neg u)) u` is designated. -/
theorem isDesignated_neg_neg_imp (u : BradyDepthMatrix L) : IsDesignated (imp (neg (neg u)) u) := by
  rw [neg_neg]; exact isDesignated_imp_self u

/-- Double-negation introduction `imp u (neg (neg u))` is designated on `BradyDepthMatrix L`. -/
theorem isDesignated_imp_neg_neg (u : BradyDepthMatrix L) : IsDesignated (imp u (neg (neg u))) := by
  rw [neg_neg]; exact isDesignated_imp_self u

/-- $\mathbf{DR}$ axiom `A10` (contraposition): `imp (imp u (neg v)) (imp v (neg u))` is
designated. -/
theorem isDesignated_contrapos (u v : BradyDepthMatrix L) :
    IsDesignated (imp (imp u (neg v)) (imp v (neg u))) := by
  rw [imp_neg_comm u v]; exact isDesignated_imp_self _

/-- Double-negated contraposition `imp (imp (neg u) (neg v)) (imp v u)` is designated. -/
theorem isDesignated_neg_contrapos (u v : BradyDepthMatrix L) :
    IsDesignated (imp (imp (neg u) (neg v)) (imp v u)) := by
  rw [neg_imp_neg]; exact isDesignated_imp_self _

/-- $\mathbf{DR}$ axiom `A11` (conjunctive syllogism):
`imp (conj (imp u v) (imp v w)) (imp u w)` is designated. -/
theorem isDesignated_conjunctive_syllogism (u v w : BradyDepthMatrix L) :
    IsDesignated (imp (conj (imp u v) (imp v w)) (imp u w)) := by
  rw [isDesignated_imp_iff]
  refine ⟨?_, fun _ ↦ DeMorganMonoid.inf_himp_le_himp_trans _ _ _⟩
  rw [Bool.le_iff_imp, rootBit_conj, Bool.and_eq_true, rootBit_imp_eq_true_iff,
    rootBit_imp_eq_true_iff, rootBit_imp_eq_true_iff]
  exact fun ⟨huv, hvw⟩ ↦ (le_iff u w).mp (le_trans ((le_iff u v).mpr huv) ((le_iff v w).mpr hvw))

/-- $\mathbf{DR}$ axiom `A12` (excluded middle): `disj u (neg u)` is designated. -/
theorem isDesignated_excluded_middle (u : BradyDepthMatrix L) : IsDesignated (disj u (neg u)) := by
  rw [isDesignated_def, rootBit_disj, rootBit_neg]; cases u.rootBit <;> decide

/-! #### Preservation of `IsDesignated` Under All $\mathbf{DR}$ Rules (`R1`–`R10`) -/

/-- $\mathbf{DR}$ rule `R1` (modus ponens): `IsDesignated (imp u v)` and `IsDesignated u` imply
`IsDesignated v`. -/
theorem modus_ponens {u v : BradyDepthMatrix L}
    (huv : IsDesignated (imp u v)) (hu : IsDesignated u) : IsDesignated v := by
  have hr := ((isDesignated_imp_iff u v).mp huv).1
  rw [isDesignated_def] at hu ⊢; simp only [Bool.le_iff_imp] at hr; exact hr hu

/-- $\mathbf{DR}$ rule `R2` (adjunction): `IsDesignated u` and `IsDesignated v` imply
`IsDesignated (conj u v)`. -/
theorem adjunction {u v : BradyDepthMatrix L}
    (hu : IsDesignated u) (hv : IsDesignated v) : IsDesignated (conj u v) :=
  (isDesignated_conj_iff u v).mpr ⟨hu, hv⟩

/-- $\mathbf{DR}$ rule `R7` (combined affixing): `IsDesignated (imp u v)` and
`IsDesignated (imp z w)` imply `IsDesignated (imp (imp v z) (imp u w))`. -/
theorem affixing_rule {u v z w : BradyDepthMatrix L}
    (huv : IsDesignated (imp u v)) (hzw : IsDesignated (imp z w)) :
    IsDesignated (imp (imp v z) (imp u w)) := by
  have huv' : u ≤ v := (isDesignated_imp_iff_le u v).mp huv
  have hzw' : z ≤ w := (isDesignated_imp_iff_le z w).mp hzw
  rw [isDesignated_imp_iff]
  refine ⟨?_, fun n ↦ DeMorganMonoid.himp_mono (huv'.2 (n + 1)) (hzw'.2 (n + 1))⟩
  rw [Bool.le_iff_imp, rootBit_imp_eq_true_iff, rootBit_imp_eq_true_iff]
  exact fun hvz ↦ (le_iff u w).mp (huv'.trans (((le_iff v z).mpr hvz).trans hzw'))

/-- $\mathbf{DR}$ rule `R3` (prefixing): `IsDesignated (imp u v)` implies
`IsDesignated (imp (imp w u) (imp w v))`. -/
theorem prefixing_rule {u v : BradyDepthMatrix L} (w : BradyDepthMatrix L)
    (huv : IsDesignated (imp u v)) : IsDesignated (imp (imp w u) (imp w v)) :=
  affixing_rule (isDesignated_imp_self w) huv

/-- $\mathbf{DR}$ rule `R4` (suffixing): `IsDesignated (imp u v)` implies
`IsDesignated (imp (imp v w) (imp u w))`. -/
theorem suffixing_rule {u v : BradyDepthMatrix L} (w : BradyDepthMatrix L)
    (huv : IsDesignated (imp u v)) : IsDesignated (imp (imp v w) (imp u w)) :=
  affixing_rule huv (isDesignated_imp_self w)

/-- $\mathbf{DR}$ rule `R5` (contraposition): `IsDesignated (imp u (neg v))` implies
`IsDesignated (imp v (neg u))`. -/
theorem contrapos_rule {u v : BradyDepthMatrix L}
    (h : IsDesignated (imp u (neg v))) : IsDesignated (imp v (neg u)) := imp_neg_comm u v ▸ h

/-- $\mathbf{DR}$ rule `R6` (specialized assertion): `IsDesignated u` implies
`IsDesignated (neg (imp u (neg u)))`. -/
theorem specialized_assertion {u : BradyDepthMatrix L} (hu : IsDesignated u) :
    IsDesignated (neg (imp u (neg u))) := by
  rw [isDesignated_neg_iff, isDesignated_imp_iff]; rw [isDesignated_def] at hu
  rintro ⟨hr, _⟩; rw [rootBit_neg, hu] at hr; exact absurd hr (by decide)

/-- $\mathbf{DR}$ disjunctive meta-rule `R8` (disjunctive modus ponens):
`IsDesignated (disj c (imp u v))` and `IsDesignated (disj c u)` imply `IsDesignated (disj c v)`. -/
theorem disj_modus_ponens {c u v : BradyDepthMatrix L}
    (hcuv : IsDesignated (disj c (imp u v))) (hcu : IsDesignated (disj c u)) :
    IsDesignated (disj c v) := by
  rw [isDesignated_disj_iff] at hcuv hcu ⊢
  rcases hcuv with hc | huv
  · exact Or.inl hc
  · exact hcu.imp id (modus_ponens huv)

/-- $\mathbf{DR}$ disjunctive meta-rule `R9` (disjunctive specialized assertion):
`IsDesignated (disj c u)` implies `IsDesignated (disj c (neg (imp u (neg u))))`. -/
theorem disj_specialized_assertion {c u : BradyDepthMatrix L}
    (hcu : IsDesignated (disj c u)) : IsDesignated (disj c (neg (imp u (neg u)))) := by
  rw [isDesignated_disj_iff] at hcu ⊢; exact hcu.imp id specialized_assertion

/-- $\mathbf{DR}$ disjunctive meta-rule `R10` (disjunctive affixing):
`IsDesignated (disj e (imp u v))` and `IsDesignated (disj e (imp z w))` imply
`IsDesignated (disj e (imp (imp v z) (imp u w)))`. -/
theorem disj_affixing {e u v z w : BradyDepthMatrix L}
    (heuv : IsDesignated (disj e (imp u v))) (hezw : IsDesignated (disj e (imp z w))) :
    IsDesignated (disj e (imp (imp v z) (imp u w))) := by
  rw [isDesignated_disj_iff] at heuv hezw ⊢
  rcases heuv with he | huv
  · exact Or.inl he
  · exact hezw.imp id (affixing_rule huv)

/-- Disjunctive prefixing derived from `R10` on `BradyDepthMatrix L`. -/
theorem disj_prefixing {e u v : BradyDepthMatrix L} (w : BradyDepthMatrix L)
    (heuv : IsDesignated (disj e (imp u v))) :
    IsDesignated (disj e (imp (imp w u) (imp w v))) :=
  disj_affixing ((isDesignated_disj_iff e _).mpr (Or.inr (isDesignated_imp_self w))) heuv

/-- Disjunctive suffixing derived from `R10` on `BradyDepthMatrix L`. -/
theorem disj_suffixing {e u v : BradyDepthMatrix L} (w : BradyDepthMatrix L)
    (heuv : IsDesignated (disj e (imp u v))) :
    IsDesignated (disj e (imp (imp v w) (imp u w))) :=
  disj_affixing heuv ((isDesignated_disj_iff e _).mpr (Or.inr (isDesignated_imp_self w)))

/-! #### Refutation of Contraction, Assertion, and Axiom Reductio -/

/-- Over any nontrivial De Morgan monoid `L`, contraction `imp (imp u (imp u v)) (imp u v)` fails
to be designated at an explicit pair `(u, v)`. -/
theorem exists_not_isDesignated_contraction [Nontrivial L] :
    ∃ u v : BradyDepthMatrix L, ¬ IsDesignated (imp (imp u (imp u v)) (imp u v)) := by
  refine ⟨⟨true, fun n ↦ if n = 2 then ⊥ else ⊤⟩, ⟨false, fun _ ↦ ⊥⟩, ?_⟩
  rw [isDesignated_imp_iff]; rintro ⟨_, hseq⟩
  have h0 : (⊤ : L) ⇨ ((⊥ : L) ⇨ ⊥) ≤ ⊤ ⇨ ⊥ := by simpa [seq_imp] using hseq 0
  rw [DeMorganMonoid.bot_himp, DeMorganMonoid.himp_top, DeMorganMonoid.top_himp_bot] at h0
  exact bot_ne_top (eq_bot_iff.mpr h0).symm

/-- Over any nontrivial De Morgan monoid `L`, assertion `imp u (imp (imp u v) v)` fails to be
designated at an explicit pair `(u, v)`. -/
theorem exists_not_isDesignated_assertion [Nontrivial L] :
    ∃ u v : BradyDepthMatrix L, ¬ IsDesignated (imp u (imp (imp u v) v)) := by
  refine ⟨⟨false, fun n ↦ if n = 0 then ⊤ else ⊥⟩, ⟨false, fun _ ↦ ⊥⟩, ?_⟩
  rw [isDesignated_imp_iff]; rintro ⟨_, hseq⟩
  have h0 : (⊤ : L) ≤ ((⊥ : L) ⇨ ⊥) ⇨ ⊥ := by simpa [seq_imp] using hseq 0
  rw [DeMorganMonoid.bot_himp, DeMorganMonoid.top_himp_bot] at h0
  exact bot_ne_top (eq_bot_iff.mpr h0).symm

/-- Over any nontrivial De Morgan monoid `L`, axiom reductio `imp (imp u (neg u)) (neg u)` fails to
be designated at an explicit element `u`. -/
theorem exists_not_isDesignated_reductio [Nontrivial L] :
    ∃ u : BradyDepthMatrix L, ¬ IsDesignated (imp (imp u (neg u)) (neg u)) := by
  refine ⟨⟨false, fun n ↦ if n = 1 then ⊥ else ⊤⟩, ?_⟩
  rw [isDesignated_imp_iff]; rintro ⟨_, hseq⟩
  have h0 : (⊥ : L) ⇨ DeMorganMonoid.dneg ⊥ ≤ DeMorganMonoid.dneg ⊤ := by
    simpa [seq_imp, seq_neg] using hseq 0
  rw [DeMorganMonoid.bot_himp, DeMorganMonoid.dneg_top] at h0
  exact bot_ne_top (eq_bot_iff.mpr h0).symm

/-- Concrete separation between $\mathbf{DR}$ and $\mathbf{R}$: contraction is not universally
designated on `BradyDepthMatrix BelnapM0`. -/
theorem not_forall_isDesignated_contraction_belnapM0 :
    ¬ ∀ u v : BradyDepthMatrix BelnapM0, IsDesignated (imp (imp u (imp u v)) (imp u v)) := by
  obtain ⟨u, v, huv⟩ := exists_not_isDesignated_contraction (L := BelnapM0)
  exact fun h ↦ huv (h u v)

/-- Assertion `imp u (imp (imp u v) v)` is not universally designated on
`BradyDepthMatrix BelnapM0`. -/
theorem not_forall_isDesignated_assertion_belnapM0 :
    ¬ ∀ u v : BradyDepthMatrix BelnapM0, IsDesignated (imp u (imp (imp u v) v)) := by
  obtain ⟨u, v, huv⟩ := exists_not_isDesignated_assertion (L := BelnapM0)
  exact fun h ↦ huv (h u v)

/-- Axiom reductio `imp (imp u (neg u)) (neg u)` is not universally designated on
`BradyDepthMatrix BelnapM0`. -/
theorem not_forall_isDesignated_reductio_belnapM0 :
    ¬ ∀ u : BradyDepthMatrix BelnapM0, IsDesignated (imp (imp u (neg u)) (neg u)) := by
  obtain ⟨u, hu⟩ := exists_not_isDesignated_reductio (L := BelnapM0)
  exact fun h ↦ hu (h u)

end DeMorganMonoid
end BradyDepthMatrix
