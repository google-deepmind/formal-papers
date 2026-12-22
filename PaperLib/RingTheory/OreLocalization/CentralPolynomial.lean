module

public import PaperLib.RingTheory.Ideal.CompletelyPrime
public import PaperLib.RingTheory.OreLocalization.CentralSubmonoid
public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Analysis.Quaternion

import PaperLib.Algebra.Algebra.WordFiltration.Noetherian
import Mathlib.Algebra.GroupWithZero.Conj
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Finset.NoncommProd
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Central-Variable Polynomial Evaluation, Product Formula, Hilbert Basis, and Left Ore Fractions

This module develops the evaluation theory, generalized remainder theorem, twisted product formula,
Galois correspondence, noncommutative Hilbert basis theorem, and Goldie left Ore division ring of
fractions for polynomial rings `AddMonoidAlgebra R (σ →₀ ℕ)` in central indeterminates over
associative noncommutative rings `R` and division rings `K`, building on Mathlib's `IsDomain`
instance and `PaperLib.Polynomial.isNoetherianRing_of_ring` from
`PaperLib.Algebra.Algebra.WordFiltration.Noetherian`.

## Main declarations

* `AddMonoidAlgebra.centralX`, `AddMonoidAlgebra.centralX_mem_center`,
  `AddMonoidAlgebra.centralX_commute`: central indeterminates $X_s$ in
  `AddMonoidAlgebra R (σ →₀ ℕ)`.
* `AddMonoidAlgebra.commPointSet`, `AddMonoidAlgebra.commConj`,
  `AddMonoidAlgebra.commConj_mem_commPointSet`: the commuting locus $R^\sigma_c$ and its invariance
  under coordinatewise conjugation $b p b^{-1}$ over division rings.
* `AddMonoidAlgebra.commMonomialEval`, `AddMonoidAlgebra.commEval`,
  `AddMonoidAlgebra.sub_commEval_mem_spanCentralXSubSingleZero`,
  `AddMonoidAlgebra.commEval_eq_iff_sub_mem_spanCentralXSubSingleZero`: left evaluation at
  commuting points and the generalized left-ideal remainder theorem.
* `AddMonoidAlgebra.commEval_mul_eq_zero_of_eq_zero`,
  `AddMonoidAlgebra.commEval_mul_eq_commEval_mul_single_zero`,
  `AddMonoidAlgebra.commEval_mul_single_zero_eq_commConj`, `AddMonoidAlgebra.commEval_mul`,
  `AddMonoidAlgebra.commEval_mul_of_ne_zero`,
  `AddMonoidAlgebra.commEval_mul_single_zero_mul_eq_of_commute`,
  `AddMonoidAlgebra.commEval_single_zero_mul_pow_eq_of_commute`: the twisted product formula over
  rings and division rings, together with fixed-point conjugation invariance for commuting shifts.
* `AddMonoidAlgebra.commZeroLocus`, `AddMonoidAlgebra.commVanishingIdeal`,
  `AddMonoidAlgebra.subset_commZeroLocus_iff_le_commVanishingIdeal`: commuting zero loci,
  vanishing left ideals, and Galois identities.
* `AddMonoidAlgebra.isNoetherianRing`, `AddMonoidAlgebra.isLeftOreDomain_polynomial`,
  `AddMonoidAlgebra.isLeftOreDomain`, `AddMonoidAlgebra.oreSetNonZeroDivisors`: multivariate
  noncommutative Hilbert basis theorem, left Ore persistence, and Goldie division ring of fractions.
* `AddMonoidAlgebra.vecCons_i_i_mem_commPointSet`,
  `AddMonoidAlgebra.vecCons_i_j_notMem_commPointSet`,
  `AddMonoidAlgebra.exists_commEval_mul_ne_commEval_commConj`,
  `AddMonoidAlgebra.not_isTwoSided_commVanishingIdeal_singleton_i`: concrete quaternionic
  separating witnesses in $\mathbb{H}[x]$ and $\mathbb{H}[x, y]$.

## References

* Masood Aryapoor, *Hilbert's Nullstellensatz over quaternions*, arXiv:2312.10799 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped nonZeroDivisors Quaternion

namespace AddMonoidAlgebra

/-! ### Central Indeterminates and Commuting Point Sets -/

section CentralIndeterminates

variable (R : Type*) [Semiring R] {σ : Type*}

/-- The $s$-th central indeterminate $X_s = \mathrm{single}(\delta_s, 1)$ in
`AddMonoidAlgebra R (σ →₀ ℕ)`. -/
noncomputable def centralX (s : σ) : AddMonoidAlgebra R (σ →₀ ℕ) :=
  single (Finsupp.single s 1) 1

/-- Definitional unfolding of `AddMonoidAlgebra.centralX`. -/
theorem centralX_def (s : σ) :
    centralX R s = single (Finsupp.single s 1) (1 : R) :=
  rfl

/-- Variable renaming along `i : τ → σ` sends `centralX R t` to `centralX R (i t)`. -/
@[simp, grind =]
theorem finsuppRenameRingHom_centralX {τ : Type*} (i : τ → σ) (t : τ) :
    finsuppRenameRingHom R i (centralX R t) = centralX R (i t) := by
  rw [centralX_def, centralX_def, finsuppRenameRingHom_single, Finsupp.mapDomain_single]

/-- Under `finsuppOptionEquivLeft`, `centralX R none` maps to `Polynomial.X`. -/
@[simp, grind =]
theorem finsuppOptionEquivLeft_centralX_none :
    finsuppOptionEquivLeft R σ (centralX R none) = Polynomial.X :=
  finsuppOptionEquivLeft_X_none

/-- Under `finsuppOptionEquivLeft`, `centralX R (some s)` maps to `Polynomial.C (centralX R s)`. -/
@[simp, grind =]
theorem finsuppOptionEquivLeft_centralX_some (s : σ) :
    finsuppOptionEquivLeft R σ (centralX R (some s)) = Polynomial.C (centralX R s) :=
  finsuppOptionEquivLeft_X_some s

end CentralIndeterminates

section CentralIndeterminatesRing

variable {R : Type*} [Ring R] {σ : Type*}

/-- Every central indeterminate `centralX R s` lies in the center of
`AddMonoidAlgebra R (σ →₀ ℕ)`. -/
theorem centralX_mem_center (s : σ) :
    centralX R s ∈ Subring.center (AddMonoidAlgebra R (σ →₀ ℕ)) :=
  single_one_mem_center (Finsupp.single s 1)

/-- Every central indeterminate `centralX R s` commutes with every polynomial `F`. -/
theorem centralX_commute (s : σ) (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    Commute (centralX R s) F :=
  (Subring.mem_center_iff.mp (centralX_mem_center s) F).symm

/-- Every monic monomial `single m 1` commutes with every polynomial `F`. -/
theorem single_one_commute (m : σ →₀ ℕ) (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    Commute (single m (1 : R)) F :=
  (Subring.mem_center_iff.mp (single_one_mem_center m) F).symm

/-- Constant polynomials commute with monic monomials `single m 1`. -/
theorem single_zero_mul_single_one (r : R) (m : σ →₀ ℕ) :
    single (0 : σ →₀ ℕ) r * single m (1 : R) = single m r := by
  rw [single_mul_single, zero_add, mul_one]

/-- Multiplying a monic monomial on the right by a constant gives the same `single m r`. -/
theorem single_one_mul_single_zero (m : σ →₀ ℕ) (r : R) :
    single m (1 : R) * single (0 : σ →₀ ℕ) r = single m r := by
  rw [single_mul_single, add_zero, one_mul]

/-- The variable-splitting equivalence `finsuppOptionEquivLeft` intertwines
`finsuppRenameRingHom R Option.some` with `Polynomial.C`. -/
theorem finsuppOptionEquivLeft_finsuppRenameRingHom_some (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    finsuppOptionEquivLeft R σ (finsuppRenameRingHom R Option.some F) = Polynomial.C F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single m r =>
    rw [finsuppRenameRingHom_single, finsuppOptionEquivLeft_single]
    have hnone : (Finsupp.mapDomain (Option.some : σ → Option σ) m) none = 0 :=
      Finsupp.mapDomain_of_notMem_range m none (by simp)
    have hsome : (Finsupp.mapDomain (Option.some : σ → Option σ) m).some = m := by
      ext s
      rw [Finsupp.some_apply, Finsupp.mapDomain_apply_of_injective (Option.some_injective σ)]
    rw [hnone, hsome, Polynomial.monomial_zero_left]

end CentralIndeterminatesRing

section CommPointSet

/-- The commuting point locus $R^\sigma_c$ of tuples `p : σ → R` whose entries pairwise commute. -/
def commPointSet (R σ : Type*) [Mul R] : Set (σ → R) :=
  {p : σ → R | ∀ r s : σ, p r * p s = p s * p r}

/-- Definitional expansion of `AddMonoidAlgebra.commPointSet`. -/
theorem commPointSet_def (R σ : Type*) [Mul R] :
    commPointSet R σ = {p : σ → R | ∀ r s : σ, p r * p s = p s * p r} :=
  rfl

/-- Membership characterization for `AddMonoidAlgebra.commPointSet`. -/
@[simp, grind =]
theorem mem_commPointSet_iff {R σ : Type*} [Mul R] {p : σ → R} :
    p ∈ commPointSet R σ ↔ ∀ r s : σ, p r * p s = p s * p r :=
  Iff.rfl

/-- Over a commutative magma, every point lies in `commPointSet`. -/
@[simp]
theorem commPointSet_eq_univ (R σ : Type*) [CommMagma R] :
    commPointSet R σ = Set.univ := by
  ext p
  simp [mul_comm]

/-- Pulling back a commuting tuple along any map `i : τ → σ` stays in `commPointSet`. -/
theorem commPointSet_comp {R σ τ : Type*} [Mul R] {p : σ → R} (hp : p ∈ commPointSet R σ)
    (i : τ → σ) : (p ∘ i) ∈ commPointSet R τ :=
  fun r s ↦ hp (i r) (i s)

section DivisionRingConj

variable {K σ : Type*} [DivisionRing K]

/-- Coordinatewise conjugation $b p b^{-1} := (b p_s b^{-1})_{s \in \sigma}$ on tuples over a
division ring `K`. -/
def commConj (p : σ → K) (b : K) : σ → K :=
  fun s ↦ b * p s * b⁻¹

/-- Definitional expansion of `AddMonoidAlgebra.commConj`. -/
theorem commConj_def (p : σ → K) (b : K) :
    commConj p b = fun s ↦ b * p s * b⁻¹ :=
  rfl

/-- Coordinatewise formula for `AddMonoidAlgebra.commConj`. -/
@[simp, grind =]
theorem commConj_apply (p : σ → K) (b : K) (s : σ) :
    commConj p b s = b * p s * b⁻¹ :=
  rfl

/-- Conjugation by `1` is the identity on tuples. -/
@[simp]
theorem commConj_one (p : σ → K) : commConj p 1 = p := by
  ext s
  simp

/-- Conjugation respects multiplication in reverse order (`b₁ * b₂` acts as `b₁` after `b₂`). -/
theorem commConj_mul (p : σ → K) (b₁ b₂ : K) :
    commConj (commConj p b₂) b₁ = commConj p (b₁ * b₂) := by
  ext s
  simp [mul_inv_rev, mul_assoc]

/-- Coordinatewise conjugation preserves `commPointSet` for every `b : K`. -/
theorem commConj_mem_commPointSet {p : σ → K} (hp : p ∈ commPointSet K σ) (b : K) :
    commConj p b ∈ commPointSet K σ := by
  intro r s
  by_cases hb : b = 0
  · simp [hb]
  · calc
      (b * p r * b⁻¹) * (b * p s * b⁻¹)
          = b * p r * (b⁻¹ * b) * p s * b⁻¹ := by simp only [mul_assoc]
      _ = b * (p r * p s) * b⁻¹ := by simp [inv_mul_cancel₀ hb, mul_assoc]
      _ = b * (p s * p r) * b⁻¹ := by rw [hp r s]
      _ = b * p s * (b⁻¹ * b) * p r * b⁻¹ := by simp [inv_mul_cancel₀ hb, mul_assoc]
      _ = (b * p s * b⁻¹) * (b * p r * b⁻¹) := by simp only [mul_assoc]

/-- If `b ≠ 0` commutes with every coordinate `p s`, then `commConj p b = p`. -/
theorem commConj_eq_self_of_commute {p : σ → K} {b : K} (hb : b ≠ 0)
    (hcomm : ∀ s : σ, Commute b (p s)) : commConj p b = p := by
  ext s
  simp [commConj_apply, (hcomm s).eq, mul_assoc, mul_inv_cancel₀ hb]

end DivisionRingConj

end CommPointSet

/-! ### Left Evaluation, Remainder Theorem, and Product Formula -/

section EvaluationSemiring

variable {R σ : Type*} [Semiring R]

private lemma commute_pow_pow {p : σ → R} (hp : p ∈ commPointSet R σ) (r s : σ) (m n : ℕ) :
    Commute (p r ^ m) (p s ^ n) :=
  Commute.pow_right (Commute.pow_left (hp r s) m) n

/-- Evaluation of a monic monomial $X^m$ at a commuting point $p \in R^\sigma_c$, independent of
variable order via `Finset.noncommProd`. -/
noncomputable def commMonomialEval (p : σ → R) (hp : p ∈ commPointSet R σ) (m : σ →₀ ℕ) : R :=
  m.support.noncommProd (fun s ↦ p s ^ m s)
    fun s _ t _ _ ↦ Commute.pow_right (Commute.pow_left (hp s t) (m s)) (m t)

private lemma commMonomialEval_support_subset {p : σ → R} (hp : p ∈ commPointSet R σ)
    (m : σ →₀ ℕ) {S : Finset σ} (hS : m.support ⊆ S)
    (hcomm : (S : Set σ).Pairwise fun r s ↦ Commute (p r ^ m r) (p s ^ m s)) :
    S.noncommProd (fun s ↦ p s ^ m s) hcomm = commMonomialEval p hp m := by
  classical
  have hdiff : Disjoint m.support (S \ m.support) := disjoint_sdiff_self_right
  have hunion : m.support ∪ (S \ m.support) = S := Finset.union_sdiff_of_subset hS
  have h1 : S.noncommProd (fun s ↦ p s ^ m s) hcomm =
      (m.support ∪ (S \ m.support)).noncommProd (fun s ↦ p s ^ m s)
        (by rw [hunion]; exact hcomm) :=
    Finset.noncommProd_congr hunion.symm (fun _ _ ↦ rfl) _
  rw [h1, Finset.noncommProd_union_of_disjoint hdiff]
  have hzero : ∀ hc, (S \ m.support).noncommProd (fun s ↦ p s ^ m s) hc = 1 := fun _ ↦ by
    refine Finset.noncommProd_induction _ _ _ (· = 1)
      (fun a b ha hb ↦ by rw [ha, hb, mul_one]) rfl fun s hs ↦ ?_
    have hsNot : s ∉ m.support := (Finset.mem_sdiff.mp hs).2
    rw [Finsupp.notMem_support_iff.mp hsNot, pow_zero]
  rw [hzero, mul_one]
  rfl

/-- Monomial evaluation at `0 : σ →₀ ℕ` equals `1`. -/
@[simp, grind =]
theorem commMonomialEval_zero (p : σ → R) (hp : p ∈ commPointSet R σ) :
    commMonomialEval p hp 0 = 1 := by
  simp [commMonomialEval]

/-- Monomial evaluation at `Finsupp.single s n` equals `p s ^ n`. -/
@[simp, grind =]
theorem commMonomialEval_single (p : σ → R) (hp : p ∈ commPointSet R σ) (s : σ) (n : ℕ) :
    commMonomialEval p hp (Finsupp.single s n) = p s ^ n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hsup : (Finsupp.single s n).support = {s} := Finsupp.support_single s hn
    rw [commMonomialEval]
    exact (Finset.noncommProd_congr hsup (fun _ _ ↦ rfl) _).trans (by
      rw [Finset.noncommProd_singleton, Finsupp.single_eq_same])

/-- Monomial evaluation is multiplicative under addition of multi-indices. -/
@[simp, grind =]
theorem commMonomialEval_add (p : σ → R) (hp : p ∈ commPointSet R σ) (m₁ m₂ : σ →₀ ℕ) :
    commMonomialEval p hp (m₁ + m₂) = commMonomialEval p hp m₁ * commMonomialEval p hp m₂ := by
  classical
  let S : Finset σ := m₁.support ∪ m₂.support
  have hS12 : (m₁ + m₂).support ⊆ S := Finsupp.support_add
  have hc1 : (S : Set σ).Pairwise fun r s ↦ Commute (p r ^ m₁ r) (p s ^ m₁ s) :=
    fun r _ s _ _ ↦ commute_pow_pow hp r s (m₁ r) (m₁ s)
  have hc2 : (S : Set σ).Pairwise fun r s ↦ Commute (p r ^ m₂ r) (p s ^ m₂ s) :=
    fun r _ s _ _ ↦ commute_pow_pow hp r s (m₂ r) (m₂ s)
  have hc12 : (S : Set σ).Pairwise fun r s ↦ Commute (p r ^ (m₁ + m₂) r) (p s ^ (m₁ + m₂) s) :=
    fun r _ s _ _ ↦ commute_pow_pow hp r s ((m₁ + m₂) r) ((m₁ + m₂) s)
  have hc21 : (S : Set σ).Pairwise fun r s ↦ Commute (p r ^ m₂ r) (p s ^ m₁ s) :=
    fun r _ s _ _ ↦ commute_pow_pow hp r s (m₂ r) (m₁ s)
  rw [← commMonomialEval_support_subset hp (m₁ + m₂) hS12 hc12,
    ← commMonomialEval_support_subset hp m₁ Finset.subset_union_left hc1,
    ← commMonomialEval_support_subset hp m₂ Finset.subset_union_right hc2]
  have hmul : S.noncommProd (fun s ↦ p s ^ (m₁ + m₂) s) hc12 =
      S.noncommProd ((fun s ↦ p s ^ m₁ s) * (fun s ↦ p s ^ m₂ s))
        (Finset.noncommProd_mul_distrib_aux hc1 hc2 hc21) := by
    refine Finset.noncommProd_congr rfl (fun s _ ↦ ?_) _
    simp [pow_add]
  rw [hmul, Finset.noncommProd_mul_distrib _ _ hc1 hc2 hc21]

/-- Pushing forward a multi-index along `i : τ → σ` corresponds to precomposing the commuting
point by `i`. -/
theorem commMonomialEval_mapDomain {τ : Type*} (p : σ → R) (hp : p ∈ commPointSet R σ)
    (i : τ → σ) (m : τ →₀ ℕ) :
    commMonomialEval p hp (Finsupp.mapDomain i m) =
      commMonomialEval (p ∘ i) (commPointSet_comp hp i) m := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add a b m _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, commMonomialEval_add,
      commMonomialEval_add, commMonomialEval_single, commMonomialEval_single, ih]
    rfl

/-- Every coordinate `p s` commutes with `commMonomialEval p hp m`. -/
theorem commute_commMonomialEval (p : σ → R) (hp : p ∈ commPointSet R σ) (s : σ)
    (m : σ →₀ ℕ) : Commute (p s) (commMonomialEval p hp m) :=
  Finset.noncommProd_commute _ _ _ (p s) fun t _ ↦ Commute.pow_right (hp s t) (m t)

/-- Left evaluation of a polynomial $F \in R[X_\sigma]$ at a point $p \in R^\sigma$, defined by
$\sum_m F_m \prod_s p_s^{m_s}$ when $p \in R^\sigma_c$ and `0` outside the commuting locus. -/
noncomputable def commEval (p : σ → R) (F : AddMonoidAlgebra R (σ →₀ ℕ)) : R := by
  classical
  exact if hp : p ∈ commPointSet R σ then
    F.coeff.sum fun m r ↦ r * commMonomialEval p hp m
  else 0

/-- Definitional expansion of `AddMonoidAlgebra.commEval`. -/
theorem commEval_def (p : σ → R) (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    commEval p F = by
      classical
      exact if hp : p ∈ commPointSet R σ then
        F.coeff.sum fun m r ↦ r * commMonomialEval p hp m
      else 0 :=
  rfl

/-- On `commPointSet R σ`, `commEval` expands as the finite left-coefficient sum. -/
theorem commEval_of_mem {p : σ → R} (hp : p ∈ commPointSet R σ)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    commEval p F = F.coeff.sum fun m r ↦ r * commMonomialEval p hp m := by
  classical
  simp [commEval_def, hp]

/-- Outside `commPointSet`, `commEval` takes its totalized default value `0`. -/
theorem commEval_of_notMem {p : σ → R} (hp : p ∉ commPointSet R σ)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) : commEval p F = 0 := by
  classical
  simp [commEval_def, hp]

/-- Evaluation of `0` vanishes at every point. -/
@[simp, grind =]
theorem commEval_zero (p : σ → R) : commEval p (0 : AddMonoidAlgebra R (σ →₀ ℕ)) = 0 := by
  by_cases hp : p ∈ commPointSet R σ
  · rw [commEval_of_mem hp]
    simp
  · exact commEval_of_notMem hp 0

/-- Evaluation at any point is additive in the polynomial. -/
@[simp, grind =]
theorem commEval_add (p : σ → R) (F G : AddMonoidAlgebra R (σ →₀ ℕ)) :
    commEval p (F + G) = commEval p F + commEval p G := by
  by_cases hp : p ∈ commPointSet R σ
  · rw [commEval_of_mem hp, commEval_of_mem hp, commEval_of_mem hp]
    change (F.coeff + G.coeff).sum (fun m r ↦ r * commMonomialEval p hp m) = _
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _
  · simp [commEval_of_notMem hp]

/-- Evaluation at any point distributes over finite sums of polynomials. -/
theorem commEval_sum {ι : Type*} (p : σ → R) (s : Finset ι)
    (f : ι → AddMonoidAlgebra R (σ →₀ ℕ)) :
    commEval p (∑ i ∈ s, f i) = ∑ i ∈ s, commEval p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, commEval_add, ih, Finset.sum_insert hi]

/-- Evaluation of a single monomial `single m r` at a commuting point `p`. -/
@[simp, grind =]
theorem commEval_single {p : σ → R} (hp : p ∈ commPointSet R σ) (m : σ →₀ ℕ) (r : R) :
    commEval p (single m r) = r * commMonomialEval p hp m := by
  rw [commEval_of_mem hp]
  change (Finsupp.single m r).sum (fun k c ↦ c * commMonomialEval p hp k) = _
  exact Finsupp.sum_single_index (zero_mul _)

/-- Evaluation of a constant polynomial `single 0 r` at a commuting point `p` equals `r`. -/
@[grind =]
theorem commEval_single_zero {p : σ → R} (hp : p ∈ commPointSet R σ) (r : R) :
    commEval p (single (0 : σ →₀ ℕ) r) = r := by
  rw [commEval_single hp, commMonomialEval_zero, mul_one]

/-- Evaluation of `singleZeroRingHom r` at a commuting point `p` equals `r`. -/
@[grind =]
theorem commEval_singleZeroRingHom {p : σ → R} (hp : p ∈ commPointSet R σ) (r : R) :
    commEval p (singleZeroRingHom r) = r :=
  commEval_single_zero hp r

/-- Evaluation of `1` at a commuting point `p` equals `1`. -/
@[simp, grind =]
theorem commEval_one {p : σ → R} (hp : p ∈ commPointSet R σ) :
    commEval p (1 : AddMonoidAlgebra R (σ →₀ ℕ)) = 1 := by
  rw [AddMonoidAlgebra.one_def, commEval_single_zero hp]

/-- Evaluation of the central variable `centralX R s` at a commuting point `p` equals `p s`. -/
@[simp, grind =]
theorem commEval_centralX {p : σ → R} (hp : p ∈ commPointSet R σ) (s : σ) :
    commEval p (centralX R s) = p s := by
  rw [centralX_def, commEval_single hp, commMonomialEval_single, pow_one, one_mul]

/-- Left $R$-linearity of evaluation at a commuting point. -/
@[simp, grind =]
theorem commEval_single_zero_mul {p : σ → R} (hp : p ∈ commPointSet R σ) (r : R)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    commEval p (single (0 : σ →₀ ℕ) r * F) = r * commEval p F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mul_add, commEval_add, hf, hg, commEval_add, mul_add]
  | single m c =>
    rw [single_mul_single, zero_add, commEval_single hp, commEval_single hp, mul_assoc]

/-- Left evaluation commutes with variable renaming `finsuppRenameRingHom`. -/
@[simp, grind =]
theorem commEval_finsuppRenameRingHom {τ : Type*} (i : τ → σ) {p : σ → R}
    (hp : p ∈ commPointSet R σ) (F : AddMonoidAlgebra R (τ →₀ ℕ)) :
    commEval p (finsuppRenameRingHom R i F) = commEval (p ∘ i) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, commEval_add, hf, hg, commEval_add]
  | single m r =>
    rw [finsuppRenameRingHom_single, commEval_single hp,
      commEval_single (commPointSet_comp hp i), commMonomialEval_mapDomain]

/-- Right multiplication by a monic monomial multiplies evaluation on the right. -/
theorem commEval_mul_single_one {p : σ → R} (hp : p ∈ commPointSet R σ)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) (m : σ →₀ ℕ) :
    commEval p (F * single m (1 : R)) = commEval p F * commMonomialEval p hp m := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, commEval_add, hf, hg, commEval_add, add_mul]
  | single k c =>
    rw [single_mul_single, mul_one, commEval_single hp, commEval_single hp,
      commMonomialEval_add, mul_assoc]

end EvaluationSemiring

section EvaluationRing

variable {R σ : Type*} [Ring R]

/-- Evaluation at any point preserves negation. -/
@[simp, grind =]
theorem commEval_neg (p : σ → R) (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    commEval p (-F) = -commEval p F :=
  eq_neg_of_add_eq_zero_left <| by rw [← commEval_add, neg_add_cancel, commEval_zero]

/-- Evaluation at any point preserves subtraction. -/
@[simp, grind =]
theorem commEval_sub (p : σ → R) (F G : AddMonoidAlgebra R (σ →₀ ℕ)) :
    commEval p (F - G) = commEval p F - commEval p G := by
  rw [sub_eq_add_neg, commEval_add, commEval_neg, ← sub_eq_add_neg]

/-- Evaluation at `p ∈ R^\sigma_c` vanishes on `F * (centralX R s - single 0 (p s))`. -/
@[simp]
theorem commEval_mul_centralX_sub_single_zero {p : σ → R} (hp : p ∈ commPointSet R σ)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) (s : σ) :
    commEval p (F * (centralX R s - single (0 : σ →₀ ℕ) (p s))) = 0 := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, commEval_add, hf, hg, add_zero]
  | single m r =>
    rw [mul_sub, commEval_sub, centralX_def, single_mul_single, mul_one, single_mul_single,
      add_zero, commEval_single hp, commEval_single hp, commMonomialEval_add,
      commMonomialEval_single, pow_one, mul_assoc, (commute_commMonomialEval p hp s m).eq,
      sub_self]

end EvaluationRing

/-- The point left ideal $L_p = \sum_{s \in \sigma} R[X_\sigma](X_s - C(p_s))$. -/
noncomputable def spanCentralXSubSingleZero (R : Type*) [Ring R] {σ : Type*} (p : σ → R) :
    Ideal (AddMonoidAlgebra R (σ →₀ ℕ)) :=
  Ideal.span (Set.range fun s : σ ↦ centralX R s - single (0 : σ →₀ ℕ) (p s))

section EvaluationRingRemainder

variable {R σ : Type*} [Ring R]

/-- Every left multiple of an element of `spanCentralXSubSingleZero R p` vanishes at
`p ∈ R^\sigma_c`. -/
theorem commEval_mul_eq_zero_of_mem_spanCentralXSubSingleZero {p : σ → R}
    (hp : p ∈ commPointSet R σ) (Q : AddMonoidAlgebra R (σ →₀ ℕ))
    {H : AddMonoidAlgebra R (σ →₀ ℕ)} (hH : H ∈ spanCentralXSubSingleZero R p) :
    commEval p (Q * H) = 0 := by
  rw [spanCentralXSubSingleZero] at hH
  revert Q
  refine Submodule.span_induction ?_ (fun Q ↦ by simp) ?_ ?_ hH
  · rintro y ⟨s, rfl⟩ Q
    exact commEval_mul_centralX_sub_single_zero hp Q s
  · intro a b _ _ ha hb Q
    rw [mul_add, commEval_add, ha Q, hb Q, add_zero]
  · intro R' f _ hf Q
    rw [smul_eq_mul, ← mul_assoc]
    exact hf (Q * R')

/-- Every polynomial in `spanCentralXSubSingleZero R p` vanishes at `p ∈ R^\sigma_c`. -/
theorem commEval_eq_zero_of_mem_spanCentralXSubSingleZero {p : σ → R} (hp : p ∈ commPointSet R σ)
    {H : AddMonoidAlgebra R (σ →₀ ℕ)} (hH : H ∈ spanCentralXSubSingleZero R p) :
    commEval p H = 0 := by
  simpa using commEval_mul_eq_zero_of_mem_spanCentralXSubSingleZero hp 1 hH

private lemma single_one_sub_commMonomialEval_mem_span {p : σ → R} (hp : p ∈ commPointSet R σ)
    (m : σ →₀ ℕ) :
    single m (1 : R) - single (0 : σ →₀ ℕ) (commMonomialEval p hp m) ∈
      spanCentralXSubSingleZero R p := by
  induction m using Finsupp.induction with
  | zero =>
    rw [commMonomialEval_zero, sub_self]
    exact Submodule.zero_mem _
  | single_add a b m _ hb ih =>
    clear hb
    induction b with
    | zero =>
      rw [Finsupp.single_zero, zero_add]
      exact ih
    | succ b ihb =>
      have hsplit : Finsupp.single a (b + 1) + m =
          (m + Finsupp.single a b) + Finsupp.single a 1 := by
        rw [add_comm (Finsupp.single a (b + 1)) m, add_assoc, ← Finsupp.single_add]
      rw [hsplit]
      have hterm1 : single (m + Finsupp.single a b) (1 : R) *
          (centralX R a - single (0 : σ →₀ ℕ) (p a)) ∈ spanCentralXSubSingleZero R p :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
      have hterm2 : single (0 : σ →₀ ℕ) (p a) *
          (single (m + Finsupp.single a b) (1 : R) -
            single (0 : σ →₀ ℕ) (commMonomialEval p hp (m + Finsupp.single a b))) ∈
          spanCentralXSubSingleZero R p :=
        Ideal.mul_mem_left _ _ (add_comm (Finsupp.single a b) m ▸ ihb)
      have hsum := Ideal.add_mem _ hterm1 hterm2
      have hcomm : single (m + Finsupp.single a b) (1 : R) * single (0 : σ →₀ ℕ) (p a) =
          single (0 : σ →₀ ℕ) (p a) * single (m + Finsupp.single a b) (1 : R) := by
        rw [single_one_mul_single_zero, single_zero_mul_single_one]
      have hev_comm :
          commMonomialEval p hp ((m + Finsupp.single a b) + Finsupp.single a 1) =
            p a * commMonomialEval p hp (m + Finsupp.single a b) := by
        rw [commMonomialEval_add, commMonomialEval_single, pow_one,
          (commute_commMonomialEval p hp a (m + Finsupp.single a b)).eq]
      have hid : single (m + Finsupp.single a b) (1 : R) *
            (centralX R a - single (0 : σ →₀ ℕ) (p a)) +
          single (0 : σ →₀ ℕ) (p a) *
            (single (m + Finsupp.single a b) (1 : R) -
              single (0 : σ →₀ ℕ) (commMonomialEval p hp (m + Finsupp.single a b))) =
          single ((m + Finsupp.single a b) + Finsupp.single a 1) (1 : R) -
            single (0 : σ →₀ ℕ)
              (commMonomialEval p hp ((m + Finsupp.single a b) + Finsupp.single a 1)) := by
        rw [hev_comm]
        simp only [mul_sub, centralX_def, single_mul_single, zero_add, add_zero, mul_one, hcomm]
        abel
      rwa [hid] at hsum

/-- **Generalized remainder theorem.** For any ring `R`, commuting point `p ∈ R^\sigma_c`, and
polynomial `F`, we have `F - C(F(p)) ∈ spanCentralXSubSingleZero R p`. -/
theorem sub_commEval_mem_spanCentralXSubSingleZero {p : σ → R} (hp : p ∈ commPointSet R σ)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    F - single (0 : σ →₀ ℕ) (commEval p F) ∈ spanCentralXSubSingleZero R p := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [commEval_add, single_add]
    have heq : f + g - (single (0 : σ →₀ ℕ) (commEval p f) +
        single (0 : σ →₀ ℕ) (commEval p g)) =
        (f - single 0 (commEval p f)) + (g - single 0 (commEval p g)) := by abel
    rw [heq]
    exact Ideal.add_mem _ hf hg
  | single m r =>
    have hmul := Ideal.mul_mem_left (spanCentralXSubSingleZero R p)
      (single (0 : σ →₀ ℕ) r) (single_one_sub_commMonomialEval_mem_span hp m)
    rw [mul_sub, single_zero_mul_single_one, single_mul_single, zero_add] at hmul
    simpa [hp] using hmul

/-- **Uniqueness of left evaluation.** For `p ∈ R^\sigma_c` and `a : R`,
`F - C(a) ∈ spanCentralXSubSingleZero R p ↔ a = F.commEval p`. -/
theorem commEval_eq_iff_sub_mem_spanCentralXSubSingleZero {p : σ → R} (hp : p ∈ commPointSet R σ)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) (a : R) :
    F - single (0 : σ →₀ ℕ) a ∈ spanCentralXSubSingleZero R p ↔ a = commEval p F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sub_commEval_mem_spanCentralXSubSingleZero hp F⟩
  have hev := commEval_eq_zero_of_mem_spanCentralXSubSingleZero hp h
  rw [commEval_sub, commEval_single_zero hp] at hev
  exact (eq_of_sub_eq_zero hev).symm

/-- Generalized product reduction over an arbitrary ring `R`:
`(F * G)(p) = (F * C(G(p)))(p)` for all `p ∈ R^\sigma_c`. -/
theorem commEval_mul_eq_commEval_mul_single_zero {p : σ → R} (hp : p ∈ commPointSet R σ)
    (F G : AddMonoidAlgebra R (σ →₀ ℕ)) :
    commEval p (F * G) = commEval p (F * single (0 : σ →₀ ℕ) (commEval p G)) := by
  have hmem := sub_commEval_mem_spanCentralXSubSingleZero hp G
  have h0 := commEval_mul_eq_zero_of_mem_spanCentralXSubSingleZero hp F hmem
  rw [mul_sub, commEval_sub] at h0
  exact sub_eq_zero.mp h0

/-- Over an arbitrary ring `R`, if `G(p) = 0` at `p ∈ R^\sigma_c`, then `(F * G)(p) = 0`. -/
theorem commEval_mul_eq_zero_of_eq_zero {p : σ → R} (hp : p ∈ commPointSet R σ)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) {G : AddMonoidAlgebra R (σ →₀ ℕ)} (hG : commEval p G = 0) :
    commEval p (F * G) = 0 := by
  rw [commEval_mul_eq_commEval_mul_single_zero hp, hG, single_zero, mul_zero, commEval_zero]

end EvaluationRingRemainder

section ProductFormulaDivisionRing

variable {K σ : Type*} [DivisionRing K]

private lemma commMonomialEval_commConj (p : σ → K) (hp : p ∈ commPointSet K σ) {b : K}
    (hb : b ≠ 0) (m : σ →₀ ℕ) :
    commMonomialEval (commConj p b) (commConj_mem_commPointSet hp b) m =
      b * commMonomialEval p hp m * b⁻¹ := by
  induction m using Finsupp.induction with
  | zero => simp [hb]
  | single_add a n m _ _ ih =>
    have hpow : (b * p a * b⁻¹) ^ n = b * p a ^ n * b⁻¹ := by
      simpa [inv_inv] using GroupWithZero.conj_pow₀ (s := n) (d := p a) (inv_ne_zero hb)
    rw [commMonomialEval_add, commMonomialEval_add, commMonomialEval_single,
      commMonomialEval_single, commConj_apply, hpow, ih]
    simp [hb, mul_assoc]

/-- Evaluating a scalar-right-multiplied polynomial `F * C(b)` at `p ∈ K^\sigma_c` for `b ≠ 0`
gives `F(b p b⁻¹) * b`. -/
theorem commEval_mul_single_zero_eq_commConj {p : σ → K} (hp : p ∈ commPointSet K σ)
    (F : AddMonoidAlgebra K (σ →₀ ℕ)) {b : K} (hb : b ≠ 0) :
    commEval p (F * single (0 : σ →₀ ℕ) b) =
      commEval (commConj p b) F * b := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, commEval_add, hf, hg, commEval_add, add_mul]
  | single m r =>
    rw [single_mul_single, add_zero, commEval_single hp,
      commEval_single (commConj_mem_commPointSet hp b), commMonomialEval_commConj p hp hb m]
    simp [hb, mul_assoc]

/-- Nonzero product formula over a division ring `K`. -/
theorem commEval_mul_of_ne_zero {p : σ → K} (hp : p ∈ commPointSet K σ)
    (F : AddMonoidAlgebra K (σ →₀ ℕ)) {G : AddMonoidAlgebra K (σ →₀ ℕ)}
    (hG : commEval p G ≠ 0) :
    commEval p (F * G) = commEval (commConj p (commEval p G)) F * commEval p G := by
  rw [commEval_mul_eq_commEval_mul_single_zero hp F G,
    commEval_mul_single_zero_eq_commConj hp F hG]

/-- **Repaired twisted product formula** over a division ring `K`: for all `F, G ∈ K[X_\sigma]`
and `p ∈ K^\sigma_c`, `(F * G)(p)` is `0` if `G(p) = 0`, and `F(G(p) p G(p)⁻¹) * G(p)` if
`G(p) ≠ 0`. -/
theorem commEval_mul [DecidableEq K] {p : σ → K} (hp : p ∈ commPointSet K σ)
    (F G : AddMonoidAlgebra K (σ →₀ ℕ)) :
    commEval p (F * G) =
      if commEval p G = 0 then 0
      else commEval (commConj p (commEval p G)) F * commEval p G := by
  split_ifs with hG
  · exact commEval_mul_eq_zero_of_eq_zero hp F hG
  · exact commEval_mul_of_ne_zero hp F hG

/-- Multiplication formula when `b * G(p)` commutes with every coordinate `p s`:
`(F * (C(b) * G))(p) = F(p) * (b * G(p))`. -/
theorem commEval_mul_single_zero_mul_eq_of_commute {p : σ → K} (hp : p ∈ commPointSet K σ)
    (F G : AddMonoidAlgebra K (σ →₀ ℕ)) {b : K}
    (hcomm : ∀ s : σ, Commute (b * commEval p G) (p s)) :
    commEval p (F * (single (0 : σ →₀ ℕ) b * G)) = commEval p F * (b * commEval p G) := by
  by_cases h0 : b * commEval p G = 0
  · have hG : commEval p (single (0 : σ →₀ ℕ) b * G) = 0 := by
      rw [commEval_single_zero_mul hp, h0]
    rw [commEval_mul_eq_zero_of_eq_zero hp F hG, h0, mul_zero]
  · have hG : commEval p (single (0 : σ →₀ ℕ) b * G) ≠ 0 := by
      rwa [commEval_single_zero_mul hp]
    rw [commEval_mul_of_ne_zero hp F hG, commEval_single_zero_mul hp,
      commConj_eq_self_of_commute h0 hcomm]

/-- Left-inverse shift identity for commuting evaluation of products: when `a = G(p)⁻¹` and
`G(p) ≠ 0`, `commEval p (H * (single 0 a * G)) = commEval p H`. -/
theorem commEval_mul_inv_mul_eq {p : σ → K} (hp : p ∈ commPointSet K σ)
    (H : AddMonoidAlgebra K (σ →₀ ℕ)) {G : AddMonoidAlgebra K (σ →₀ ℕ)}
    (hG : commEval p G ≠ 0) :
    commEval p (H * (single (0 : σ →₀ ℕ) (commEval p G)⁻¹ * G)) = commEval p H := by
  rw [commEval_mul_single_zero_mul_eq_of_commute hp H G fun s ↦ ?_,
    inv_mul_cancel₀ hG, mul_one]
  rw [inv_mul_cancel₀ hG]
  exact Commute.one_left (p s)

/-- Power evaluation identity `(C(b) * G)^N(p) = (b * G(p))^N` whenever `b * G(p)` commutes with
every coordinate `p s`. -/
@[simp]
theorem commEval_single_zero_mul_pow_eq_of_commute {p : σ → K} (hp : p ∈ commPointSet K σ)
    (G : AddMonoidAlgebra K (σ →₀ ℕ)) {b : K}
    (hcomm : ∀ s : σ, Commute (b * commEval p G) (p s)) (N : ℕ) :
    commEval p ((single (0 : σ →₀ ℕ) b * G) ^ N) = (b * commEval p G) ^ N := by
  induction N with
  | zero => simp [hp]
  | succ N ih =>
    rw [pow_succ, pow_succ, commEval_mul_single_zero_mul_eq_of_commute hp _ G hcomm, ih]

end ProductFormulaDivisionRing

/-! ### Commuting Zero Loci and Vanishing Left Ideals -/

section ZeroLocusAndVanishingIdeal

/-- The commuting zero locus $\mathcal{V}_c(S) = \{p \in R^\sigma_c \mid \forall F \in S,\,
F(p) = 0\}$. -/
def commZeroLocus (R : Type*) [Ring R] {σ : Type*}
    (S : Set (AddMonoidAlgebra R (σ →₀ ℕ))) : Set (σ → R) :=
  {p : σ → R | p ∈ commPointSet R σ ∧ ∀ F ∈ S, commEval p F = 0}

/-- Definitional expansion of `AddMonoidAlgebra.commZeroLocus`. -/
theorem commZeroLocus_def (R : Type*) [Ring R] {σ : Type*}
    (S : Set (AddMonoidAlgebra R (σ →₀ ℕ))) :
    commZeroLocus R S = {p : σ → R | p ∈ commPointSet R σ ∧ ∀ F ∈ S, commEval p F = 0} :=
  rfl

variable {R σ : Type*} [Ring R]

/-- Membership characterization for `AddMonoidAlgebra.commZeroLocus`. -/
@[simp, grind =]
theorem mem_commZeroLocus_iff {S : Set (AddMonoidAlgebra R (σ →₀ ℕ))} {p : σ → R} :
    p ∈ commZeroLocus R S ↔ p ∈ commPointSet R σ ∧ ∀ F ∈ S, commEval p F = 0 :=
  Iff.rfl

/-- Every point of `commZeroLocus R S` lies in `commPointSet R σ`. -/
theorem commZeroLocus_subset_commPointSet (S : Set (AddMonoidAlgebra R (σ →₀ ℕ))) :
    commZeroLocus R S ⊆ commPointSet R σ :=
  fun _ hp ↦ hp.1

/-- The zero ideal cuts out `commPointSet R σ`. -/
theorem commZeroLocus_bot :
    commZeroLocus R ((⊥ : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))) :
      Set (AddMonoidAlgebra R (σ →₀ ℕ))) = commPointSet R σ := by
  ext p
  simp

/-- Over a nontrivial ring `R`, the unit ideal has empty commuting zero locus. -/
theorem commZeroLocus_top [Nontrivial R] :
    commZeroLocus R ((⊤ : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))) :
      Set (AddMonoidAlgebra R (σ →₀ ℕ))) = ∅ := by
  ext p
  simp only [mem_commZeroLocus_iff, SetLike.mem_coe, Submodule.mem_top, forall_const,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hp h
  have h1 := h 1
  rw [commEval_one hp] at h1
  exact one_ne_zero h1

/-- `commZeroLocus` reverses inclusions. -/
theorem commZeroLocus_anti {S T : Set (AddMonoidAlgebra R (σ →₀ ℕ))} (h : S ⊆ T) :
    commZeroLocus R T ⊆ commZeroLocus R S :=
  fun _ hp ↦ ⟨hp.1, fun F hF ↦ hp.2 F (h hF)⟩

/-- `commZeroLocus` turns ideal suprema into intersections. -/
@[simp]
theorem commZeroLocus_sup (I J : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))) :
    commZeroLocus R ((I ⊔ J : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))) :
      Set (AddMonoidAlgebra R (σ →₀ ℕ))) =
      commZeroLocus R (I : Set _) ∩ commZeroLocus R (J : Set _) := by
  ext p
  simp only [mem_commZeroLocus_iff, SetLike.mem_coe, Submodule.mem_sup, Set.mem_inter_iff]
  constructor
  · intro ⟨hp, h⟩
    exact ⟨⟨hp, fun F hF ↦ h F ⟨F, hF, 0, J.zero_mem, add_zero F⟩⟩,
      ⟨hp, fun G hG ↦ h G ⟨0, I.zero_mem, G, hG, zero_add G⟩⟩⟩
  · rintro ⟨⟨hp, hI⟩, ⟨_, hJ⟩⟩
    refine ⟨hp, ?_⟩
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [commEval_add, hI f hf, hJ g hg, add_zero]

/-- The commuting vanishing left ideal $\mathcal{I}_c(U)$ of polynomials vanishing at every point
of $U \cap R^\sigma_c$. -/
noncomputable def commVanishingIdeal (U : Set (σ → R)) :
    Ideal (AddMonoidAlgebra R (σ →₀ ℕ)) where
  carrier := {F : AddMonoidAlgebra R (σ →₀ ℕ) |
    ∀ p ∈ U, p ∈ commPointSet R σ → commEval p F = 0}
  zero_mem' p _ _ := commEval_zero p
  add_mem' ha hb p hpU hp := by rw [commEval_add, ha p hpU hp, hb p hpU hp, add_zero]
  smul_mem' Q F hF p hpU hp := by
    rw [smul_eq_mul]
    exact commEval_mul_eq_zero_of_eq_zero hp Q (hF p hpU hp)

/-- Membership characterization for `AddMonoidAlgebra.commVanishingIdeal`. -/
@[simp, grind =]
theorem mem_commVanishingIdeal_iff {U : Set (σ → R)} {F : AddMonoidAlgebra R (σ →₀ ℕ)} :
    F ∈ commVanishingIdeal U ↔ ∀ p ∈ U, p ∈ commPointSet R σ → commEval p F = 0 :=
  Iff.rfl

/-- `commVanishingIdeal` reverses inclusions. -/
theorem commVanishingIdeal_anti {U V : Set (σ → R)} (h : U ⊆ V) :
    commVanishingIdeal V ≤ commVanishingIdeal U :=
  fun _ hF p hpU hp ↦ hF p (h hpU) hp

/-- The vanishing ideal of `∅` is `⊤`. -/
@[simp]
theorem commVanishingIdeal_empty :
    commVanishingIdeal (∅ : Set (σ → R)) = ⊤ := by
  ext F
  simp

/-- The vanishing ideal of a union equals the intersection of the vanishing ideals. -/
@[simp]
theorem commVanishingIdeal_union (U V : Set (σ → R)) :
    commVanishingIdeal (U ∪ V) = commVanishingIdeal U ⊓ commVanishingIdeal V := by
  ext F
  simp [or_imp, forall_and]

/-- Antitone Galois equivalence between subsets `U ⊆ commPointSet R σ` and left ideals
`I : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))`. -/
theorem subset_commZeroLocus_iff_le_commVanishingIdeal {U : Set (σ → R)}
    (hU : U ⊆ commPointSet R σ) {I : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))} :
    U ⊆ commZeroLocus R (I : Set _) ↔ I ≤ commVanishingIdeal U := by
  refine ⟨fun h F hF p hpU _ ↦ (h hpU).2 F hF, fun h p hpU ↦ ⟨hU hpU, fun F hF ↦ ?_⟩⟩
  exact (h hF) p hpU (hU hpU)

/-- `commZeroLocus` turns arbitrary nonempty ideal suprema into intersections. -/
@[simp]
theorem commZeroLocus_iSup {ι : Type*} [Nonempty ι]
    (I : ι → Ideal (AddMonoidAlgebra R (σ →₀ ℕ))) :
    commZeroLocus R ((⨆ i, I i : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))) :
      Set (AddMonoidAlgebra R (σ →₀ ℕ))) =
      ⋂ i, commZeroLocus R (I i : Set (AddMonoidAlgebra R (σ →₀ ℕ))) := by
  refine le_antisymm (Set.subset_iInter fun i ↦ commZeroLocus_anti (le_iSup I i)) ?_
  have hsub : (⋂ i, commZeroLocus R (I i : Set (AddMonoidAlgebra R (σ →₀ ℕ)))) ⊆
      commPointSet R σ :=
    Set.iInter_subset_of_subset (Classical.arbitrary ι) (commZeroLocus_subset_commPointSet _)
  rw [subset_commZeroLocus_iff_le_commVanishingIdeal hsub, iSup_le_iff]
  intro i
  rw [← subset_commZeroLocus_iff_le_commVanishingIdeal hsub]
  exact Set.iInter_subset _ i

/-- Every ideal is contained in `commVanishingIdeal (commZeroLocus R I)`. -/
theorem le_commVanishingIdeal_commZeroLocus (I : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))) :
    I ≤ commVanishingIdeal (commZeroLocus R (I : Set _)) :=
  (subset_commZeroLocus_iff_le_commVanishingIdeal (commZeroLocus_subset_commPointSet _)).mp
    Set.Subset.rfl

/-- Triple closure identity `commZeroLocus R (commVanishingIdeal (commZeroLocus R I)) =
commZeroLocus R I`. -/
@[simp]
theorem commZeroLocus_commVanishingIdeal_commZeroLocus
    (I : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))) :
    commZeroLocus R (commVanishingIdeal (commZeroLocus R (I : Set (AddMonoidAlgebra R (σ →₀ ℕ)))) :
        Set (AddMonoidAlgebra R (σ →₀ ℕ))) =
      commZeroLocus R (I : Set (AddMonoidAlgebra R (σ →₀ ℕ))) :=
  le_antisymm (commZeroLocus_anti (le_commVanishingIdeal_commZeroLocus I))
    fun p hp ↦ ⟨hp.1, fun _ hF ↦ hF p hp hp.1⟩

end ZeroLocusAndVanishingIdeal

/-! ### Noncommutative Hilbert Basis Theorem, Left Ore Persistence, and Goldie Quotients -/

section HilbertBasisAndOre

private lemma isNoetherianRing_of_divisionRing {K : Type*} [DivisionRing K] :
    IsNoetherianRing K :=
  (_root_.isNoetherianRing_iff_ideal_fg K).mpr fun I ↦
    (Ideal.eq_bot_or_top I).elim (fun h ↦ h ▸ ⟨∅, by simp⟩) fun h ↦ h ▸ ⟨{1}, by simp⟩

private noncomputable def finsuppMapDomainAddEquiv {τ σ : Type*} (e : τ ≃ σ) :
    (τ →₀ ℕ) ≃+ (σ →₀ ℕ) where
  toFun := Finsupp.mapDomain e
  invFun := Finsupp.mapDomain e.symm
  left_inv m := by rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  right_inv m := by rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  map_add' _ _ := Finsupp.mapDomain_add

/-- **Noncommutative multivariate Hilbert basis theorem:** if `R` is left Noetherian and `σ` is
finite, then `AddMonoidAlgebra R (σ →₀ ℕ)` is left Noetherian. -/
theorem isNoetherianRing {R σ : Type*} [Ring R] [Finite σ] [IsNoetherianRing R] :
    IsNoetherianRing (AddMonoidAlgebra R (σ →₀ ℕ)) := by
  induction σ using Finite.induction_empty_option with
  | @of_equiv α β e h =>
    have : IsNoetherianRing (AddMonoidAlgebra R (α →₀ ℕ)) := h
    exact isNoetherianRing_of_ringEquiv (AddMonoidAlgebra R (α →₀ ℕ))
      (AddMonoidAlgebra.mapDomainRingEquiv R (finsuppMapDomainAddEquiv e))
  | h_empty =>
    exact isNoetherianRing_of_ringEquiv R (finsuppIsEmptyRingEquiv R PEmpty).symm
  | @h_option α _ ih =>
    have : IsNoetherianRing (AddMonoidAlgebra R (α →₀ ℕ)) := ih
    have : IsNoetherianRing (Polynomial (AddMonoidAlgebra R (α →₀ ℕ))) :=
      PaperLib.Polynomial.isNoetherianRing_of_ring
    exact isNoetherianRing_of_ringEquiv (Polynomial (AddMonoidAlgebra R (α →₀ ℕ)))
      (finsuppOptionEquivLeft R α).symm

/-- **Univariate left Ore persistence:** if `R` is a left Ore domain, then `Polynomial R` is a
left Ore domain. -/
theorem isLeftOreDomain_polynomial {R : Type*} [Ring R] (hR : IsLeftOreDomain R) :
    IsLeftOreDomain (Polynomial R) := by
  classical
  have : IsDomain R := hR.toIsDomain
  let _ : OreLocalization.OreSet R⁰ := hR.oreSetNonZeroDivisors
  let K := GoldieQuotient R
  let ι : R →+* K := OreLocalization.numeratorRingHom
  have hloc : OreLocalization.IsLeftOreLocalization R⁰ ι :=
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom
  have : IsNoetherianRing K := isNoetherianRing_of_divisionRing
  have : IsNoetherianRing (Polynomial K) := PaperLib.Polynomial.isNoetherianRing_of_ring
  have hK : IsLeftOreDomain (Polynomial K) := IsNoetherianRing.isLeftOreDomain
  refine isLeftOreDomain_iff_exists_mul_eq.mpr fun f g hf hg ↦ ?_
  have hinj : Function.Injective (Polynomial.mapRingHom ι) :=
    Polynomial.map_injective ι hloc.injective
  have hf' : f.map ι ≠ 0 := fun h0 ↦ hf (hinj (by simpa using h0))
  have hg' : g.map ι ≠ 0 := fun h0 ↦ hg (hinj (by simpa using h0))
  obtain ⟨p', q', hp', hq', hpq⟩ := hK.exists_mul_eq hf' hg'
  let S : Finset (ℕ ⊕ ℕ) := p'.support.image Sum.inl ∪ q'.support.image Sum.inr
  let w : ℕ ⊕ ℕ → K := Sum.elim p'.coeff q'.coeff
  obtain ⟨s, a, ha⟩ := hloc.exists_common_left_denom_finset S w
  let p : Polynomial R := ∑ n ∈ p'.support, Polynomial.C (a (Sum.inl n)) * Polynomial.X ^ n
  let q : Polynomial R := ∑ n ∈ q'.support, Polynomial.C (a (Sum.inr n)) * Polynomial.X ^ n
  have hp_map : p.map ι = Polynomial.C (ι s) * p' := by
    simp only [p, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow p', Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hns := ha (Sum.inl n) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))
    dsimp [w] at hns
    rw [← hns, map_mul, mul_assoc]
  have hq_map : q.map ι = Polynomial.C (ι s) * q' := by
    simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow q', Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hns := ha (Sum.inr n) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
    dsimp [w] at hns
    rw [← hns, map_mul, mul_assoc]
  have hCs : Polynomial.C (ι s) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (GoldieQuotient.numeratorRingHom_coe_ne_zero s)
  have hp0 : p ≠ 0 := by
    intro h0
    have hm : p.map ι = 0 := by rw [h0, Polynomial.map_zero]
    rw [hp_map] at hm
    exact mul_ne_zero hCs hp' hm
  have hq0 : q ≠ 0 := by
    intro h0
    have hm : q.map ι = 0 := by rw [h0, Polynomial.map_zero]
    rw [hq_map] at hm
    exact mul_ne_zero hCs hq' hm
  refine ⟨p, q, hp0, hq0, hinj ?_⟩
  change (p * f).map ι = (q * g).map ι
  rw [Polynomial.map_mul, Polynomial.map_mul, hp_map, hq_map, mul_assoc, hpq, ← mul_assoc]

private lemma isLeftOreDomain_of_finite {R σ : Type*} [Ring R] [Finite σ]
    (hR : IsLeftOreDomain R) : IsLeftOreDomain (AddMonoidAlgebra R (σ →₀ ℕ)) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e h =>
    exact (AddMonoidAlgebra.mapDomainRingEquiv R (finsuppMapDomainAddEquiv e)).isLeftOreDomain h
  | h_empty =>
    exact (finsuppIsEmptyRingEquiv R PEmpty).symm.isLeftOreDomain hR
  | h_option ih =>
    exact (finsuppOptionEquivLeft R _).symm.isLeftOreDomain (isLeftOreDomain_polynomial ih)

/-- **Multivariate left Ore persistence:** if `R` is a left Ore domain, then
`AddMonoidAlgebra R (σ →₀ ℕ)` is a left Ore domain for every index type `σ` (finite or infinite).
-/
theorem isLeftOreDomain {R σ : Type*} [Ring R] (hR : IsLeftOreDomain R) :
    IsLeftOreDomain (AddMonoidAlgebra R (σ →₀ ℕ)) := by
  have : IsDomain R := hR.toIsDomain
  refine isLeftOreDomain_iff_exists_mul_eq.mpr fun F G hF hG ↦ ?_
  obtain ⟨s, f, g, hf, hg⟩ := exists_finset_finsuppRenameRingHom_eq_pair F G
  have hinj : Function.Injective (finsuppRenameRingHom R (Subtype.val : ↥s → σ)) :=
    finsuppRenameRingHom_injective Subtype.val_injective
  have hf0 : f ≠ 0 := fun h0 ↦ hF (by rw [← hf, h0, map_zero])
  have hg0 : g ≠ 0 := fun h0 ↦ hG (by rw [← hg, h0, map_zero])
  obtain ⟨p, q, hp0, hq0, hpq⟩ :=
    (isLeftOreDomain_of_finite (σ := ↥s) hR).exists_mul_eq hf0 hg0
  refine ⟨finsuppRenameRingHom R Subtype.val p, finsuppRenameRingHom R Subtype.val q,
    fun h0 ↦ hp0 (hinj (by simpa using h0)), fun h0 ↦ hq0 (hinj (by simpa using h0)), ?_⟩
  rw [← hf, ← hg, ← map_mul, ← map_mul, hpq]

/-- Canonical `OreLocalization.OreSet` structure on `(AddMonoidAlgebra R (σ →₀ ℕ))⁰` for any
left Ore domain `R`. -/
@[instance_reducible]
noncomputable def oreSetNonZeroDivisors {R σ : Type*} [Ring R] (hR : IsLeftOreDomain R) :
    OreLocalization.OreSet (AddMonoidAlgebra R (σ →₀ ℕ))⁰ :=
  (isLeftOreDomain hR).oreSetNonZeroDivisors

end HilbertBasisAndOre

/-! ### Quaternionic Separating Witnesses -/

section QuaternionicWitnesses

private abbrev qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

private abbrev qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

private abbrev qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

private lemma qi_mul_qi : qi * qi = -1 := by ext <;> simp

private lemma qi_mul_qj : qi * qj = qk := by ext <;> simp

private lemma qj_mul_qi : qj * qi = -qk := by ext <;> simp

private lemma qi_ne_zero : qi ≠ 0 := by
  intro h
  have := congrArg (fun q : ℍ[ℝ] ↦ q.imI) h
  norm_num [qi] at this

private lemma qk_ne_neg_qk : qk ≠ -qk := by
  intro h
  have := congrArg (fun q : ℍ[ℝ] ↦ q.imK) h
  norm_num [qk] at this

private lemma qj_ne_zero : qj ≠ 0 := by
  intro h
  have := congrArg (fun q : ℍ[ℝ] ↦ q.imJ) h
  norm_num [qj] at this

private lemma qj_inv : qj⁻¹ = -qj := by
  refine inv_eq_of_mul_eq_one_left ?_
  ext <;> simp [qj]

/-- Separating witness: `(i, i)` lies in the commuting point set `commPointSet ℍ[ℝ] (Fin 2)`. -/
theorem vecCons_i_i_mem_commPointSet :
    ![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), ⟨0, 1, 0, 0⟩] ∈ commPointSet ℍ[ℝ] (Fin 2) := by
  intro r s
  fin_cases r <;> fin_cases s <;> rfl

/-- Separating witness: `(i, j)` fails to lie in `commPointSet ℍ[ℝ] (Fin 2)`. -/
theorem vecCons_i_j_notMem_commPointSet :
    ![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), ⟨0, 0, 1, 0⟩] ∉ commPointSet ℍ[ℝ] (Fin 2) := by
  intro h
  have hij := h 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij
  change qi * qj = qj * qi at hij
  rw [qi_mul_qj, qj_mul_qi] at hij
  exact qk_ne_neg_qk hij

/-- Separating witness showing that the outer factor `G(p)` in `commEval_mul` cannot be omitted:
for `F = centralX ℍ[ℝ] ()`, `G = single 0 i`, and `p = fun _ ↦ i`,
`(F * G)(p) = -1 ≠ i = F(G(p) p G(p)⁻¹)`. -/
theorem exists_commEval_mul_ne_commEval_commConj :
    ∃ (p : Unit → ℍ[ℝ]) (F G : AddMonoidAlgebra ℍ[ℝ] (Unit →₀ ℕ)),
      p ∈ commPointSet ℍ[ℝ] Unit ∧
        commEval p (F * G) ≠ commEval (commConj p (commEval p G)) F := by
  let p : Unit → ℍ[ℝ] := fun _ ↦ qi
  have hp : p ∈ commPointSet ℍ[ℝ] Unit := fun _ _ ↦ rfl
  let F : AddMonoidAlgebra ℍ[ℝ] (Unit →₀ ℕ) := centralX ℍ[ℝ] ()
  let G : AddMonoidAlgebra ℍ[ℝ] (Unit →₀ ℕ) := single 0 qi
  refine ⟨p, F, G, hp, ?_⟩
  have hG : commEval p G = qi := commEval_single_zero hp qi
  have hG0 : commEval p G ≠ 0 := hG ▸ qi_ne_zero
  have hconj : commConj p qi = p :=
    commConj_eq_self_of_commute qi_ne_zero fun _ ↦ rfl
  rw [commEval_mul_of_ne_zero hp F hG0, hG, hconj, commEval_centralX hp (), qi_mul_qi]
  intro h
  have := congrArg (fun q : ℍ[ℝ] ↦ q.re) h
  norm_num [qi] at this

/-- Separating witness: the vanishing left ideal `commVanishingIdeal {fun _ : Unit ↦ i}` in
`ℍ[ℝ][x]` is not two-sided, since `x - i` belongs to it while `(x - i) * j` does not. -/
theorem not_isTwoSided_commVanishingIdeal_singleton_i :
    ¬ (commVanishingIdeal
      ({fun _ : Unit ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ])} : Set (Unit → ℍ[ℝ]))).IsTwoSided := by
  intro htwo
  let p : Unit → ℍ[ℝ] := fun _ ↦ qi
  have hp : p ∈ commPointSet ℍ[ℝ] Unit := fun _ _ ↦ rfl
  let I := commVanishingIdeal ({p} : Set (Unit → ℍ[ℝ]))
  let f : AddMonoidAlgebra ℍ[ℝ] (Unit →₀ ℕ) := centralX ℍ[ℝ] () - single 0 qi
  have hfI : f ∈ I := by
    rw [mem_commVanishingIdeal_iff]
    rintro q rfl hq
    simp [f, p, hq]
  have hfj : f * single 0 qj ∈ I := Ideal.mul_mem_right (single 0 qj) I hfI
  have hev := (mem_commVanishingIdeal_iff.mp hfj) p rfl hp
  have hG : commEval p (single 0 qj) = qj := commEval_single_zero hp qj
  have hG0 : commEval p (single 0 qj) ≠ 0 := by rw [hG]; exact qj_ne_zero
  rw [commEval_mul_of_ne_zero hp f hG0, hG] at hev
  have hconj : commConj p qj = fun _ ↦ -qi := by
    funext ⟨⟩
    rw [commConj_apply, show p () = qi from rfl, qj_inv]
    apply QuaternionAlgebra.ext <;> simp [qi, qj]
  have hf_ev : commEval (commConj p qj) f = -qi - qi := by
    have hc : commConj p qj ∈ commPointSet ℍ[ℝ] Unit := commConj_mem_commPointSet hp qj
    rw [commEval_sub, commEval_centralX hc (), commEval_single_zero hc, hconj]
  rw [hf_ev] at hev
  have hneq : -qi - qi ≠ 0 := by
    intro h0
    have him := congrArg (fun q : ℍ[ℝ] ↦ q.imI) h0
    norm_num [qi] at him
  exact mul_ne_zero hneq qj_ne_zero hev

end QuaternionicWitnesses

end AddMonoidAlgebra
