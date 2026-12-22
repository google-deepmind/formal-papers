module

public import PaperLib.RepresentationTheory.Quiver.CompletedPath.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import Mathlib.Topology.Algebra.Ring.Ideal
public import TauCeti.RepresentationTheory.Quiver.Radical

import TauCeti.RingTheory.Jacobson.Basic

/-!
# Arrow Ideals, Adic Order, Topology, and Arrow Deconcatenation in Completed Path Algebras

For any quiver `Q` and semiring `k`, this module develops the length filtration
`arrowIdealPow k Q q` (`𝔪^q`), the arrow ideal `arrowIdeal k Q` (`𝔪`), the `ℕ∞`-valued `𝔪`-adic
order `mAdicOrder`, the non-archimedean Hausdorff `𝔪`-adic ring topology via `RingSubgroupsBasis`,
the topological closure formula `I.closure = ⨅ q, I ⊔ arrowIdealPow k Q q`, the trivial-coefficient
homomorphism and semisimple quotient `quotientArrowIdealAlgEquiv`, and the left
arrow-deconcatenation operator `tailArrow` showing `arrowIdealPow k Q q = arrowIdeal k Q ^ q` when
`Q` is finite.

## Main declarations

* `Quiver.CompletedPathAlgebra.arrowIdealPow` and `Quiver.CompletedPathAlgebra.arrowIdeal`:
  the two-sided length-filtration ideals `𝔪^q` and arrow ideal `𝔪`, with `mem_arrowIdealPow_iff`,
  `mul_mem_arrowIdealPow`, `iInf_arrowIdealPow_eq_bot`,
  `sum_vertexIdempotent_mul_mul_vertexIdempotent`, and compatibility
  `pathAlgebraToCompleted_mem_arrowIdealPow_iff`.
* `Quiver.CompletedPathAlgebra.mAdicOrder`: the `ℕ∞`-valued `𝔪`-adic order `ord_𝔪(f)` with
  `natCast_le_mAdicOrder_iff`, `mAdicOrder_eq_top_iff`, `min_le_mAdicOrder_add`,
  `mAdicOrder_add_le_mAdicOrder_mul`, `le_mAdicOrder_vertexIdempotent_mul_mul`, and basis
  evaluations.
* `Quiver.CompletedPathAlgebra.ringSubgroupsBasis_arrowIdealPow`,
  `Quiver.CompletedPathAlgebra.instTopologicalSpaceCompletedPathAlgebra`,
  `Quiver.CompletedPathAlgebra.instIsTopologicalRingCompletedPathAlgebra`,
  `Quiver.CompletedPathAlgebra.instNonarchimedeanRingCompletedPathAlgebra`,
  `Quiver.CompletedPathAlgebra.instT2SpaceCompletedPathAlgebra`, and
  `Quiver.CompletedPathAlgebra.instContinuousConstSMulCompletedPathAlgebra`: the `𝔪`-adic
  topological ring structure on `CompletedPathAlgebra k Q`, together with
  `ideal_closure_eq_iInf_sup_arrowIdealPow`, `isClosed_arrowIdealPow`, and
  `continuous_of_vanishesOn_arrowIdealPow`.
* `Quiver.CompletedPathAlgebra.trivialCoeff`, `Quiver.CompletedPathAlgebra.ker_trivialCoeff`,
  `Quiver.CompletedPathAlgebra.quotientArrowIdealAlgEquiv`,
  `Quiver.CompletedPathAlgebra.isUnit_one_add_of_mem_arrowIdeal`, and
  `Quiver.CompletedPathAlgebra.jacobson_completedPathAlgebra_eq_arrowIdeal`: the semisimple
  quotient `CompletedPathAlgebra k Q ⧸ arrowIdeal k Q ≃ₐ[k] (Q → k)` and identification of the
  Jacobson radical.
* `Quiver.CompletedPathAlgebra.tailArrow`,
  `Quiver.CompletedPathAlgebra.eq_sum_ofArrow_mul_tailArrow`,
  `Quiver.CompletedPathAlgebra.tailArrow_mul_of_mem_arrowIdeal`, and
  `Quiver.CompletedPathAlgebra.arrowIdealPow_eq_arrowIdeal_pow`: arrow deconcatenation and the
  identification `arrowIdealPow k Q q = arrowIdeal k Q ^ q` for finite quivers.
* `Quiver.CompletedPathAlgebra.arrowIdeal_oneLoop_witness`: concrete `[Nontrivial]` non-vacuity
  and closure witness on `TauCeti.Quiver.OneLoop`.

## References

* Wen Chang, QuanYu Tang, *Obstructions to Jacobi-Finiteness of Quivers with Potentials*,
  arXiv:2609.11200 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Quiver.CompletedPathAlgebra

open Filter Topology
open TauCeti (pathAlgebra)

universe u v w

/-! ### Arrow-ideal filtration and two-sided ideal structure -/

section Filtration

variable (k : Type w) (Q : Type u) [Semiring k] [Quiver.{v} Q]

/-- The `q`-th filtration ideal `𝔪^q` of `CompletedPathAlgebra k Q`, consisting of series whose
coefficients vanish on all paths of length strictly less than `q`. -/
def arrowIdealPow (q : ℕ) : Ideal (CompletedPathAlgebra k Q) where
  carrier := {f | ∀ x : TauCeti.Quiver.TotalPath Q, x.2.2.length < q → coeff x f = 0}
  zero_mem' x _ := coeff_zero x
  add_mem' {f g} hf hg x hx := by rw [coeff_add, hf x hx, hg x hx, add_zero]
  smul_mem' r f hf x hx := by
    change coeff x (r * f) = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only
    have hj : j.val ≤ x.2.2.length := Nat.lt_succ_iff.mp j.isLt
    have hlen : (x.2.2.splitRight j.val hj).2.1.length = x.2.2.length - j.val :=
      _root_.Quiver.Path.length_splitRight_fst x.2.2 j.val hj
    rw [hf ⟨x.1, (x.2.2.splitRight j.val hj).1, (x.2.2.splitRight j.val hj).2.1⟩
      (by dsimp only; omega), mul_zero]

variable {k Q}

/-- Membership in `arrowIdealPow k Q q`: every path of length `< q` carries coefficient `0`. -/
@[simp, grind =]
theorem mem_arrowIdealPow_iff {q : ℕ} {f : CompletedPathAlgebra k Q} :
    f ∈ arrowIdealPow k Q q ↔ ∀ x : TauCeti.Quiver.TotalPath Q, x.2.2.length < q → coeff x f = 0 :=
  Iff.rfl

/-- Contrapositive membership criterion for `arrowIdealPow k Q q`: every path with nonzero
coefficient has length at least `q`. -/
theorem mem_arrowIdealPow_iff' {q : ℕ} {f : CompletedPathAlgebra k Q} :
    f ∈ arrowIdealPow k Q q ↔
      ∀ x : TauCeti.Quiver.TotalPath Q, coeff x f ≠ 0 → q ≤ x.2.2.length := by
  refine ⟨fun h x hx ↦ not_lt.mp fun hlt ↦ hx (h x hlt), fun h x hlt ↦ ?_⟩
  by_contra hx
  exact absurd (h x hx) (not_le_of_gt hlt)

/-- Every filtration ideal `arrowIdealPow k Q q` is two-sided. -/
instance arrowIdealPow.instIsTwoSided (q : ℕ) : (arrowIdealPow k Q q).IsTwoSided where
  mul_mem_of_left {f} r hf := by
    rw [mem_arrowIdealPow_iff] at hf ⊢
    intro x hx
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only
    have hj : j.val ≤ x.2.2.length := Nat.lt_succ_iff.mp j.isLt
    have hlen : (x.2.2.splitRight j.val hj).2.2.length = j.val :=
      _root_.Quiver.Path.length_splitRight_snd x.2.2 j.val hj
    rw [hf ⟨(x.2.2.splitRight j.val hj).1, x.2.1, (x.2.2.splitRight j.val hj).2.2⟩
      (by dsimp only; omega), zero_mul]

/-- The zeroth filtration ideal `arrowIdealPow k Q 0` is the whole algebra `⊤`. -/
@[simp]
theorem arrowIdealPow_zero : arrowIdealPow k Q 0 = ⊤ := by
  ext f
  simp

/-- The arrow-ideal filtration `arrowIdealPow k Q` is antitone. -/
theorem arrowIdealPow_antitone : Antitone (arrowIdealPow k Q) := by
  intro p q hpq f hf x hx
  exact hf x (lt_of_lt_of_le hx hpq)

/-- Monotonicity of `arrowIdealPow` with respect to reverse exponent order. -/
theorem arrowIdealPow_le_arrowIdealPow {p q : ℕ} (hpq : q ≤ p) :
    arrowIdealPow k Q p ≤ arrowIdealPow k Q q :=
  arrowIdealPow_antitone hpq

/-- Multiplication in `CompletedPathAlgebra k Q` adds filtration levels:
`𝔪^p * 𝔪^q ⊆ 𝔪^(p + q)`. -/
theorem mul_mem_arrowIdealPow {p q : ℕ} {f g : CompletedPathAlgebra k Q}
    (hf : f ∈ arrowIdealPow k Q p) (hg : g ∈ arrowIdealPow k Q q) :
    f * g ∈ arrowIdealPow k Q (p + q) := by
  rw [mem_arrowIdealPow_iff] at hf hg ⊢
  intro x hx
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  dsimp only
  have hj : j.val ≤ x.2.2.length := Nat.lt_succ_iff.mp j.isLt
  have hlenR : (x.2.2.splitRight j.val hj).2.2.length = j.val :=
    _root_.Quiver.Path.length_splitRight_snd x.2.2 j.val hj
  have hlenL : (x.2.2.splitRight j.val hj).2.1.length = x.2.2.length - j.val :=
    _root_.Quiver.Path.length_splitRight_fst x.2.2 j.val hj
  by_cases hjp : j.val < p
  · rw [hf ⟨(x.2.2.splitRight j.val hj).1, x.2.1, (x.2.2.splitRight j.val hj).2.2⟩
      (by dsimp only; omega), zero_mul]
  · rw [hg ⟨x.1, (x.2.2.splitRight j.val hj).1, (x.2.2.splitRight j.val hj).2.1⟩
      (by dsimp only; omega), mul_zero]

/-- Ideal-level multiplicativity:
`arrowIdealPow k Q p * arrowIdealPow k Q q ≤ arrowIdealPow k Q (p + q)`. -/
theorem arrowIdealPow_mul_arrowIdealPow_le (p q : ℕ) :
    arrowIdealPow k Q p * arrowIdealPow k Q q ≤ arrowIdealPow k Q (p + q) := by
  rw [Ideal.mul_le]
  intro f hf g hg
  exact mul_mem_arrowIdealPow hf hg

/-- Powers of elements in `arrowIdealPow k Q p` climb the filtration. -/
theorem pow_mem_arrowIdealPow {p : ℕ} {f : CompletedPathAlgebra k Q}
    (hf : f ∈ arrowIdealPow k Q p) (m : ℕ) :
    f ^ m ∈ arrowIdealPow k Q (m * p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_arrowIdealPow ih hf

/-- A power of a filtration ideal lies in the corresponding scaled level. -/
theorem arrowIdealPow_pow_le (p m : ℕ) :
    arrowIdealPow k Q p ^ m ≤ arrowIdealPow k Q (m * p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Submodule.pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left ih).trans (arrowIdealPow_mul_arrowIdealPow_le (m * p) p)

/-- The intersection of all filtration ideals `arrowIdealPow k Q q` is `⊥`. -/
@[simp]
theorem iInf_arrowIdealPow_eq_bot : (⨅ q : ℕ, arrowIdealPow k Q q) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_iInf] at hf
  ext x
  rw [coeff_zero]
  exact hf (x.2.2.length + 1) x (Nat.lt_succ_self _)

/-- A basis path of length at least `q` lies in `arrowIdealPow k Q q`. -/
theorem ofPath_mem_arrowIdealPow {q : ℕ} {x : TauCeti.Quiver.TotalPath Q} (hx : q ≤ x.2.2.length) :
    (ofPath x : CompletedPathAlgebra k Q) ∈ arrowIdealPow k Q q := by
  rw [mem_arrowIdealPow_iff, ofPath_eq_single]
  intro y hy
  exact coeff_single_of_ne (fun h ↦ by subst h; omega) 1

/-- Over a nontrivial semiring, a basis path lies in `arrowIdealPow k Q q` if and only if it has
length at least `q`. -/
theorem ofPath_mem_arrowIdealPow_iff [Nontrivial k] {q : ℕ} {x : TauCeti.Quiver.TotalPath Q} :
    (ofPath x : CompletedPathAlgebra k Q) ∈ arrowIdealPow k Q q ↔ q ≤ x.2.2.length := by
  refine ⟨fun h ↦ ?_, ofPath_mem_arrowIdealPow⟩
  by_contra hlt
  have h0 := h x (Nat.lt_of_not_le hlt)
  rw [ofPath_eq_single, coeff_single_same] at h0
  exact one_ne_zero h0

/-- Every arrow element lies in `arrowIdealPow k Q 1`. -/
theorem ofArrow_mem_arrowIdealPow_one {a b : Q} (e : a ⟶ b) :
    (ofArrow e : CompletedPathAlgebra k Q) ∈ arrowIdealPow k Q 1 := by
  rw [ofArrow_eq_ofPath]
  exact ofPath_mem_arrowIdealPow (by simp)

variable (k Q) in
/-- The arrow ideal `𝔪` of `CompletedPathAlgebra k Q`: series whose coefficients vanish on all
length-zero paths. -/
def arrowIdeal : Ideal (CompletedPathAlgebra k Q) :=
  arrowIdealPow k Q 1

/-- Definitional identity identifying `arrowIdeal k Q` with `arrowIdealPow k Q 1`. -/
theorem arrowIdeal_eq_arrowIdealPow_one : arrowIdeal k Q = arrowIdealPow k Q 1 := rfl

/-- The arrow ideal `arrowIdeal k Q` is two-sided. -/
instance arrowIdeal.instIsTwoSided : (arrowIdeal k Q).IsTwoSided :=
  arrowIdealPow.instIsTwoSided 1

/-- Membership in `arrowIdeal k Q`: all length-zero paths have coefficient `0`. -/
theorem mem_arrowIdeal_iff {f : CompletedPathAlgebra k Q} :
    f ∈ arrowIdeal k Q ↔ ∀ x : TauCeti.Quiver.TotalPath Q, x.2.2.length = 0 → coeff x f = 0 := by
  simp only [arrowIdeal_eq_arrowIdealPow_one, mem_arrowIdealPow_iff, Nat.lt_one_iff]

/-- An element lies in `arrowIdeal k Q` if and only if its coefficient at every stationary path
vanishes. -/
theorem mem_arrowIdeal_iff_nil {f : CompletedPathAlgebra k Q} :
    f ∈ arrowIdeal k Q ↔ ∀ v : Q, coeff ⟨v, v, _root_.Quiver.Path.nil⟩ f = 0 := by
  rw [mem_arrowIdeal_iff]
  refine ⟨fun h v ↦ h ⟨v, v, _root_.Quiver.Path.nil⟩ rfl, fun h x hx ↦ ?_⟩
  obtain ⟨a, b, p⟩ := x
  obtain rfl : a = b := p.eq_of_length_zero hx
  obtain rfl : p = _root_.Quiver.Path.nil := p.eq_nil_of_length_zero hx
  exact h a

/-- Over a nontrivial semiring, a basis path lies in `arrowIdeal k Q` if and only if its length is
positive. -/
@[simp]
theorem ofPath_mem_arrowIdeal_iff [Nontrivial k] {x : TauCeti.Quiver.TotalPath Q} :
    (ofPath x : CompletedPathAlgebra k Q) ∈ arrowIdeal k Q ↔ 0 < x.2.2.length :=
  ofPath_mem_arrowIdealPow_iff

/-- Every arrow lies in `arrowIdeal k Q`. -/
theorem ofArrow_mem_arrowIdeal {a b : Q} (e : a ⟶ b) :
    (ofArrow e : CompletedPathAlgebra k Q) ∈ arrowIdeal k Q :=
  ofArrow_mem_arrowIdealPow_one e

/-- Over a nontrivial semiring, no vertex idempotent lies in `arrowIdeal k Q`. -/
theorem vertexIdempotent_notMem_arrowIdeal [Nontrivial k] (v : Q) :
    (vertexIdempotent k v : CompletedPathAlgebra k Q) ∉ arrowIdeal k Q := by
  intro hv
  have h0 := (mem_arrowIdeal_iff_nil.mp hv) v
  rw [vertexIdempotent_eq_single, coeff_single_same] at h0
  exact one_ne_zero h0

/-- The `q`-th power of `arrowIdeal k Q` is contained in `arrowIdealPow k Q q`. -/
theorem arrowIdeal_pow_le_arrowIdealPow (q : ℕ) :
    arrowIdeal k Q ^ q ≤ arrowIdealPow k Q q := by
  simpa only [arrowIdeal_eq_arrowIdealPow_one, mul_one] using arrowIdealPow_pow_le 1 q

/-- Cutting an element of `arrowIdealPow k Q q` by vertex idempotents stays in
`arrowIdealPow k Q q`. -/
theorem vertexIdempotent_mul_mul_vertexIdempotent_mem_arrowIdealPow {q : ℕ} (i j : Q)
    {f : CompletedPathAlgebra k Q} (hf : f ∈ arrowIdealPow k Q q) :
    vertexIdempotent k i * f * vertexIdempotent k j ∈ arrowIdealPow k Q q :=
  Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hf)

/-- Over a finite-vertex quiver, every element decomposes as the sum of its `(i, j)` vertex
corners. -/
theorem sum_vertexIdempotent_mul_mul_vertexIdempotent [Fintype Q] (f : CompletedPathAlgebra k Q) :
    ∑ i : Q, ∑ j : Q, vertexIdempotent k i * f * vertexIdempotent k j = f := by
  have hleft : ∑ i : Q, vertexIdempotent k i * f = f := by
    rw [← Finset.sum_mul, ← one_eq_sum_vertexIdempotent, one_mul]
  have hright : ∑ i : Q, ∑ j : Q, vertexIdempotent k i * f * vertexIdempotent k j =
      ∑ i : Q, (vertexIdempotent k i * f) * ∑ j : Q, vertexIdempotent k j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hright, ← one_eq_sum_vertexIdempotent]
  simpa only [mul_one] using hleft

end Filtration

section EmbeddingCompatibility

/-- Compatibility between `TauCeti.arrowIdeal k Q ^ q` and `arrowIdealPow k Q q` under
`pathAlgebraToCompleted`. -/
theorem pathAlgebraToCompleted_mem_arrowIdealPow_iff {k : Type w} {Q : Type u} [CommSemiring k]
    [Quiver.{v} Q] [Finite Q] {q : ℕ} {f : pathAlgebra k Q} :
    pathAlgebraToCompleted k Q f ∈ arrowIdealPow k Q q ↔ f ∈ TauCeti.arrowIdeal k Q ^ q := by
  rw [mem_arrowIdealPow_iff', TauCeti.mem_arrowIdeal_pow, TauCeti.mem_pathSpan_iff]
  refine forall_congr' fun x ↦ ?_
  rw [coeff_pathAlgebraToCompleted]

/-- Compatibility between `TauCeti.arrowIdeal k Q` and `arrowIdeal k Q` under
`pathAlgebraToCompleted`. -/
theorem pathAlgebraToCompleted_mem_arrowIdeal_iff {k : Type w} {Q : Type u} [CommSemiring k]
    [Quiver.{v} Q] [Finite Q] {f : pathAlgebra k Q} :
    pathAlgebraToCompleted k Q f ∈ arrowIdeal k Q ↔ f ∈ TauCeti.arrowIdeal k Q := by
  rw [arrowIdeal_eq_arrowIdealPow_one, pathAlgebraToCompleted_mem_arrowIdealPow_iff,
    Submodule.pow_one]

end EmbeddingCompatibility

/-! ### The `𝔪`-adic order -/

section Order

variable {k : Type w} {Q : Type u} [Semiring k] [Quiver.{v} Q]

/-- The `𝔪`-adic order `ord_𝔪(f) : ℕ∞`, defined as the supremum of all `q : ℕ` with `f ∈ 𝔪^q`
(and equal to `⊤` when `f = 0`). -/
noncomputable def mAdicOrder (f : CompletedPathAlgebra k Q) : ℕ∞ :=
  ⨆ (q : ℕ) (_ : f ∈ arrowIdealPow k Q q), (q : ℕ∞)

/-- Definitional formula for `mAdicOrder`. -/
theorem mAdicOrder_def (f : CompletedPathAlgebra k Q) :
    mAdicOrder f = ⨆ (q : ℕ) (_ : f ∈ arrowIdealPow k Q q), (q : ℕ∞) := rfl

/-- The `𝔪`-adic order of `0` is `⊤`. -/
@[simp]
theorem mAdicOrder_zero : mAdicOrder (0 : CompletedPathAlgebra k Q) = ⊤ := by
  rw [mAdicOrder_def, iSup_eq_top]
  intro b hb
  rcases ENat.exists_nat_gt (lt_top_iff_ne_top.mp hb) with ⟨n, hn⟩
  refine ⟨n, lt_of_lt_of_le hn ?_⟩
  exact le_iSup (fun _ : (0 : CompletedPathAlgebra k Q) ∈ arrowIdealPow k Q n ↦ (n : ℕ∞))
    (Submodule.zero_mem _)

/-- A natural number `q` satisfies `(q : ℕ∞) ≤ mAdicOrder f` if and only if
`f ∈ arrowIdealPow k Q q`. -/
theorem natCast_le_mAdicOrder_iff {q : ℕ} {f : CompletedPathAlgebra k Q} :
    (q : ℕ∞) ≤ mAdicOrder f ↔ f ∈ arrowIdealPow k Q q := by
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · by_cases hf0 : f = 0
    · subst hf0
      exact Submodule.zero_mem _
    · rw [mem_arrowIdealPow_iff]
      intro x hxlt
      by_contra hne
      have hbound : mAdicOrder f ≤ x.2.2.length := by
        rw [mAdicOrder_def]
        refine iSup₂_le fun r hr ↦ ?_
        have hrx : r ≤ x.2.2.length := mem_arrowIdealPow_iff'.mp hr x hne
        exact Nat.cast_le.mpr hrx
      have hqx : (q : ℕ∞) ≤ x.2.2.length := h.trans hbound
      exact absurd (Nat.cast_le.mp hqx) (not_le_of_gt hxlt)
  · rw [mAdicOrder_def]
    exact le_iSup_of_le q (le_iSup (fun _ : f ∈ arrowIdealPow k Q q ↦ (q : ℕ∞)) hf)

/-- An element has `mAdicOrder f = ⊤` if and only if `f = 0`. -/
@[simp]
theorem mAdicOrder_eq_top_iff {f : CompletedPathAlgebra k Q} : mAdicOrder f = ⊤ ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact mAdicOrder_zero⟩
  have hall : ∀ q : ℕ, f ∈ arrowIdealPow k Q q := fun q ↦
    natCast_le_mAdicOrder_iff.mp (h ▸ le_top)
  have hbot : f ∈ (⊥ : Ideal (CompletedPathAlgebra k Q)) := by
    rw [← iInf_arrowIdealPow_eq_bot (k := k) (Q := Q), Ideal.mem_iInf]
    exact hall
  exact Ideal.mem_bot.mp hbot

/-- An element is nonzero if and only if its `mAdicOrder` is finite (`≠ ⊤`). -/
theorem mAdicOrder_ne_top_iff {f : CompletedPathAlgebra k Q} : mAdicOrder f ≠ ⊤ ↔ f ≠ 0 :=
  not_congr mAdicOrder_eq_top_iff

/-- Characterization of `(q : ℕ∞) ≤ mAdicOrder f` by vanishing coefficients on paths shorter
than `q`. -/
theorem le_mAdicOrder_iff_forall_coeff_eq_zero {q : ℕ} {f : CompletedPathAlgebra k Q} :
    (q : ℕ∞) ≤ mAdicOrder f ↔ ∀ x : TauCeti.Quiver.TotalPath Q, x.2.2.length < q → coeff x f = 0 :=
  natCast_le_mAdicOrder_iff.trans mem_arrowIdealPow_iff

/-- Any path at which `f` has a nonzero coefficient bounds `mAdicOrder f` from above. -/
theorem mAdicOrder_le_length_of_coeff_ne_zero {f : CompletedPathAlgebra k Q}
    {x : TauCeti.Quiver.TotalPath Q} (hx : coeff x f ≠ 0) : mAdicOrder f ≤ x.2.2.length := by
  rw [mAdicOrder_def]
  refine iSup₂_le fun q hq ↦ ?_
  exact Nat.cast_le.mpr (mem_arrowIdealPow_iff'.mp hq x hx)

/-- Every nonzero element `f` has a path of exact length `mAdicOrder f` carrying a nonzero
coefficient. -/
theorem exists_coeff_ne_zero_of_mAdicOrder_eq_natCast {f : CompletedPathAlgebra k Q} {n : ℕ}
    (hn : mAdicOrder f = n) :
    ∃ x : TauCeti.Quiver.TotalPath Q, x.2.2.length = n ∧ coeff x f ≠ 0 := by
  have hle : f ∈ arrowIdealPow k Q n := natCast_le_mAdicOrder_iff.mp hn.ge
  have hnlt : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ mAdicOrder f := by
    rw [hn]
    exact not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))
  have hnot : f ∉ arrowIdealPow k Q (n + 1) := mt natCast_le_mAdicOrder_iff.mpr hnlt
  rw [mem_arrowIdealPow_iff] at hnot
  push Not at hnot
  obtain ⟨x, hxlt, hxne⟩ := hnot
  have hge : n ≤ x.2.2.length := mem_arrowIdealPow_iff'.mp hle x hxne
  exact ⟨x, by omega, hxne⟩

/-- For any nonzero element `f`, `mAdicOrder f` equals the infimum of path lengths over the support
of `f`. -/
theorem mAdicOrder_eq_iInf_of_ne_zero {f : CompletedPathAlgebra k Q} (hf : f ≠ 0) :
    mAdicOrder f =
      ⨅ x : {x : TauCeti.Quiver.TotalPath Q // coeff x f ≠ 0}, (x.val.2.2.length : ℕ∞) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (mAdicOrder_ne_top_iff.mpr hf)
  have hm : mAdicOrder f = n := hn.symm
  obtain ⟨x₀, hx₀len, hx₀ne⟩ := exists_coeff_ne_zero_of_mAdicOrder_eq_natCast hm
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ ?_
    exact mAdicOrder_le_length_of_coeff_ne_zero x.property
  · exact (iInf_le
      (fun x : {x : TauCeti.Quiver.TotalPath Q // coeff x f ≠ 0} ↦ (x.val.2.2.length : ℕ∞))
      ⟨x₀, hx₀ne⟩).trans_eq (by rw [hx₀len, hm])

/-- Negation preserves `mAdicOrder`. -/
@[simp]
theorem mAdicOrder_neg {R : Type w} [Ring R] (f : CompletedPathAlgebra R Q) :
    mAdicOrder (-f) = mAdicOrder f := by
  have hmem : ∀ q : ℕ, (-f) ∈ arrowIdealPow R Q q ↔ f ∈ arrowIdealPow R Q q :=
    fun q ↦ (arrowIdealPow R Q q).neg_mem_iff
  simp only [mAdicOrder_def, hmem]

/-- Ultrametric inequality for `mAdicOrder`:
`min (mAdicOrder f) (mAdicOrder g) ≤ mAdicOrder (f + g)`. -/
theorem min_le_mAdicOrder_add (f g : CompletedPathAlgebra k Q) :
    min (mAdicOrder f) (mAdicOrder g) ≤ mAdicOrder (f + g) := by
  rcases le_total (mAdicOrder f) (mAdicOrder g) with hfg | hgf
  · rw [min_eq_left hfg]
    cases hf : mAdicOrder f with
    | top =>
      have hf0 : f = 0 := mAdicOrder_eq_top_iff.mp hf
      have hg0 : g = 0 := mAdicOrder_eq_top_iff.mp (top_le_iff.mp (hf ▸ hfg))
      simp [hf0, hg0]
    | coe p =>
      rw [natCast_le_mAdicOrder_iff]
      exact Ideal.add_mem _ (natCast_le_mAdicOrder_iff.mp hf.ge)
        (natCast_le_mAdicOrder_iff.mp (hf.ge.trans hfg))
  · rw [min_eq_right hgf]
    cases hg : mAdicOrder g with
    | top =>
      have hg0 : g = 0 := mAdicOrder_eq_top_iff.mp hg
      have hf0 : f = 0 := mAdicOrder_eq_top_iff.mp (top_le_iff.mp (hg ▸ hgf))
      simp [hf0, hg0]
    | coe q =>
      rw [natCast_le_mAdicOrder_iff]
      exact Ideal.add_mem _ (natCast_le_mAdicOrder_iff.mp (hg.ge.trans hgf))
        (natCast_le_mAdicOrder_iff.mp hg.ge)

/-- Superadditivity of `mAdicOrder` under multiplication:
`mAdicOrder f + mAdicOrder g ≤ mAdicOrder (f * g)`. -/
theorem mAdicOrder_add_le_mAdicOrder_mul (f g : CompletedPathAlgebra k Q) :
    mAdicOrder f + mAdicOrder g ≤ mAdicOrder (f * g) := by
  cases hf : mAdicOrder f with
  | top => simp [mAdicOrder_eq_top_iff.mp hf]
  | coe p =>
    cases hg : mAdicOrder g with
    | top => simp [mAdicOrder_eq_top_iff.mp hg]
    | coe q =>
      rw [← ENat.natCast_add, natCast_le_mAdicOrder_iff]
      exact mul_mem_arrowIdealPow (natCast_le_mAdicOrder_iff.mp hf.ge)
        (natCast_le_mAdicOrder_iff.mp hg.ge)

/-- Scalar multiplication does not decrease `mAdicOrder`. -/
theorem le_mAdicOrder_smul (c : k) (f : CompletedPathAlgebra k Q) :
    mAdicOrder f ≤ mAdicOrder (c • f) := by
  cases hf : mAdicOrder f with
  | top => simp [mAdicOrder_eq_top_iff.mp hf]
  | coe p =>
    rw [natCast_le_mAdicOrder_iff]
    intro x hx
    rw [coeff_smul, smul_eq_mul, natCast_le_mAdicOrder_iff.mp hf.ge x hx, mul_zero]

/-- Multiplying on both sides by vertex idempotents does not decrease `mAdicOrder`. -/
theorem le_mAdicOrder_vertexIdempotent_mul_mul (i j : Q) (f : CompletedPathAlgebra k Q) :
    mAdicOrder f ≤ mAdicOrder (vertexIdempotent k i * f * vertexIdempotent k j) := by
  cases hf : mAdicOrder f with
  | top => simp [mAdicOrder_eq_top_iff.mp hf]
  | coe p =>
    rw [natCast_le_mAdicOrder_iff]
    exact vertexIdempotent_mul_mul_vertexIdempotent_mem_arrowIdealPow i j
      (natCast_le_mAdicOrder_iff.mp hf.ge)

/-- Over a nontrivial semiring, the `𝔪`-adic order of `ofPath x` equals `x.2.2.length`. -/
@[simp]
theorem mAdicOrder_ofPath [Nontrivial k] (x : TauCeti.Quiver.TotalPath Q) :
    mAdicOrder (ofPath x : CompletedPathAlgebra k Q) = x.2.2.length := by
  refine le_antisymm ?_ (natCast_le_mAdicOrder_iff.mpr (ofPath_mem_arrowIdealPow le_rfl))
  refine mAdicOrder_le_length_of_coeff_ne_zero ?_
  rw [ofPath_eq_single, coeff_single_same]
  exact one_ne_zero

/-- Over a nontrivial semiring, every arrow has `𝔪`-adic order `1`. -/
@[simp]
theorem mAdicOrder_ofArrow [Nontrivial k] {a b : Q} (e : a ⟶ b) :
    mAdicOrder (ofArrow e : CompletedPathAlgebra k Q) = 1 := by
  rw [ofArrow_eq_ofPath, mAdicOrder_ofPath]
  simp

/-- Over a nontrivial semiring, every vertex idempotent has `𝔪`-adic order `0`. -/
@[simp]
theorem mAdicOrder_vertexIdempotent [Nontrivial k] (v : Q) :
    mAdicOrder (vertexIdempotent k v : CompletedPathAlgebra k Q) = 0 := by
  rw [vertexIdempotent_eq_ofPath, mAdicOrder_ofPath]
  rfl

/-- Over a nontrivial semiring on a nonempty quiver, the multiplicative unit has
`𝔪`-adic order `0`. -/
@[simp]
theorem mAdicOrder_one [Nontrivial k] [Nonempty Q] :
    mAdicOrder (1 : CompletedPathAlgebra k Q) = 0 := by
  obtain ⟨v⟩ := ‹Nonempty Q›
  refine le_antisymm ?_ bot_le
  refine mAdicOrder_le_length_of_coeff_ne_zero (x := ⟨v, v, _root_.Quiver.Path.nil⟩) ?_
  rw [coeff_one]
  simp

end Order

/-! ### The `𝔪`-adic topology and closures of ideals -/

section AdicTopology

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

section Ring

variable [Ring k]

variable (k Q) in
/-- The `RingSubgroupsBasis` on `CompletedPathAlgebra k Q` formed by the filtration subgroups
`(arrowIdealPow k Q q).toAddSubgroup`. -/
theorem ringSubgroupsBasis_arrowIdealPow :
    RingSubgroupsBasis fun q : ℕ ↦ (arrowIdealPow k Q q).toAddSubgroup where
  inter i j := ⟨max i j, le_inf
    (arrowIdealPow_le_arrowIdealPow (le_max_left i j))
    (arrowIdealPow_le_arrowIdealPow (le_max_right i j))⟩
  mul i := ⟨i, by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Ideal.mul_mem_left _ a hb⟩
  leftMul x i := ⟨i, fun y hy ↦ (arrowIdealPow k Q i).mul_mem_left x hy⟩
  rightMul x i := ⟨i, fun y hy ↦ (arrowIdealPow k Q i).mul_mem_right x hy⟩

/-- The `𝔪`-adic topological space structure on `CompletedPathAlgebra k Q`, induced by the
filtration `(arrowIdealPow k Q q)_{q ∈ ℕ}` without assuming any topology on `k`. -/
instance instTopologicalSpaceCompletedPathAlgebra : TopologicalSpace (CompletedPathAlgebra k Q) :=
  (ringSubgroupsBasis_arrowIdealPow k Q).topology

/-- The `𝔪`-adic topology makes `CompletedPathAlgebra k Q` a topological ring. -/
instance instIsTopologicalRingCompletedPathAlgebra : IsTopologicalRing (CompletedPathAlgebra k Q) :=
  (ringSubgroupsBasis_arrowIdealPow k Q).toRingFilterBasis.isTopologicalRing

/-- The `𝔪`-adic topology makes `CompletedPathAlgebra k Q` a non-archimedean ring. -/
instance instNonarchimedeanRingCompletedPathAlgebra :
    NonarchimedeanRing (CompletedPathAlgebra k Q) :=
  (ringSubgroupsBasis_arrowIdealPow k Q).nonarchimedean

/-- The `𝔪`-adic neighborhood basis at `0` consists of the filtration ideals
`arrowIdealPow k Q q`. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : CompletedPathAlgebra k Q)).HasBasis (fun _ : ℕ ↦ True)
      fun q ↦ (arrowIdealPow k Q q : Set (CompletedPathAlgebra k Q)) :=
  (ringSubgroupsBasis_arrowIdealPow k Q).hasBasis_nhds_zero

/-- The `𝔪`-adic neighborhood basis at `f` consists of the cosets `{g | g - f ∈ 𝔪^q}`. -/
theorem hasBasis_nhds (f : CompletedPathAlgebra k Q) :
    (𝓝 f).HasBasis (fun _ : ℕ ↦ True)
      fun q ↦ {g : CompletedPathAlgebra k Q | g - f ∈ arrowIdealPow k Q q} :=
  (ringSubgroupsBasis_arrowIdealPow k Q).hasBasis_nhds f

/-- The `𝔪`-adic topology on `CompletedPathAlgebra k Q` is Hausdorff (`T2Space`). -/
instance instT2SpaceCompletedPathAlgebra : T2Space (CompletedPathAlgebra k Q) := by
  refine t2Space_iff_nhds.mpr fun {f g} hfg ↦ ?_
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hfg
  have hnot : f - g ∉ (⊥ : Ideal (CompletedPathAlgebra k Q)) := by
    simpa only [Ideal.mem_bot] using hsub
  rw [← iInf_arrowIdealPow_eq_bot (k := k) (Q := Q), Ideal.mem_iInf] at hnot
  push Not at hnot
  obtain ⟨q, hq⟩ := hnot
  refine ⟨{x | x - f ∈ arrowIdealPow k Q q}, (hasBasis_nhds f).mem_of_mem trivial,
    {y | y - g ∈ arrowIdealPow k Q q}, (hasBasis_nhds g).mem_of_mem trivial, ?_⟩
  rw [Set.disjoint_left]
  intro x hxf hxg
  rw [Set.mem_ofPred_eq] at hxf hxg
  apply hq
  have heq : f - g = (x - g) - (x - f) := by abel
  rw [heq]
  exact (arrowIdealPow k Q q).sub_mem hxg hxf

/-- Every filtration ideal `arrowIdealPow k Q q` is open in the `𝔪`-adic topology. -/
theorem isOpen_arrowIdealPow (q : ℕ) :
    IsOpen (arrowIdealPow k Q q : Set (CompletedPathAlgebra k Q)) :=
  ((ringSubgroupsBasis_arrowIdealPow k Q).openAddSubgroup q).isOpen

/-- Every filtration ideal `arrowIdealPow k Q q` is closed in the `𝔪`-adic topology. -/
theorem isClosed_arrowIdealPow (q : ℕ) :
    IsClosed (arrowIdealPow k Q q : Set (CompletedPathAlgebra k Q)) :=
  ((ringSubgroupsBasis_arrowIdealPow k Q).openAddSubgroup q).isClosed

/-- Every filtration ideal equals its own topological closure. -/
@[simp]
theorem closure_arrowIdealPow (q : ℕ) : (arrowIdealPow k Q q).closure = arrowIdealPow k Q q :=
  (arrowIdealPow k Q q).closure_eq_of_isClosed (isClosed_arrowIdealPow q)

/-- The arrow ideal `arrowIdeal k Q` is open in the `𝔪`-adic topology. -/
theorem isOpen_arrowIdeal : IsOpen (arrowIdeal k Q : Set (CompletedPathAlgebra k Q)) :=
  isOpen_arrowIdealPow 1

/-- The arrow ideal `arrowIdeal k Q` is closed in the `𝔪`-adic topology. -/
theorem isClosed_arrowIdeal : IsClosed (arrowIdeal k Q : Set (CompletedPathAlgebra k Q)) :=
  isClosed_arrowIdealPow 1

/-- The arrow ideal equals its own topological closure. -/
@[simp]
theorem closure_arrowIdeal : (arrowIdeal k Q).closure = arrowIdeal k Q :=
  closure_arrowIdealPow 1

/-- Membership in the topological closure of an ideal `I` in `CompletedPathAlgebra k Q`:
`f ∈ I.closure ↔ ∀ q : ℕ, f ∈ I ⊔ arrowIdealPow k Q q`. -/
theorem mem_closure_ideal_iff (I : Ideal (CompletedPathAlgebra k Q))
    {f : CompletedPathAlgebra k Q} :
    f ∈ I.closure ↔ ∀ q : ℕ, f ∈ I ⊔ arrowIdealPow k Q q := by
  change f ∈ closure (I : Set (CompletedPathAlgebra k Q)) ↔ _
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds f)]
  refine ⟨fun h q ↦ ?_, fun h q _ ↦ ?_⟩
  · obtain ⟨y, hyI, hsub⟩ := h q trivial
    rw [Set.mem_ofPred_eq] at hsub
    have hxy : f - y ∈ arrowIdealPow k Q q := by
      simpa only [neg_sub] using (arrowIdealPow k Q q).neg_mem hsub
    have hsum : y + (f - y) ∈ I ⊔ arrowIdealPow k Q q :=
      Submodule.add_mem _ (Ideal.mem_sup_left hyI) (Ideal.mem_sup_right hxy)
    simpa only [add_sub_cancel] using hsum
  · obtain ⟨y, hyI, z, hz, rfl⟩ := Submodule.mem_sup.mp (h q)
    refine ⟨y, hyI, ?_⟩
    change y - (y + z) ∈ arrowIdealPow k Q q
    simpa only [sub_add_cancel_left] using (arrowIdealPow k Q q).neg_mem hz

/-- Exact intersection formula for the topological closure of an ideal:
`I.closure = ⨅ q : ℕ, I ⊔ arrowIdealPow k Q q`. -/
theorem ideal_closure_eq_iInf_sup_arrowIdealPow (I : Ideal (CompletedPathAlgebra k Q)) :
    I.closure = ⨅ q : ℕ, I ⊔ arrowIdealPow k Q q := by
  ext f
  rw [mem_closure_ideal_iff, Ideal.mem_iInf]

/-- The topological closure of a two-sided ideal in `CompletedPathAlgebra k Q` is two-sided. -/
instance instIsTwoSided_closure (I : Ideal (CompletedPathAlgebra k Q)) [I.IsTwoSided] :
    I.closure.IsTwoSided where
  mul_mem_of_left b ha :=
    map_mem_closure (f := (· * b)) (continuous_mul_const b) ha fun _ hx ↦ I.mul_mem_right b hx

/-- If `I ≤ arrowIdealPow k Q q`, then `I.closure ≤ arrowIdealPow k Q q`. -/
theorem ideal_closure_le_of_le_arrowIdealPow {I : Ideal (CompletedPathAlgebra k Q)} {q : ℕ}
    (hI : I ≤ arrowIdealPow k Q q) : I.closure ≤ arrowIdealPow k Q q := by
  have hsub : closure (I : Set (CompletedPathAlgebra k Q)) ⊆
      closure (arrowIdealPow k Q q : Set (CompletedPathAlgebra k Q)) :=
    closure_mono (SetLike.coe_subset_coe.mpr hI)
  rw [(isClosed_arrowIdealPow q).closure_eq] at hsub
  exact hsub

/-- Any additive group homomorphism out of `CompletedPathAlgebra k Q` that vanishes on some
filtration ideal `arrowIdealPow k Q N` is locally constant and hence continuous for any topology on
the codomain. -/
theorem continuous_of_vanishesOn_arrowIdealPow {M : Type*} [AddGroup M] [TopologicalSpace M]
    (f : CompletedPathAlgebra k Q →+ M) {N : ℕ}
    (hN : ∀ x ∈ arrowIdealPow k Q N, f x = 0) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_eventually]
  intro p hp
  have hmem : {y : CompletedPathAlgebra k Q | y - x₀ ∈ arrowIdealPow k Q N} ∈ 𝓝 x₀ :=
    (hasBasis_nhds x₀).mem_of_mem trivial
  filter_upwards [hmem] with y hy
  have hfy : f y = f x₀ := by
    rw [← sub_eq_zero, ← map_sub]
    exact hN (y - x₀) hy
  rw [hfy]
  exact hp.self_of_nhds

/-- If an additive homomorphism vanishes on `arrowIdealPow k Q N`, then the image of the closure of
an ideal coincides with the image of the ideal itself. -/
theorem map_closure_eq_image_of_vanishesOn {M : Type*} [AddGroup M]
    (f : CompletedPathAlgebra k Q →+ M) {N : ℕ}
    (hN : ∀ x ∈ arrowIdealPow k Q N, f x = 0) (I : Ideal (CompletedPathAlgebra k Q)) :
    f '' (I.closure : Set (CompletedPathAlgebra k Q)) =
      f '' (I : Set (CompletedPathAlgebra k Q)) := by
  refine Set.Subset.antisymm ?_ (Set.image_mono (SetLike.coe_subset_coe.mpr
    (show I ≤ I.closure from subset_closure)))
  rintro _ ⟨y, hy, rfl⟩
  have hsup : y ∈ I ⊔ arrowIdealPow k Q N := (mem_closure_ideal_iff I).mp hy N
  obtain ⟨z, hzI, w, hwN, rfl⟩ := Submodule.mem_sup.mp hsup
  refine ⟨z, hzI, ?_⟩
  rw [map_add, hN w hwN, add_zero]

end Ring

section CommRing

variable [CommRing k]

/-- Left scalar multiplication by any fixed scalar `c : k` is continuous on
`CompletedPathAlgebra k Q` with the `𝔪`-adic topology (without any topology on `k`). -/
instance instContinuousConstSMulCompletedPathAlgebra :
    ContinuousConstSMul k (CompletedPathAlgebra k Q) where
  continuous_const_smul c := by
    have heq : (fun f : CompletedPathAlgebra k Q ↦ c • f) =
        fun f ↦ algebraMap k (CompletedPathAlgebra k Q) c * f := by
      ext f x
      rw [Algebra.smul_def]
    rw [heq]
    exact continuous_const.mul continuous_id

end CommRing

end AdicTopology

/-! ### Trivial-coefficient homomorphism, semisimple quotient, and Jacobson radical -/

section SemisimpleQuotient

section Semiring

variable (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q]

/-- The trivial-coefficient algebra homomorphism `CompletedPathAlgebra k Q →ₐ[k] (Q → k)`,
extracting the coefficient of the length-zero path at each vertex. -/
noncomputable def trivialCoeff : CompletedPathAlgebra k Q →ₐ[k] (Q → k) where
  toFun f v := coeff ⟨v, v, _root_.Quiver.Path.nil⟩ f
  map_one' := funext fun _ ↦ by rw [coeff_one]; rfl
  map_mul' f g := funext fun v ↦ coeff_mul_nil v f g
  map_zero' := funext fun _ ↦ coeff_zero _
  map_add' f g := funext fun _ ↦ coeff_add _ f g
  commutes' r := funext fun _ ↦ coeff_algebraMap r _

variable {k Q}

/-- Evaluation of `trivialCoeff` at a vertex `v`. -/
@[simp]
theorem trivialCoeff_apply (f : CompletedPathAlgebra k Q) (v : Q) :
    trivialCoeff k Q f v = coeff ⟨v, v, _root_.Quiver.Path.nil⟩ f := rfl

/-- `trivialCoeff` sends each vertex idempotent to the corresponding coordinate indicator. -/
@[simp]
theorem trivialCoeff_vertexIdempotent [DecidableEq Q] (v : Q) :
    trivialCoeff k Q (vertexIdempotent k v) = Pi.single v 1 := by
  ext w
  rw [trivialCoeff_apply, vertexIdempotent_eq_single]
  by_cases h : w = v
  · subst h
    rw [coeff_single_same, Pi.single_eq_same]
  · rw [coeff_single_of_ne (fun he ↦ h (congrArg Sigma.fst he)), Pi.single_eq_of_ne h]

/-- `trivialCoeff` annihilates every arrow element. -/
theorem trivialCoeff_ofArrow {a b : Q} (e : a ⟶ b) : trivialCoeff k Q (ofArrow e) = 0 := by
  ext v
  rw [trivialCoeff_apply, ofArrow_eq_ofPath, ofPath_eq_single, Pi.zero_apply]
  exact coeff_single_of_ne (fun he ↦ by
    have hlen := congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.2.length) he
    simp at hlen) 1

variable (k Q) in
/-- `trivialCoeff` is surjective onto `Q → k` for an arbitrary quiver `Q`. -/
theorem trivialCoeff_surjective : Function.Surjective (trivialCoeff k Q) := by
  intro c
  refine ⟨mk fun x ↦ if x.2.2.length = 0 then c x.1 else 0, funext fun v ↦ ?_⟩
  rw [trivialCoeff_apply, coeff_mk]
  rfl

variable (k Q) in
/-- The kernel of `trivialCoeff k Q` is `arrowIdeal k Q`. -/
theorem ker_trivialCoeff :
    RingHom.ker (trivialCoeff k Q : CompletedPathAlgebra k Q →+* (Q → k)) = arrowIdeal k Q := by
  ext f
  rw [RingHom.mem_ker, mem_arrowIdeal_iff_nil, funext_iff]
  simp only [RingHom.coe_coe, trivialCoeff_apply, Pi.zero_apply]

end Semiring

section Ring

variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q]

/-- Semisimple quotient isomorphism `(CompletedPathAlgebra k Q ⧸ arrowIdeal k Q) ≃ₐ[k] (Q → k)`. -/
noncomputable def quotientArrowIdealAlgEquiv :
    (CompletedPathAlgebra k Q ⧸ arrowIdeal k Q) ≃ₐ[k] (Q → k) :=
  (Ideal.quotientEquivAlgOfEq k (ker_trivialCoeff k Q).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (trivialCoeff_surjective k Q))

variable {k Q}

/-- Action of `quotientArrowIdealAlgEquiv` on quotient classes. -/
@[simp]
theorem quotientArrowIdealAlgEquiv_mk (f : CompletedPathAlgebra k Q) :
    quotientArrowIdealAlgEquiv k Q (Ideal.Quotient.mk (arrowIdeal k Q) f) = trivialCoeff k Q f := by
  rw [quotientArrowIdealAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- Over a field and finite quiver, `CompletedPathAlgebra k Q ⧸ arrowIdeal k Q` has `k`-dimension
equal to the number of vertices `Fintype.card Q`. -/
theorem finrank_quotient_arrowIdeal {F : Type w} [Field F] [Fintype Q] :
    Module.finrank F (CompletedPathAlgebra F Q ⧸ arrowIdeal F Q) = Fintype.card Q := by
  rw [(quotientArrowIdealAlgEquiv F Q).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]

private noncomputable def geomSeriesInv {R : Type w} [Ring R] (g : CompletedPathAlgebra R Q) :
    CompletedPathAlgebra R Q :=
  mk fun x ↦ coeff x (∑ n ∈ Finset.range (x.2.2.length + 1), (-g) ^ n)

private theorem coeff_geomSeriesInv_eq_coeff_sum {R : Type w} [Ring R]
    {g : CompletedPathAlgebra R Q} (hg : g ∈ arrowIdeal R Q) (x : TauCeti.Quiver.TotalPath Q)
    (M : ℕ) (hM : x.2.2.length < M) :
    coeff x (geomSeriesInv g) = coeff x (∑ n ∈ Finset.range M, (-g) ^ n) := by
  rw [geomSeriesInv, coeff_mk, coeff_sum, coeff_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hM)) fun n hn hnot ↦ ?_
  simp only [Finset.mem_range, not_lt] at hnot
  have hgn : (-g) ^ n ∈ arrowIdealPow R Q n := by
    simpa only [mul_one] using pow_mem_arrowIdealPow ((arrowIdeal R Q).neg_mem hg) n
  exact mem_arrowIdealPow_iff.mp hgn x (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hnot)

private theorem one_add_mul_geomSum {R : Type w} [Ring R] (g : CompletedPathAlgebra R Q) (M : ℕ) :
    (1 + g) * ∑ n ∈ Finset.range M, (-g) ^ n = 1 - (-g) ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

private theorem geomSum_mul_one_add {R : Type w} [Ring R] (g : CompletedPathAlgebra R Q) (M : ℕ) :
    (∑ n ∈ Finset.range M, (-g) ^ n) * (1 + g) = 1 - (-g) ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    noncomm_ring

/-- Every element `1 + g` with `g ∈ arrowIdeal R Q` is a unit in `CompletedPathAlgebra R Q` for an
arbitrary ring `R` and arbitrary quiver `Q`. -/
theorem isUnit_one_add_of_mem_arrowIdeal {R : Type w} [Ring R] {g : CompletedPathAlgebra R Q}
    (hg : g ∈ arrowIdeal R Q) : IsUnit (1 + g) := by
  refine ⟨⟨1 + g, geomSeriesInv g, ?_, ?_⟩, rfl⟩
  · ext x
    rw [coeff_one, coeff_mul]
    set M := x.2.2.length + 1
    have hcongr : ∀ j : Fin (x.2.2.length + 1),
        let s := x.2.2.splitRight j.val (Nat.lt_succ_iff.mp j.isLt)
        coeff ⟨s.1, x.2.1, s.2.2⟩ (1 + g) * coeff ⟨x.1, s.1, s.2.1⟩ (geomSeriesInv g) =
          coeff ⟨s.1, x.2.1, s.2.2⟩ (1 + g) *
            coeff ⟨x.1, s.1, s.2.1⟩ (∑ n ∈ Finset.range M, (-g) ^ n) := by
      intro j
      dsimp only
      have hj : j.val ≤ x.2.2.length := Nat.lt_succ_iff.mp j.isLt
      have hlen : (x.2.2.splitRight j.val hj).2.1.length = x.2.2.length - j.val :=
        _root_.Quiver.Path.length_splitRight_fst x.2.2 j.val hj
      rw [coeff_geomSeriesInv_eq_coeff_sum hg _ M (by dsimp only; omega)]
    rw [Finset.sum_congr rfl fun j _ ↦ hcongr j, ← coeff_mul, one_add_mul_geomSum, coeff_sub]
    have hpow : (-g) ^ M ∈ arrowIdealPow R Q M := by
      simpa only [mul_one] using pow_mem_arrowIdealPow ((arrowIdeal R Q).neg_mem hg) M
    rw [mem_arrowIdealPow_iff.mp hpow x (Nat.lt_succ_self _), sub_zero, coeff_one]
  · ext x
    rw [coeff_one, coeff_mul]
    set M := x.2.2.length + 1
    have hcongr : ∀ j : Fin (x.2.2.length + 1),
        let s := x.2.2.splitRight j.val (Nat.lt_succ_iff.mp j.isLt)
        coeff ⟨s.1, x.2.1, s.2.2⟩ (geomSeriesInv g) * coeff ⟨x.1, s.1, s.2.1⟩ (1 + g) =
          coeff ⟨s.1, x.2.1, s.2.2⟩ (∑ n ∈ Finset.range M, (-g) ^ n) *
            coeff ⟨x.1, s.1, s.2.1⟩ (1 + g) := by
      intro j
      dsimp only
      have hj : j.val ≤ x.2.2.length := Nat.lt_succ_iff.mp j.isLt
      have hlen : (x.2.2.splitRight j.val hj).2.2.length = j.val :=
        _root_.Quiver.Path.length_splitRight_snd x.2.2 j.val hj
      rw [coeff_geomSeriesInv_eq_coeff_sum hg _ M (by dsimp only; omega)]
    rw [Finset.sum_congr rfl fun j _ ↦ hcongr j, ← coeff_mul, geomSum_mul_one_add, coeff_sub]
    have hpow : (-g) ^ M ∈ arrowIdealPow R Q M := by
      simpa only [mul_one] using pow_mem_arrowIdealPow ((arrowIdeal R Q).neg_mem hg) M
    rw [mem_arrowIdealPow_iff.mp hpow x (Nat.lt_succ_self _), sub_zero, coeff_one]

/-- Every element of `arrowIdeal R Q` lies in the Jacobson radical of `CompletedPathAlgebra R Q`. -/
theorem arrowIdeal_le_jacobson {R : Type w} [Ring R] :
    arrowIdeal R Q ≤ Ring.jacobson (CompletedPathAlgebra R Q) := by
  intro f hf
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  exact isUnit_one_add_of_mem_arrowIdeal ((arrowIdeal R Q).mul_mem_left y hf)

variable (k Q) in
/-- Over a commutative ring with zero Jacobson radical (in particular over any field), the Jacobson
radical of `CompletedPathAlgebra k Q` equals the arrow ideal `arrowIdeal k Q`. -/
theorem jacobson_completedPathAlgebra_eq_arrowIdeal (hk : Ring.jacobson k = ⊥) :
    Ring.jacobson (CompletedPathAlgebra k Q) = arrowIdeal k Q := by
  refine le_antisymm ?_ arrowIdeal_le_jacobson
  intro f hf
  rw [mem_arrowIdeal_iff_nil]
  intro v
  let ev : CompletedPathAlgebra k Q →+* k :=
    (Pi.evalRingHom (fun _ : Q ↦ k) v).comp (trivialCoeff k Q).toRingHom
  have hsurj : RingHomSurjective ev :=
    ⟨(Pi.evalRingHom (fun _ : Q ↦ k) v).surjective.comp (trivialCoeff_surjective k Q)⟩
  have hv : ev f ∈ Ring.jacobson k := Ring.le_comap_jacobson (f := ev) hf
  rw [hk, Ideal.mem_bot] at hv
  exact hv

end Ring

end SemisimpleQuotient

/-! ### Arrow deconcatenation and finite-quiver ideal powers -/

section TailArrow

variable {k : Type w} {Q : Type u} [Semiring k] [Quiver.{v} Q]

/-- Left arrow deconcatenation `tailArrow a f`: extracts the prefix coefficients of paths in `f`
whose last arrow is `a : i ⟶ j`, producing a series ending at `i`. -/
noncomputable def tailArrow {i j : Q} (a : i ⟶ j) :
    CompletedPathAlgebra k Q →ₗ[k] CompletedPathAlgebra k Q where
  toFun f := mk fun y ↦
    (TauCeti.Quiver.TotalPath.mul? ⟨i, j, a.toPath⟩ y).elim 0 fun z ↦ coeff z f
  map_add' f g := by
    classical
    ext y
    rw [coeff_mk, coeff_add, coeff_mk, coeff_mk]
    cases TauCeti.Quiver.TotalPath.mul? ⟨i, j, a.toPath⟩ y <;> simp
  map_smul' c f := by
    classical
    ext y
    rw [RingHom.id_apply, coeff_mk, coeff_smul, coeff_mk, smul_eq_mul]
    cases TauCeti.Quiver.TotalPath.mul? ⟨i, j, a.toPath⟩ y <;> simp

/-- Explicit coefficient formula for `tailArrow`. -/
@[simp, grind =]
theorem coeff_tailArrow {i j : Q} (a : i ⟶ j) (f : CompletedPathAlgebra k Q)
    (y : TauCeti.Quiver.TotalPath Q) :
    coeff y (tailArrow a f) =
      (TauCeti.Quiver.TotalPath.mul? ⟨i, j, a.toPath⟩ y).elim 0 fun z ↦ coeff z f := rfl

/-- Evaluation of `tailArrow a f` on a path ending at `i`. -/
theorem coeff_tailArrow_of_target_eq {i j s : Q} (a : i ⟶ j) (f : CompletedPathAlgebra k Q)
    (q : _root_.Quiver.Path s i) :
    coeff ⟨s, i, q⟩ (tailArrow a f) = coeff ⟨s, j, q.cons a⟩ f := by
  rw [coeff_tailArrow, TauCeti.Quiver.TotalPath.mul?_mk, Option.elim_some,
    _root_.Quiver.Path.comp_toPath_eq_cons]

/-- `tailArrow a f` vanishes on paths not ending at `i`. -/
theorem coeff_tailArrow_of_target_ne {i j : Q} (a : i ⟶ j) (f : CompletedPathAlgebra k Q)
    {y : TauCeti.Quiver.TotalPath Q} (hy : y.2.1 ≠ i) : coeff y (tailArrow a f) = 0 := by
  rw [coeff_tailArrow, TauCeti.Quiver.TotalPath.mul?_eq_none hy, Option.elim_none]

/-- `tailArrow a f` always lies in the left corner `e_i * ·`. -/
@[simp]
theorem vertexIdempotent_mul_tailArrow {i j : Q} (a : i ⟶ j) (f : CompletedPathAlgebra k Q) :
    vertexIdempotent k i * tailArrow a f = tailArrow a f := by
  classical
  ext y
  rw [coeff_vertexIdempotent_mul]
  split_ifs with h
  · rfl
  · exact (coeff_tailArrow_of_target_ne a f h).symm

/-- `tailArrow` drops `𝔪`-adic filtration degree by `1`: if `f ∈ 𝔪^(q + 1)`, then
`tailArrow a f ∈ 𝔪^q`. -/
theorem tailArrow_mem_arrowIdealPow_of_mem_succ {q : ℕ} {i j : Q} (a : i ⟶ j)
    {f : CompletedPathAlgebra k Q} (hf : f ∈ arrowIdealPow k Q (q + 1)) :
    tailArrow a f ∈ arrowIdealPow k Q q := by
  intro y hy
  by_cases htarget : y.2.1 = i
  · obtain ⟨s, t, r⟩ := y
    dsimp only at htarget hy
    subst htarget
    rw [coeff_tailArrow_of_target_eq]
    exact hf ⟨s, j, r.cons a⟩ (by rw [_root_.Quiver.Path.length_cons]; exact Nat.succ_lt_succ hy)
  · exact coeff_tailArrow_of_target_ne a f htarget

/-- On any arrow `a : i ⟶ j`, `tailArrow a` lowers `mAdicOrder` by at most `1`. -/
theorem mAdicOrder_le_mAdicOrder_tailArrow_add_one {i j : Q} (a : i ⟶ j)
    (f : CompletedPathAlgebra k Q) :
    mAdicOrder f ≤ mAdicOrder (tailArrow a f) + 1 := by
  cases hf : mAdicOrder f with
  | top =>
    have hf0 : f = 0 := mAdicOrder_eq_top_iff.mp hf
    simp [hf0]
  | coe n =>
    cases n with
    | zero => exact bot_le
    | succ q =>
      have hmem : f ∈ arrowIdealPow k Q (q + 1) := natCast_le_mAdicOrder_iff.mp hf.ge
      have htail : (q : ℕ∞) ≤ mAdicOrder (tailArrow a f) :=
        natCast_le_mAdicOrder_iff.mpr (tailArrow_mem_arrowIdealPow_of_mem_succ a hmem)
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add htail le_rfl

/-- Left multiplication by `vertexIdempotent k v` interacts with `tailArrow a` via `j = v`. -/
theorem tailArrow_vertexIdempotent_mul [DecidableEq Q] (v : Q) {i j : Q} (a : i ⟶ j)
    (f : CompletedPathAlgebra k Q) :
    tailArrow a (vertexIdempotent k v * f) = if j = v then tailArrow a f else 0 := by
  split_ifs with h
  · subst h
    ext y
    by_cases hy : y.2.1 = i
    · obtain ⟨s, t, r⟩ := y
      dsimp only at hy
      subst hy
      rw [coeff_tailArrow_of_target_eq, coeff_tailArrow_of_target_eq, coeff_vertexIdempotent_mul]
      simp only [↓reduceIte]
    · rw [coeff_tailArrow_of_target_ne a _ hy, coeff_tailArrow_of_target_ne a f hy]
  · ext y
    rw [coeff_zero]
    by_cases hy : y.2.1 = i
    · obtain ⟨s, t, r⟩ := y
      dsimp only at hy
      subst hy
      rw [coeff_tailArrow_of_target_eq, coeff_vertexIdempotent_mul]
      simp only [h, ↓reduceIte]
    · exact coeff_tailArrow_of_target_ne a _ hy

private theorem coeff_ofArrow_mul_cons_eq_term {s m t : Q} (q : _root_.Quiver.Path s m)
    (e : m ⟶ t) (a : Σ i j : Q, i ⟶ j) (g : CompletedPathAlgebra k Q) :
    coeff ⟨s, t, q.cons e⟩ (ofArrow a.2.2 * g) =
      coeff ⟨m, t, e.toPath⟩ (ofArrow a.2.2) * coeff ⟨s, m, q⟩ g := by
  classical
  rw [coeff_mul]
  have h1 : 1 ≤ (q.cons e).length := Nat.le_add_left 1 q.length
  rw [Finset.sum_eq_single ⟨1, Nat.lt_succ_of_le h1⟩]
  · dsimp only
    rw [_root_.Quiver.Path.splitRight_cons_succ, _root_.Quiver.Path.splitRight_zero]
    rfl
  · intro j _ hjn1
    dsimp only
    have hj : j.val ≤ (q.cons e).length := Nat.lt_succ_iff.mp j.isLt
    have hjne1 : j.val ≠ 1 := fun he ↦ hjn1 (Fin.ext he)
    rw [ofArrow_eq_ofPath, ofPath_eq_single, coeff_single_of_ne, zero_mul]
    intro h
    have hlenj := congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.2.length) h
    rw [_root_.Quiver.Path.length_splitRight_snd, _root_.Quiver.Path.length_toPath] at hlenj
    exact hjne1 hlenj
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem coeff_ofArrow_mul_cons_self {s m t : Q} (q : _root_.Quiver.Path s m)
    (e : m ⟶ t) (g : CompletedPathAlgebra k Q) :
    coeff ⟨s, t, q.cons e⟩ (ofArrow e * g) = coeff ⟨s, m, q⟩ g := by
  rw [coeff_ofArrow_mul_cons_eq_term (a := ⟨m, t, e⟩), ofArrow_eq_ofPath, ofPath_eq_single,
    coeff_single_same, one_mul]

private theorem coeff_ofArrow_mul_cons_ne {s m t : Q} (q : _root_.Quiver.Path s m)
    (e : m ⟶ t) {a : Σ i j : Q, i ⟶ j} (ha : a ≠ ⟨m, t, e⟩)
    (g : CompletedPathAlgebra k Q) :
    coeff ⟨s, t, q.cons e⟩ (ofArrow a.2.2 * g) = 0 := by
  rw [coeff_ofArrow_mul_cons_eq_term, ofArrow_eq_ofPath, ofPath_eq_single, coeff_single_of_ne,
    zero_mul]
  intro heq
  apply ha
  rcases a with ⟨i, j, a'⟩
  obtain ⟨rfl, hrest⟩ := Sigma.mk.inj heq
  obtain ⟨rfl, hpa⟩ := Sigma.mk.inj (eq_of_heq hrest)
  have hcons : _root_.Quiver.Path.nil.cons e = _root_.Quiver.Path.nil.cons a' := eq_of_heq hpa
  have ha' : a' = e := by
    cases hcons
    rfl
  subst ha'
  rfl

section FiniteArrows

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Every element of `arrowIdeal k Q` decomposes as a finite sum over arrows
`f = ∑ a, ofArrow a * tailArrow a f`. -/
theorem eq_sum_ofArrow_mul_tailArrow {f : CompletedPathAlgebra k Q} (hf : f ∈ arrowIdeal k Q) :
    f = ∑ a : Σ i j : Q, i ⟶ j, ofArrow a.2.2 * tailArrow a.2.2 f := by
  classical
  ext ⟨s, t, p⟩
  rw [coeff_sum]
  cases p with
  | nil =>
    rw [mem_arrowIdeal_iff_nil.mp hf s, eq_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    exact mem_arrowIdeal_iff.mp (Ideal.mul_mem_right _ _ (ofArrow_mem_arrowIdeal a.2.2))
      ⟨s, s, _root_.Quiver.Path.nil⟩ rfl
  | cons q e =>
    rename_i m
    rw [eq_comm, Finset.sum_eq_single ⟨m, t, e⟩]
    · rw [coeff_ofArrow_mul_cons_self, coeff_tailArrow_of_target_eq]
    · intro a _ hne
      exact coeff_ofArrow_mul_cons_ne q e hne _
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Uniqueness of the left arrow decomposition: applying `tailArrow b` to
`∑ a, ofArrow a * g a` recovers `g b` whenever each `g a` lies in the corner `e_{a.1} * ·`. -/
theorem tailArrow_sum_ofArrow_mul (g : (Σ i j : Q, i ⟶ j) → CompletedPathAlgebra k Q)
    (hg : ∀ a, vertexIdempotent k a.1 * g a = g a) (b : Σ i j : Q, i ⟶ j) :
    tailArrow b.2.2 (∑ a : Σ i j : Q, i ⟶ j, ofArrow a.2.2 * g a) = g b := by
  classical
  ext y
  by_cases hy : y.2.1 = b.1
  · obtain ⟨s, t, r⟩ := y
    dsimp only at hy
    subst hy
    rw [coeff_tailArrow_of_target_eq, coeff_sum, Finset.sum_eq_single b]
    · exact coeff_ofArrow_mul_cons_self r b.2.2 (g b)
    · intro a _ hne
      exact coeff_ofArrow_mul_cons_ne r b.2.2 hne (g a)
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [coeff_tailArrow_of_target_ne b.2.2 _ hy, eq_comm]
    have hgb := congrArg (coeff y) (hg b)
    rw [coeff_vertexIdempotent_mul] at hgb
    simp only [hy, ↓reduceIte] at hgb
    exact hgb.symm

end FiniteArrows

/-- `tailArrow` is right `CompletedPathAlgebra k Q`-linear on elements of `arrowIdeal k Q`:
for `f ∈ 𝔪` and any `g`, `tailArrow a (f * g) = tailArrow a f * g`. -/
theorem tailArrow_mul_of_mem_arrowIdeal [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {i j : Q} (a : i ⟶ j) {f : CompletedPathAlgebra k Q} (hf : f ∈ arrowIdeal k Q)
    (g : CompletedPathAlgebra k Q) :
    tailArrow a (f * g) = tailArrow a f * g := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := fun u v : Q ↦ Fintype.ofFinite (u ⟶ v)
  have hdecomp : f * g =
      ∑ b : Σ u v : Q, u ⟶ v, ofArrow b.2.2 * (tailArrow b.2.2 f * g) := by
    conv_lhs => rw [eq_sum_ofArrow_mul_tailArrow hf]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_assoc]
  rw [hdecomp]
  exact tailArrow_sum_ofArrow_mul (fun b ↦ tailArrow b.2.2 f * g)
    (fun b ↦ by rw [← mul_assoc, vertexIdempotent_mul_tailArrow]) ⟨i, j, a⟩

/-- On a finite quiver (finitely many vertices and finitely many arrows), the filtration ideal
`arrowIdealPow k Q q` coincides with the `q`-th ideal power `arrowIdeal k Q ^ q`. -/
theorem arrowIdealPow_eq_arrowIdeal_pow [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] (q : ℕ) :
    arrowIdealPow k Q q = arrowIdeal k Q ^ q := by
  let _ := Fintype.ofFinite Q
  let _ := fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)
  refine le_antisymm ?_ (arrowIdeal_pow_le_arrowIdealPow q)
  induction q with
  | zero => simp
  | succ q ih =>
    intro f hf
    have hf1 : f ∈ arrowIdeal k Q :=
      arrowIdealPow_le_arrowIdealPow (Nat.succ_pos q) hf
    rw [eq_sum_ofArrow_mul_tailArrow hf1, Ideal.IsTwoSided.pow_succ]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    have htail : tailArrow a.2.2 f ∈ arrowIdeal k Q ^ q :=
      ih (tailArrow_mem_arrowIdealPow_of_mem_succ a.2.2 hf)
    exact Submodule.mul_mem_mul (ofArrow_mem_arrowIdeal a.2.2) htail

end TailArrow

/-! ### Non-vacuity and sharpness witness on `OneLoop` -/

section Witness

/-- Non-vacuity and sharpness witness on `TauCeti.Quiver.OneLoop`: `ofArrow loop` has `𝔪`-adic
order `1` and separates `arrowIdeal ℚ OneLoop` from `arrowIdealPow ℚ OneLoop 2`, `geomSeriesOneLoop`
has `𝔪`-adic order `0`, `1 - ofArrow loop` is a unit, and `arrowIdeal ℚ OneLoop` equals the
Jacobson radical and is closed in the `𝔪`-adic topology. -/
theorem arrowIdeal_oneLoop_witness :
    mAdicOrder
        (ofArrow TauCeti.Quiver.OneLoop.loop : CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop) = 1 ∧
      mAdicOrder geomSeriesOneLoop = 0 ∧
      (ofArrow TauCeti.Quiver.OneLoop.loop : CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop) ∈
        arrowIdeal ℚ TauCeti.Quiver.OneLoop ∧
      (ofArrow TauCeti.Quiver.OneLoop.loop : CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop) ∉
        arrowIdealPow ℚ TauCeti.Quiver.OneLoop 2 ∧
      (ofArrow TauCeti.Quiver.OneLoop.loop : CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop) ^ 2 ∈
        arrowIdealPow ℚ TauCeti.Quiver.OneLoop 2 ∧
      IsClosed (arrowIdealPow ℚ TauCeti.Quiver.OneLoop 2 :
        Set (CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop)) ∧
      Ring.jacobson (CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop) =
        arrowIdeal ℚ TauCeti.Quiver.OneLoop := by
  refine ⟨mAdicOrder_ofArrow TauCeti.Quiver.OneLoop.loop, ?_, ofArrow_mem_arrowIdeal _, ?_, ?_,
    isClosed_arrowIdealPow 2, jacobson_completedPathAlgebra_eq_arrowIdeal ℚ TauCeti.Quiver.OneLoop
      (IsSemisimpleRing.jacobson_eq_bot ℚ)⟩
  · refine le_antisymm ?_ bot_le
    refine mAdicOrder_le_length_of_coeff_ne_zero
      (x := ⟨TauCeti.Quiver.OneLoop.vertex, TauCeti.Quiver.OneLoop.vertex,
        _root_.Quiver.Path.nil⟩) ?_
    rw [coeff_geomSeriesOneLoop]
    exact one_ne_zero
  · intro h2
    have hle := (mem_arrowIdealPow_iff'.mp h2)
      ⟨TauCeti.Quiver.OneLoop.vertex, TauCeti.Quiver.OneLoop.vertex,
        TauCeti.Quiver.OneLoop.loop.toPath⟩ (by
        rw [ofArrow_eq_ofPath, ofPath_eq_single, coeff_single_same]; exact one_ne_zero)
    simp at hle
  · simpa only [one_mul] using pow_mem_arrowIdealPow (ofArrow_mem_arrowIdealPow_one _) 2

end Witness

end Quiver.CompletedPathAlgebra
