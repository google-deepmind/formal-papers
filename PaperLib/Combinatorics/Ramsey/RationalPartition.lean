module

public import PaperLib.Data.Rat.FactorialBlockOrder
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Data.Finsupp.Order
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Tactic.Ring

/-!
# Rational Two-Sided Factorial Partition Theorem via Ultrafilter Idempotents

This module develops finite-sum sets `Combinatorics.finSumSet`, Stone–Čech semigroup addition
`Ultrafilter.ultraAdd` without orphan global instances, minimal closed left ideals and the
diagonal minimal idempotent theorem on compact Hausdorff products of ultrafilter spaces, two-sided
rational factorial block evaluations `Combinatorics.rationalBlockEval`, the Farmaki–Koutsogiannis
rational partition theorem (`Combinatorics.exists_rational_partition_blocks`), and its isolated
single-block corollary (`Combinatorics.exists_isolated_rational_block`).

## Main declarations

- `Combinatorics.finSumSet`, `Combinatorics.mem_finSumSet_iff`,
  `Combinatorics.apply_mem_finSumSet`, `Combinatorics.sum_mem_finSumSet`,
  `Combinatorics.add_mem_finSumSet_of_disjoint`: nonempty finite-sum sets `FS[(a_n)]` over `ℕ+`.
- `Ultrafilter.ultraAdd`, `Ultrafilter.mem_ultraAdd`, `Ultrafilter.ultraAdd_assoc`,
  `Ultrafilter.continuous_ultraAdd_left`, `Ultrafilter.continuous_ultraAdd_pure`: Stone–Čech
  semigroup addition on `Ultrafilter α` and its left/principal continuity laws.
- `Ultrafilter.IsClosedLeftIdeal`, `Ultrafilter.exists_minimal_closedLeftIdeal_and_idempotent`,
  `Ultrafilter.eq_of_mem_minimal_closedLeftIdeal_of_idempotent`,
  `Ultrafilter.diag_mem_ideal_of_minimal_idempotent`: minimal closed left ideals, minimal
  idempotent absorption, and the diagonal minimal idempotent theorem in product spaces.
- `Combinatorics.rationalBlockEval`, `Combinatorics.factorialDigits_rationalBlockEval`,
  `Combinatorics.factorialDom_rationalBlockEval`,
  `Combinatorics.factorialDomNeg_rationalBlockEval`,
  `Combinatorics.factorialDomPos_rationalBlockEval`,
  `Combinatorics.factorialPrec_rationalBlockEval`: two-sided rational factorial block evaluation
  and carry-free digit/support/order formulas.
- `Combinatorics.exists_rational_partition_blocks`, `Combinatorics.exists_isolated_rational_block`:
  Farmaki–Koutsogiannis rational partition theorem and its isolated single-block corollary.
-/

public section

open Filter Set

/-! ### Nonempty Finite-Sum Sets -/

namespace Combinatorics

/-- Nonempty finite sums `FS[(a_n)] = {∑ n ∈ F, a n | F ⊆ ℕ+ finite nonempty}` of `a : ℕ+ → M`. -/
def finSumSet {M : Type*} [AddCommMonoid M] (a : ℕ+ → M) : Set M :=
  {x | ∃ F : Finset ℕ+, F.Nonempty ∧ ∑ n ∈ F, a n = x}

/-- Explicit set-comprehension definition of `Combinatorics.finSumSet`. -/
lemma finSumSet_def {M : Type*} [AddCommMonoid M] (a : ℕ+ → M) :
    finSumSet a = {x | ∃ F : Finset ℕ+, F.Nonempty ∧ ∑ n ∈ F, a n = x} := by rfl

/-- Membership characterization for `Combinatorics.finSumSet`. -/
@[simp] lemma mem_finSumSet_iff {M : Type*} [AddCommMonoid M] {a : ℕ+ → M} {x : M} :
    x ∈ finSumSet a ↔ ∃ F : Finset ℕ+, F.Nonempty ∧ ∑ n ∈ F, a n = x := Iff.rfl

/-- Every term `a n` lies in `Combinatorics.finSumSet a`. -/
lemma apply_mem_finSumSet {M : Type*} [AddCommMonoid M] (a : ℕ+ → M) (n : ℕ+) :
    a n ∈ finSumSet a := ⟨{n}, Finset.singleton_nonempty n, Finset.sum_singleton a n⟩

/-- Every nonempty finite sum of `a` lies in `Combinatorics.finSumSet a`. -/
lemma sum_mem_finSumSet {M : Type*} [AddCommMonoid M] (a : ℕ+ → M) {F : Finset ℕ+}
    (hF : F.Nonempty) : (∑ n ∈ F, a n) ∈ finSumSet a := ⟨F, hF, rfl⟩

/-- The sum of two disjoint nonempty finite sums of `a` lies in `Combinatorics.finSumSet a`. -/
lemma add_mem_finSumSet_of_disjoint {M : Type*} [AddCommMonoid M] (a : ℕ+ → M)
    {F₁ F₂ : Finset ℕ+} (hF₁ : F₁.Nonempty) (hd : Disjoint F₁ F₂) :
    (∑ n ∈ F₁, a n) + (∑ n ∈ F₂, a n) ∈ finSumSet a :=
  ⟨F₁ ∪ F₂, hF₁.mono Finset.subset_union_left, Finset.sum_union hd⟩

/-- For every sequence `a : ℕ+ → M`, `Combinatorics.finSumSet a` is nonempty. -/
lemma finSumSet_nonempty {M : Type*} [AddCommMonoid M] (a : ℕ+ → M) : (finSumSet a).Nonempty :=
  ⟨a 1, apply_mem_finSumSet a 1⟩

/-- Concrete membership witness: `1 ∈ finSumSet (fun n : ℕ+ ↦ (n : ℕ))`. -/
lemma one_mem_finSumSet_pnatCast : (1 : ℕ) ∈ finSumSet (fun n : ℕ+ ↦ (n : ℕ)) :=
  apply_mem_finSumSet (fun n : ℕ+ ↦ (n : ℕ)) 1

/-- Concrete non-membership witness: `0 ∉ finSumSet (fun n : ℕ+ ↦ (n : ℕ))`. -/
lemma zero_notMem_finSumSet_pnatCast : (0 : ℕ) ∉ finSumSet (fun n : ℕ+ ↦ (n : ℕ)) := by
  rintro ⟨F, ⟨n, hn⟩, hsum⟩
  have hle : (n : ℕ) ≤ ∑ m ∈ F, (m : ℕ) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn
  rw [hsum] at hle; have hpos : 0 < (n : ℕ) := n.pos; omega

end Combinatorics

/-! ### Stone–Čech Ultrafilter Addition and the Diagonal Minimal Idempotent Theorem -/

namespace Ultrafilter

/-- Stone–Čech semigroup addition on `Ultrafilter α`, defined without installing a global orphan
`Add` instance: `s ∈ ultraAdd p q ↔ {x | {y | x + y ∈ s} ∈ q} ∈ p`. -/
def ultraAdd {α : Type*} [Add α] (p q : Ultrafilter α) : Ultrafilter α :=
  p.bind fun x ↦ q.map (x + ·)

/-- Explicit monadic-bind definition of `Ultrafilter.ultraAdd`. -/
lemma ultraAdd_def {α : Type*} [Add α] (p q : Ultrafilter α) :
    ultraAdd p q = p.bind fun x ↦ q.map (x + ·) := by rfl

/-- Membership characterization for `Ultrafilter.ultraAdd`. -/
@[simp] lemma mem_ultraAdd {α : Type*} [Add α] {p q : Ultrafilter α} {s : Set α} :
    s ∈ ultraAdd p q ↔ {x | {y | x + y ∈ s} ∈ q} ∈ p := Filter.mem_bind'

/-- Left principal ultrafilter action for `Ultrafilter.ultraAdd`. -/
@[simp] lemma ultraAdd_pure_left {α : Type*} [Add α] (x : α) (q : Ultrafilter α) :
    ultraAdd (pure x) q = q.map (x + ·) := Ultrafilter.ext fun _ ↦ Iff.rfl

/-- On principal ultrafilters, `Ultrafilter.ultraAdd` agrees with addition in `α`. -/
lemma ultraAdd_pure_pure {α : Type*} [Add α] (x y : α) :
    ultraAdd (pure x) (pure y) = pure (x + y) := by rw [ultraAdd_pure_left, Ultrafilter.map_pure]

/-- Associativity of `Ultrafilter.ultraAdd` for any additive semigroup `α`. -/
lemma ultraAdd_assoc {α : Type*} [AddSemigroup α] (p q r : Ultrafilter α) :
    ultraAdd (ultraAdd p q) r = ultraAdd p (ultraAdd q r) :=
  Ultrafilter.ext fun _ ↦ by simp only [mem_ultraAdd, mem_ofPred_eq, add_assoc]

/-- Right-translation `p ↦ ultraAdd p q` is continuous on `Ultrafilter α`. -/
theorem continuous_ultraAdd_left {α : Type*} [Add α] (q : Ultrafilter α) :
    Continuous (fun p : Ultrafilter α ↦ ultraAdd p q) :=
  continuous_generateFrom_iff.mpr fun _ ⟨s, hs⟩ ↦
    hs ▸ ultrafilter_isOpen_basic {x | {y | x + y ∈ s} ∈ q}

/-- Left-translation by a principal ultrafilter `q ↦ ultraAdd (pure x) q` is continuous. -/
theorem continuous_ultraAdd_pure {α : Type*} [Add α] (x : α) :
    Continuous (fun q : Ultrafilter α ↦ ultraAdd (pure x) q) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨s, rfl⟩; convert ultrafilter_isOpen_basic ((x + ·) ⁻¹' s) using 1; ext q; simp

/-- Predicate that `L` is a nonempty closed left ideal of `K` under `Ultrafilter.ultraAdd`. -/
def IsClosedLeftIdeal {α : Type*} [Add α] (K L : Set (Ultrafilter α)) : Prop :=
  IsClosed L ∧ L.Nonempty ∧ L ⊆ K ∧ ∀ x ∈ K, ∀ y ∈ L, ultraAdd x y ∈ L

/-- Explicit unfolding of `Ultrafilter.IsClosedLeftIdeal`. -/
lemma isClosedLeftIdeal_def {α : Type*} [Add α] (K L : Set (Ultrafilter α)) :
    IsClosedLeftIdeal K L =
      (IsClosed L ∧ L.Nonempty ∧ L ⊆ K ∧ ∀ x ∈ K, ∀ y ∈ L, ultraAdd x y ∈ L) := by rfl

/-- Characterization of `Ultrafilter.IsClosedLeftIdeal`. -/
@[simp] lemma isClosedLeftIdeal_iff {α : Type*} [Add α] {K L : Set (Ultrafilter α)} :
    IsClosedLeftIdeal K L ↔
      IsClosed L ∧ L.Nonempty ∧ L ⊆ K ∧ ∀ x ∈ K, ∀ y ∈ L, ultraAdd x y ∈ L := Iff.rfl

/-- The empty set is never a closed left ideal. -/
theorem not_isClosedLeftIdeal_empty {α : Type*} [Add α] (K : Set (Ultrafilter α)) :
    ¬ IsClosedLeftIdeal K ∅ := fun h ↦ by
  simpa using h.2.1

/-- Non-tautology witness on the nontrivial carrier `Ultrafilter ℕ`: the closed nonempty singleton
`{pure 0}` is not a left ideal of `Set.univ` under `Ultrafilter.ultraAdd`. -/
theorem not_isClosedLeftIdeal_singleton_pure_zero :
    ¬ IsClosedLeftIdeal (Set.univ : Set (Ultrafilter ℕ)) {(pure (0 : ℕ) : Ultrafilter ℕ)} := by
  intro h
  have hmem : ultraAdd (pure (1 : ℕ)) (pure (0 : ℕ)) ∈ ({pure (0 : ℕ)} : Set (Ultrafilter ℕ)) :=
    h.2.2.2 (pure 1) (Set.mem_univ _) (pure 0) (Set.mem_singleton _)
  rw [ultraAdd_pure_pure, Set.mem_singleton_iff] at hmem
  exact Nat.one_ne_zero (Ultrafilter.pure_injective hmem)

private lemma exists_coordUltraAdd_idempotent {ι α : Type*} [AddSemigroup α]
    (S : Set (ι → Ultrafilter α)) (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hS_add : ∀ f ∈ S, ∀ g ∈ S, (fun i ↦ ultraAdd (f i) (g i)) ∈ S) :
    ∃ u ∈ S, (fun i ↦ ultraAdd (u i) (u i)) = u := by
  let M := {f : ι → Ultrafilter α // f ∈ S}
  let : AddSemigroup M :=
    { add := fun f g ↦ ⟨fun i ↦ ultraAdd (f.val i)
        (g.val i), hS_add f.val f.property g.val g.property⟩
      add_assoc := fun f g h ↦
        Subtype.ext (funext fun i ↦ ultraAdd_assoc (f.val i) (g.val i) (h.val i)) }
  have : CompactSpace M := isCompact_iff_compactSpace.mp hS_closed.isCompact
  have : Nonempty M := nonempty_subtype.mpr hS_ne
  obtain ⟨⟨u, huS⟩, hu_idem⟩ := exists_idempotent_of_compact_t2_of_continuous_add_left (M := M)
    fun r ↦ ((continuous_pi fun i ↦ (continuous_ultraAdd_left (r.val i)).comp
      (continuous_apply i)).comp continuous_subtypeVal).subtype_mk _
  exact ⟨u, huS, Subtype.ext_iff.mp hu_idem⟩

/-- Every nonempty closed `Ultrafilter.ultraAdd`-subsemigroup `K ⊆ Ultrafilter α` contains a
minimal closed left ideal `L` and an idempotent `e ∈ L`. -/
theorem exists_minimal_closedLeftIdeal_and_idempotent {α : Type*} [AddSemigroup α]
    (K : Set (Ultrafilter α)) (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (hK_add : ∀ x ∈ K, ∀ y ∈ K, ultraAdd x y ∈ K) :
    ∃ L, Minimal (IsClosedLeftIdeal K) L ∧ ∃ e ∈ L, ultraAdd e e = e := by
  obtain ⟨L, hL_min⟩ : ∃ L, Minimal (IsClosedLeftIdeal K) L :=
    zorn_superset {L | IsClosedLeftIdeal K L} fun c hc_sub hc_chain ↦ by
      rcases c.eq_empty_or_nonempty with rfl | hc_ne
      · exact ⟨K, ⟨hK_closed, hK_ne, subset_rfl, hK_add⟩, by simp⟩
      · refine ⟨⋂₀ c, ⟨isClosed_sInter fun t ht ↦ (hc_sub ht).1, ?_,
          by rcases hc_ne with ⟨t, ht⟩; exact (sInter_subset_of_mem ht).trans (hc_sub ht).2.2.1,
          fun x hx y hy ↦ mem_sInter.mpr fun t ht ↦
            (hc_sub ht).2.2.2 x hx y (mem_sInter.mp hy t ht)⟩, fun s hs ↦ sInter_subset_of_mem hs⟩
        convert @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ _ _
          hc_ne.coe_sort ((↑) : c → Set (Ultrafilter α))
          (DirectedOn.directed_val (IsChain.directedOn hc_chain.symm))
          (fun i ↦ (hc_sub i.prop).2.1) (fun i ↦ (hc_sub i.prop).1.isCompact)
          (fun i ↦ (hc_sub i.prop).1)
        exact sInter_eq_iInter
  obtain ⟨hL_closed, hL_ne, hL_sub, hL_ideal⟩ := hL_min.prop
  obtain ⟨u, huS, hu_idem⟩ := exists_coordUltraAdd_idempotent {f : Unit → Ultrafilter α | f () ∈ L}
    (hL_closed.preimage (continuous_apply ()))
    (by rcases hL_ne with ⟨u, hu⟩; exact ⟨fun _ ↦ u, hu⟩)
    fun f hf g hg ↦ hL_ideal (f ()) (hL_sub hf) (g ()) hg
  exact ⟨L, hL_min, u (), huS, congrFun hu_idem ()⟩

/-- Minimal idempotent absorption: if `e` lies in a minimal closed left ideal `L` of `K` and
`v ∈ K` is an idempotent absorbing `e` on both sides (`ultraAdd e v = v = ultraAdd v e`), then
`v = e`. -/
theorem eq_of_mem_minimal_closedLeftIdeal_of_idempotent {α : Type*} [AddSemigroup α]
    {K L : Set (Ultrafilter α)} (hK_closed : IsClosed K)
    (hK_add : ∀ x ∈ K, ∀ y ∈ K, ultraAdd x y ∈ K)
    (hL : Minimal (IsClosedLeftIdeal K) L) {e v : Ultrafilter α}
    (heL : e ∈ L) (hvK : v ∈ K) (hv_idem : ultraAdd v v = v)
    (hev : ultraAdd e v = v) (hve : ultraAdd v e = v) : v = e := by
  obtain ⟨_, _, hL_sub, hL_ideal⟩ := hL.prop
  have hvL : v ∈ L := hve ▸ hL_ideal v hvK e heL
  have hKv_eq : (fun x ↦ ultraAdd x v) '' K = L := hL.eq_of_subset
    ⟨(hK_closed.isCompact.image (continuous_ultraAdd_left v)).isClosed,
      ⟨ultraAdd v v, v, hvK, rfl⟩,
      by rintro _ ⟨x, hxK, rfl⟩; exact hL_sub (hL_ideal x hxK v hvL),
      by rintro z hzK _ ⟨x, hxK, rfl⟩
         exact ⟨ultraAdd z x, hK_add z hzK x hxK, ultraAdd_assoc z x v⟩⟩
    (by rintro _ ⟨x, hxK, rfl⟩; exact hL_ideal x hxK v hvL)
  rcases hKv_eq.symm ▸ heL with ⟨x, _, hxv⟩; dsimp only at hxv
  calc v = ultraAdd e v := hev.symm
    _ = ultraAdd (ultraAdd x v) v := by rw [hxv]
    _ = ultraAdd x (ultraAdd v v) := ultraAdd_assoc x v v
    _ = e := by rw [hv_idem, hxv]

/-- **Diagonal Minimal Idempotent Theorem**: if `e` is an idempotent in a minimal closed left ideal
`L` of a closed subsemigroup `K ⊆ Ultrafilter α`, `Y ⊆ K^ι` is a closed coordinatewise subsemigroup
containing `fun _ ↦ e`, and `I ⊆ Y` is a nonempty closed two-sided ideal of `Y`, then
`(fun _ ↦ e) ∈ I`. -/
theorem diag_mem_ideal_of_minimal_idempotent {ι α : Type*} [AddSemigroup α]
    {K L : Set (Ultrafilter α)} (hK_closed : IsClosed K)
    (hK_add : ∀ x ∈ K, ∀ y ∈ K, ultraAdd x y ∈ K)
    (hL : Minimal (IsClosedLeftIdeal K) L) {e : Ultrafilter α}
    (heL : e ∈ L) (he_idem : ultraAdd e e = e)
    {Y I : Set (ι → Ultrafilter α)} (hY_closed : IsClosed Y)
    (hY_coord : ∀ f ∈ Y, ∀ i, f i ∈ K)
    (hY_add : ∀ f ∈ Y, ∀ g ∈ Y, (fun i ↦ ultraAdd (f i) (g i)) ∈ Y)
    (he_mem : (fun _ : ι ↦ e) ∈ Y)
    (hI_closed : IsClosed I) (hI_ne : I.Nonempty) (hI_sub : I ⊆ Y)
    (hI_left : ∀ f ∈ Y, ∀ g ∈ I, (fun i ↦ ultraAdd (f i) (g i)) ∈ I)
    (hI_right : ∀ f ∈ I, ∀ g ∈ Y, (fun i ↦ ultraAdd (f i) (g i)) ∈ I) :
    (fun _ : ι ↦ e) ∈ I := by
  let Ye : Set (ι → Ultrafilter α) := (fun f i ↦ ultraAdd (f i) e) '' Y
  have hYe_closed : IsClosed Ye := (hY_closed.isCompact.image
    (continuous_pi fun i ↦ (continuous_ultraAdd_left e).comp (continuous_apply i))).isClosed
  obtain ⟨u, ⟨huI, u₀, _, hu_eq⟩, hu_idem⟩ := exists_coordUltraAdd_idempotent (I ∩ Ye)
    (hI_closed.inter hYe_closed)
    (by rcases hI_ne with ⟨g, hgI⟩
        exact ⟨_, hI_right g hgI _ he_mem, ⟨g, hI_sub hgI, rfl⟩⟩)
    (by rintro f ⟨hfI, _⟩ g ⟨hgI, g₀, hg₀Y, rfl⟩
        exact ⟨hI_left f (hI_sub hfI) _ hgI, ⟨fun i ↦ ultraAdd (f i) (g₀ i),
          hY_add f (hI_sub hfI) g₀ hg₀Y, funext fun i ↦ ultraAdd_assoc (f i) (g₀ i) e⟩⟩)
  have hu_right : ∀ i, ultraAdd (u i) e = u i := fun i ↦ by
    rw [← congrFun hu_eq i, ultraAdd_assoc, he_idem]
  have hvI : (fun i ↦ ultraAdd e (u i)) ∈ I := hI_left _ he_mem u huI
  have hv_eq : (fun i ↦ ultraAdd e (u i)) = fun _ ↦ e := funext fun i ↦
    eq_of_mem_minimal_closedLeftIdeal_of_idempotent hK_closed hK_add hL heL
      (hY_coord _ (hI_sub hvI) i)
      (by rw [ultraAdd_assoc, ← ultraAdd_assoc (u i) e (u i), hu_right i, congrFun hu_idem i])
      (by rw [← ultraAdd_assoc, he_idem]) (by rw [ultraAdd_assoc, hu_right i])
  exact hv_eq ▸ hvI

end Ultrafilter

/-! ### Two-Sided Rational Factorial Block Evaluation -/

namespace Combinatorics

/-- Rational number determined by base digits `d` summed over `Cneg` and `Cpos` together with
unit-digit multipliers `k₁` on `Vneg` and `k₂` on `Vpos`. -/
def rationalBlockEval (Cneg Vneg Cpos Vpos : Finset ℤ) (d : ℤ →₀ ℕ) (k₁ k₂ : ℕ) : ℚ :=
  (∑ t ∈ Cneg, (d t : ℚ) * Rat.factorialBasis t) +
    (k₁ : ℚ) * (∑ t ∈ Vneg, Rat.factorialBasis t) +
    (∑ t ∈ Cpos, (d t : ℚ) * Rat.factorialBasis t) +
    (k₂ : ℚ) * (∑ t ∈ Vpos, Rat.factorialBasis t)

/-- Explicit sum definition of `Combinatorics.rationalBlockEval`. -/
lemma rationalBlockEval_def (Cneg Vneg Cpos Vpos : Finset ℤ) (d : ℤ →₀ ℕ) (k₁ k₂ : ℕ) :
    rationalBlockEval Cneg Vneg Cpos Vpos d k₁ k₂ =
      (∑ t ∈ Cneg, (d t : ℚ) * Rat.factorialBasis t) +
        (k₁ : ℚ) * (∑ t ∈ Vneg, Rat.factorialBasis t) +
        (∑ t ∈ Cpos, (d t : ℚ) * Rat.factorialBasis t) +
        (k₂ : ℚ) * (∑ t ∈ Vpos, Rat.factorialBasis t) := by rfl

/-- When `d.support = Cneg ∪ Cpos` with `Disjoint Cneg Cpos`, `Combinatorics.rationalBlockEval`
splits as `Rat.factorialDigitsEval d` plus the two unit-digit multiples. -/
lemma rationalBlockEval_eq_factorialDigitsEval_add {Cneg Vneg Cpos Vpos : Finset ℤ} {d : ℤ →₀ ℕ}
    (hd_supp : d.support = Cneg ∪ Cpos) (hC_disj : Disjoint Cneg Cpos) (k₁ k₂ : ℕ) :
    rationalBlockEval Cneg Vneg Cpos Vpos d k₁ k₂ =
      Rat.factorialDigitsEval d + (k₁ : ℚ) * (∑ t ∈ Vneg, Rat.factorialBasis t) +
        (k₂ : ℚ) * (∑ t ∈ Vpos, Rat.factorialBasis t) := by
  rw [rationalBlockEval_def, Rat.factorialDigitsEval_def, Finsupp.sum, hd_supp,
    Finset.sum_union hC_disj]; ring

private lemma finset_sum_single_apply (s : Finset ℤ) (k : ℕ) (t : ℤ) :
    (∑ u ∈ s, Finsupp.single u k) t = if t ∈ s then k else 0 := by
  classical rw [sum_apply]; simp [Finsupp.single_apply]

private lemma support_finset_sum_single (s : Finset ℤ) (k : ℕ) :
    (∑ u ∈ s, Finsupp.single u k).support = if k = 0 then ∅ else s := by
  ext t; simp only [Finsupp.mem_support_iff, finset_sum_single_apply]; split_ifs <;> simp_all

section BlockDigits

variable {Cneg Vneg Cpos Vpos : Finset ℤ} {d : ℤ →₀ ℕ} {k₁ k₂ : ℕ}
  (hCneg : ∀ t ∈ Cneg, t < 0) (hVneg : ∀ t ∈ Vneg, t < 0)
  (hCpos : ∀ t ∈ Cpos, 0 < t) (hVpos : ∀ t ∈ Vpos, 0 < t)
  (hdisj_neg : Disjoint Cneg Vneg) (hdisj_pos : Disjoint Cpos Vpos)
  (hd_supp : d.support = Cneg ∪ Cpos) (hd_valid : Rat.IsFactorialDigits d)
  (hk₁ : ∀ t ∈ Vneg, k₁ ≤ t.natAbs) (hk₂ : ∀ t ∈ Vpos, k₂ ≤ t.natAbs)
include hCneg hVneg hCpos hVpos hdisj_neg hdisj_pos hd_supp hd_valid hk₁ hk₂

/-- Canonical factorial digits of `Combinatorics.rationalBlockEval` for a valid two-sided block
with `k₁ ≤ |t|` on `Vneg` and `k₂ ≤ |t|` on `Vpos`. -/
theorem factorialDigits_rationalBlockEval :
    (rationalBlockEval Cneg Vneg Cpos Vpos d k₁ k₂).factorialDigits =
      d + (∑ t ∈ Vneg, Finsupp.single t k₁) + (∑ t ∈ Vpos, Finsupp.single t k₂) := by
  have hC_disj : Disjoint Cneg Cpos := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    have := hCneg t h1; have := hCpos t h2; omega
  have hV_disj : Disjoint Vneg Vpos := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    have := hVneg t h1; have := hVpos t h2; omega
  refine Rat.factorialDigits_of_isFactorialDigits (Rat.isFactorialDigits_iff.mpr fun t ↦ ?_) ?_
  · simp only [FunLike.coe_add, Pi.add_apply, finset_sum_single_apply]
    by_cases h1 : t ∈ Vneg
    · have h2 : t ∉ Vpos := Finset.disjoint_left.mp hV_disj h1
      have hd0 : d t = 0 := Finsupp.notMem_support_iff.mp fun h ↦ by
        rw [hd_supp, Finset.mem_union] at h
        rcases h with hc | hc
        · exact Finset.disjoint_left.mp hdisj_neg hc h1
        · have := hVneg t h1; have := hCpos t hc; omega
      simp [h1, h2, hd0, hk₁ t h1]
    · by_cases h2 : t ∈ Vpos
      · have hd0 : d t = 0 := Finsupp.notMem_support_iff.mp fun h ↦ by
          rw [hd_supp, Finset.mem_union] at h
          rcases h with hc | hc
          · have := hCneg t hc; have := hVpos t h2; omega
          · exact Finset.disjoint_left.mp hdisj_pos hc h2
        simp [h1, h2, hd0, hk₂ t h2]
      · simp [h1, h2, hd_valid.apply_le_natAbs t]
  · rw [Rat.factorialDigitsEval_add, Rat.factorialDigitsEval_add, Rat.factorialDigitsEval_sum,
      Rat.factorialDigitsEval_sum, rationalBlockEval_eq_factorialDigitsEval_add hd_supp hC_disj]
    simp only [Rat.factorialDigitsEval_single, ← Finset.mul_sum]

/-- Full factorial support of `Combinatorics.rationalBlockEval`. -/
theorem factorialDom_rationalBlockEval :
    (rationalBlockEval Cneg Vneg Cpos Vpos d k₁ k₂).factorialDom =
      Cneg ∪ Cpos ∪ (if k₁ = 0 then ∅ else Vneg) ∪ (if k₂ = 0 then ∅ else Vpos) := by
  rw [Rat.factorialDom_def, factorialDigits_rationalBlockEval hCneg hVneg hCpos hVpos
      hdisj_neg hdisj_pos hd_supp hd_valid hk₁ hk₂,
    Finsupp.support_add_eq_union, Finsupp.support_add_eq_union, hd_supp,
    support_finset_sum_single, support_finset_sum_single]

/-- Negative factorial support of `Combinatorics.rationalBlockEval`. -/
theorem factorialDomNeg_rationalBlockEval :
    (rationalBlockEval Cneg Vneg Cpos Vpos d k₁ k₂).factorialDomNeg =
      Cneg ∪ (if k₁ = 0 then ∅ else Vneg) := by
  ext t; rw [Rat.mem_factorialDomNeg, factorialDom_rationalBlockEval hCneg hVneg hCpos hVpos
    hdisj_neg hdisj_pos hd_supp hd_valid hk₁ hk₂]; simp only [Finset.mem_union]
  refine ⟨fun ⟨h, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ((h | h) | h) | h
    · exact Or.inl h
    · have := hCpos t h; omega
    · exact Or.inr h
    · split_ifs at h <;> [simp at h; (have := hVpos t h; omega)]
  · exact h.elim (fun h ↦ ⟨Or.inl (Or.inl (Or.inl h)), hCneg t h⟩)
      fun h ↦ ⟨Or.inl (Or.inr h), by split_ifs at h <;> [simp at h; exact hVneg t h]⟩

/-- Positive factorial support of `Combinatorics.rationalBlockEval`. -/
theorem factorialDomPos_rationalBlockEval :
    (rationalBlockEval Cneg Vneg Cpos Vpos d k₁ k₂).factorialDomPos =
      Cpos ∪ (if k₂ = 0 then ∅ else Vpos) := by
  ext t; rw [Rat.mem_factorialDomPos, factorialDom_rationalBlockEval hCneg hVneg hCpos hVpos
    hdisj_neg hdisj_pos hd_supp hd_valid hk₁ hk₂]; simp only [Finset.mem_union]
  refine ⟨fun ⟨h, hgt⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ((h | h) | h) | h
    · have := hCneg t h; omega
    · exact Or.inl h
    · split_ifs at h <;> [simp at h; (have := hVneg t h; omega)]
    · exact Or.inr h
  · exact h.elim (fun h ↦ ⟨Or.inl (Or.inl (Or.inr h)), hCpos t h⟩)
      fun h ↦ ⟨Or.inr h, by split_ifs at h <;> [simp at h; exact hVpos t h]⟩

end BlockDigits

/-- Strict two-sided block ordering `Rat.factorialPrec` between evaluations of two separated
blocks. -/
theorem factorialPrec_rationalBlockEval
    {Cneg₁ Vneg₁ Cpos₁ Vpos₁ Cneg₂ Vneg₂ Cpos₂ Vpos₂ : Finset ℤ} {d₁ d₂ : ℤ →₀ ℕ} {k₁ k₂ l₁ l₂ : ℕ}
    (hCn₁ : Cneg₁.Nonempty) (hCp₁ : Cpos₁.Nonempty) (hCn₂ : Cneg₂.Nonempty) (hCp₂ : Cpos₂.Nonempty)
    (hCneg₁ : ∀ t ∈ Cneg₁, t < 0) (hVneg₁ : ∀ t ∈ Vneg₁, t < 0)
    (hCpos₁ : ∀ t ∈ Cpos₁, 0 < t) (hVpos₁ : ∀ t ∈ Vpos₁, 0 < t)
    (hdisj_neg₁ : Disjoint Cneg₁ Vneg₁) (hdisj_pos₁ : Disjoint Cpos₁ Vpos₁)
    (hd_supp₁ : d₁.support = Cneg₁ ∪ Cpos₁) (hd_valid₁ : Rat.IsFactorialDigits d₁)
    (hk₁ : ∀ t ∈ Vneg₁, k₁ ≤ t.natAbs) (hk₂ : ∀ t ∈ Vpos₁, k₂ ≤ t.natAbs)
    (hCneg₂ : ∀ t ∈ Cneg₂, t < 0) (hVneg₂ : ∀ t ∈ Vneg₂, t < 0)
    (hCpos₂ : ∀ t ∈ Cpos₂, 0 < t) (hVpos₂ : ∀ t ∈ Vpos₂, 0 < t)
    (hdisj_neg₂ : Disjoint Cneg₂ Vneg₂) (hdisj_pos₂ : Disjoint Cpos₂ Vpos₂)
    (hd_supp₂ : d₂.support = Cneg₂ ∪ Cpos₂) (hd_valid₂ : Rat.IsFactorialDigits d₂)
    (hl₁ : ∀ t ∈ Vneg₂, l₁ ≤ t.natAbs) (hl₂ : ∀ t ∈ Vpos₂, l₂ ≤ t.natAbs)
    (hsep_neg : ∀ a ∈ Cneg₂ ∪ Vneg₂, ∀ b ∈ Cneg₁ ∪ Vneg₁, a < b)
    (hsep_pos : ∀ a ∈ Cpos₁ ∪ Vpos₁, ∀ b ∈ Cpos₂ ∪ Vpos₂, a < b) :
    Rat.factorialPrec
      (rationalBlockEval Cneg₁ Vneg₁ Cpos₁ Vpos₁ d₁ k₁ k₂)
      (rationalBlockEval Cneg₂ Vneg₂ Cpos₂ Vpos₂ d₂ l₁ l₂) := by
  rw [Rat.factorialPrec_iff,
    factorialDomNeg_rationalBlockEval hCneg₁ hVneg₁ hCpos₁ hVpos₁ hdisj_neg₁ hdisj_pos₁
      hd_supp₁ hd_valid₁ hk₁ hk₂,
    factorialDomPos_rationalBlockEval hCneg₁ hVneg₁ hCpos₁ hVpos₁ hdisj_neg₁ hdisj_pos₁
      hd_supp₁ hd_valid₁ hk₁ hk₂,
    factorialDomNeg_rationalBlockEval hCneg₂ hVneg₂ hCpos₂ hVpos₂ hdisj_neg₂ hdisj_pos₂
      hd_supp₂ hd_valid₂ hl₁ hl₂,
    factorialDomPos_rationalBlockEval hCneg₂ hVneg₂ hCpos₂ hVpos₂ hdisj_neg₂ hdisj_pos₂
      hd_supp₂ hd_valid₂ hl₁ hl₂]
  have sub_if : ∀ (A B : Finset ℤ) (k : ℕ), A ∪ (if k = 0 then ∅ else B) ⊆ A ∪ B :=
    fun _ _ _ ↦ by split_ifs <;> simp
  exact ⟨hCn₁.mono Finset.subset_union_left, hCp₁.mono Finset.subset_union_left,
    hCn₂.mono Finset.subset_union_left, hCp₂.mono Finset.subset_union_left,
    fun a ha b hb ↦ hsep_neg a (sub_if _ _ _ ha) b (sub_if _ _ _ hb),
    fun a ha b hb ↦ hsep_pos a (sub_if _ _ _ ha) b (sub_if _ _ _ hb)⟩

/-! ### Farmaki–Koutsogiannis Rational Partition Theorem -/

section RationalPartitionProof

private def tailRat (M : ℕ) : Set ℚ :=
  {q : ℚ | q.factorialDomNeg.Nonempty ∧ q.factorialDomPos.Nonempty ∧
    ∀ t ∈ q.factorialDom, M < t.natAbs}

private lemma tailRat_antitone {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : tailRat M₂ ⊆ tailRat M₁ :=
  fun _ ⟨hn, hp, hgt⟩ ↦ ⟨hn, hp, fun t ht ↦ lt_of_le_of_lt h (hgt t ht)⟩

private structure BlockData where
  Cneg : Finset ℤ
  Vneg : Finset ℤ
  Cpos : Finset ℤ
  Vpos : Finset ℤ
  d : ℤ →₀ ℕ
  hne : Cneg.Nonempty ∧ Vneg.Nonempty ∧ Cpos.Nonempty ∧ Vpos.Nonempty
  hsign : (∀ t ∈ Cneg ∪ Vneg, t < 0) ∧ (∀ t ∈ Cpos ∪ Vpos, 0 < t)
  hdisj : Disjoint Cneg Vneg ∧ Disjoint Cpos Vpos
  hd : d.support = Cneg ∪ Cpos ∧ Rat.IsFactorialDigits d

namespace BlockData

private def totalSupp (B : BlockData) : Finset ℤ := B.Cneg ∪ B.Vneg ∪ B.Cpos ∪ B.Vpos

private def suppBound (B : BlockData) : ℕ := B.totalSupp.sup Int.natAbs

private def eval (B : BlockData) (k₁ k₂ : ℕ) : ℚ :=
  rationalBlockEval B.Cneg B.Vneg B.Cpos B.Vpos B.d k₁ k₂

private def Above (B : BlockData) (M : ℕ) : Prop := ∀ t ∈ B.totalSupp, M < t.natAbs

private lemma hCn (B : BlockData) : ∀ t ∈ B.Cneg, t < 0 := fun _ h ↦ B.hsign.1 _ (by simp [h])

private lemma hVn (B : BlockData) : ∀ t ∈ B.Vneg, t < 0 := fun _ h ↦ B.hsign.1 _ (by simp [h])

private lemma hCp (B : BlockData) : ∀ t ∈ B.Cpos, 0 < t := fun _ h ↦ B.hsign.2 _ (by simp [h])

private lemma hVp (B : BlockData) : ∀ t ∈ B.Vpos, 0 < t := fun _ h ↦ B.hsign.2 _ (by simp [h])

private lemma disj_C (B : BlockData) : Disjoint B.Cneg B.Cpos :=
  Finset.disjoint_left.mpr fun t h1 h2 ↦ by have := B.hCn t h1; have := B.hCp t h2; omega

private lemma above_of_le {B : BlockData} {M₁ M₂ : ℕ}
    (h : M₁ ≤ M₂) (hB : B.Above M₂) : B.Above M₁ := fun t ht ↦ lt_of_le_of_lt h (hB t ht)

private lemma exists_above (M : ℕ) : ∃ B : BlockData, B.Above M := by
  let a : ℕ := M + 1; let b : ℕ := M + 2
  let d : ℤ →₀ ℕ := Finsupp.single (-(a : ℤ)) 1 + Finsupp.single (a : ℤ) 1
  have hdisj : Disjoint (Finsupp.single (-(a : ℤ)) 1).support (Finsupp.single (a : ℤ) 1).support :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset h2); omega
  refine ⟨⟨{-(a : ℤ)}, {-(b : ℤ)}, {(a : ℤ)}, {(b : ℤ)}, d,
    ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _, Finset.singleton_nonempty _,
      Finset.singleton_nonempty _⟩,
    ⟨fun t ht ↦ by simp only [Finset.mem_union, Finset.mem_singleton] at ht; omega,
     fun t ht ↦ by simp only [Finset.mem_union, Finset.mem_singleton] at ht; omega⟩,
    ⟨by simp [a, b], by simp [a, b]⟩,
    ⟨by ext t; simp only [d, Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply,
          Finsupp.single_apply, Finset.mem_union, Finset.mem_singleton]
        by_cases h1 : -(a : ℤ) = t <;> by_cases h2 : (a : ℤ) = t <;> simp_all; omega,
     Rat.isFactorialDigits_add_of_disjoint
       (Rat.isFactorialDigits_single (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega))
       (Rat.isFactorialDigits_single (by rw [Int.natAbs_natCast]; omega)) hdisj⟩⟩, fun t ht ↦ by
    simp only [totalSupp, Finset.mem_union, Finset.mem_singleton] at ht
    rcases ht with ((rfl | rfl) | rfl) | rfl <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;>
      omega⟩

private lemma eval_mem_tailRat {B : BlockData} {M n k₁ k₂ : ℕ}
    (hB : B.Above (max M n)) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) : B.eval k₁ k₂ ∈ tailRat M := by
  have hk₁' : ∀ t ∈ B.Vneg, k₁ ≤ t.natAbs := fun t h ↦ by
    have := hB t (by simp [totalSupp, h]); omega
  have hk₂' : ∀ t ∈ B.Vpos, k₂ ≤ t.natAbs := fun t h ↦ by
    have := hB t (by simp [totalSupp, h]); omega
  refine ⟨(factorialDomNeg_rationalBlockEval B.hCn B.hVn B.hCp B.hVp B.hdisj.1 B.hdisj.2 B.hd.1
      B.hd.2 hk₁' hk₂') ▸ B.hne.1.mono Finset.subset_union_left,
    (factorialDomPos_rationalBlockEval B.hCn B.hVn B.hCp B.hVp B.hdisj.1 B.hdisj.2 B.hd.1
      B.hd.2 hk₁' hk₂') ▸ B.hne.2.2.1.mono Finset.subset_union_left, fun t ht ↦ ?_⟩
  change t ∈ (rationalBlockEval _ _ _ _ _ _ _).factorialDom at ht
  rw [factorialDom_rationalBlockEval B.hCn B.hVn B.hCp B.hVp B.hdisj.1 B.hdisj.2 B.hd.1 B.hd.2
    hk₁' hk₂'] at ht
  refine lt_of_le_of_lt (le_max_left M n) (hB t ?_)
  simp only [totalSupp, Finset.mem_union] at ht ⊢
  rcases ht with ((h | h) | h) | h <;> first | tauto | (split_ifs at h <;> [simp at h; tauto])

end BlockData

private lemma add_mem_tailRat {M : ℕ} {x : ℚ} (hx : x ∈ tailRat M) :
    ∀ y ∈ tailRat (max M (Rat.factorialSupportBound x.factorialDigits)), x + y ∈ tailRat M := by
  intro y hy
  have hdisj : Disjoint x.factorialDom y.factorialDom := Finset.disjoint_left.mpr fun t htx hty ↦ by
    have := Rat.natAbs_le_factorialSupportBound (Rat.factorialDom_def x ▸ htx)
    have := hy.2.2 t hty; omega
  refine ⟨Rat.factorialDomNeg_add_of_disjoint hdisj ▸ hx.1.mono Finset.subset_union_left,
    Rat.factorialDomPos_add_of_disjoint hdisj ▸ hx.2.1.mono Finset.subset_union_left, fun t ht ↦ ?_⟩
  rw [Rat.factorialDom_add_of_disjoint hdisj, Finset.mem_union] at ht
  exact ht.elim (hx.2.2 t) fun hty ↦ lt_of_le_of_lt (le_max_left _ _) (hy.2.2 t hty)

private def tailUltrafilters : Set (Ultrafilter ℚ) := ⋂ M : ℕ, {p : Ultrafilter ℚ | tailRat M ∈ p}

private lemma isClosed_tailUltrafilters : IsClosed tailUltrafilters :=
  isClosed_iInter fun M ↦ ultrafilter_isClosed_basic (tailRat M)

private lemma tailUltrafilters_nonempty : tailUltrafilters.Nonempty := by
  classical
  obtain ⟨p, hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (range tailRat) fun T
      hT ↦ by
    let idx : Set ℚ → ℕ := fun s ↦ if h : ∃ M, tailRat M = s then h.choose else 0
    obtain ⟨B, hB⟩ := BlockData.exists_above (T.sup idx)
    refine ⟨B.eval 0 0, mem_sInter.mpr fun s hs ↦ ?_⟩
    have hs' : ∃ M, tailRat M = s := hT hs
    have heq : tailRat (idx s) = s := by simp only [idx, hs', dite_true]; exact hs'.choose_spec
    exact heq ▸ tailRat_antitone (Finset.le_sup hs)
      (B.eval_mem_tailRat (by simpa using hB) (le_refl 0) (le_refl 0))
  exact ⟨p, mem_iInter.mpr fun M ↦ hp ⟨M, rfl⟩⟩

private lemma tailUltrafilters_add :
    ∀ p ∈ tailUltrafilters, ∀ q ∈ tailUltrafilters,
      Ultrafilter.ultraAdd p q ∈ tailUltrafilters := fun _ hp _ hq ↦ mem_iInter.mpr fun M ↦
  Ultrafilter.mem_ultraAdd.mpr (Filter.mem_of_superset (mem_iInter.mp hp M) fun x hx ↦
    Filter.mem_of_superset (mem_iInter.mp hq (max M (Rat.factorialSupportBound x.factorialDigits)))
      (add_mem_tailRat hx))

private lemma BlockData.add_disjoint_rat {M : ℕ} {x : ℚ} (hx : x ∈ tailRat M)
    {B : BlockData} (hB : B.Above M) (hdisj : Disjoint x.factorialDom B.totalSupp) :
    ∃ B' : BlockData, B'.Above M ∧ ∀ k₁ k₂ : ℕ, B'.eval k₁ k₂ = x + B.eval k₁ k₂ := by
  let B' : BlockData := ⟨x.factorialDomNeg ∪ B.Cneg, B.Vneg, x.factorialDomPos ∪ B.Cpos, B.Vpos,
    x.factorialDigits + B.d,
    ⟨B.hne.1.mono Finset.subset_union_right, B.hne.2.1,
      B.hne.2.2.1.mono Finset.subset_union_right, B.hne.2.2.2⟩,
    ⟨fun t ht ↦ (show t ∈ x.factorialDomNeg ∨ t ∈ B.Cneg ∪ B.Vneg by
        simp only [Finset.mem_union] at ht ⊢; tauto).elim
        (fun h ↦ (Rat.mem_factorialDomNeg.mp h).2) (B.hsign.1 t),
     fun t ht ↦ (show t ∈ x.factorialDomPos ∨ t ∈ B.Cpos ∪ B.Vpos by
        simp only [Finset.mem_union] at ht ⊢; tauto).elim
        (fun h ↦ (Rat.mem_factorialDomPos.mp h).2) (B.hsign.2 t)⟩,
    ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun t h1 h2 ↦
        Finset.disjoint_left.mp hdisj (Rat.mem_factorialDomNeg.mp h1).1
          (by simp [BlockData.totalSupp, h2]), B.hdisj.1⟩,
     Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun t h1 h2 ↦
        Finset.disjoint_left.mp hdisj (Rat.mem_factorialDomPos.mp h1).1
          (by simp [BlockData.totalSupp, h2]), B.hdisj.2⟩⟩,
    ⟨by rw [Finsupp.support_add_eq_union, B.hd.1, ← Rat.factorialDom_def, Rat.factorialDom_eq_union]
        ext t; simp only [Finset.mem_union]; tauto,
     Rat.isFactorialDigits_add_of_disjoint (Rat.isFactorialDigits_factorialDigits x) B.hd.2
       (Finset.disjoint_left.mpr fun t h1 h2 ↦ Finset.disjoint_left.mp hdisj
         (Rat.factorialDom_def x ▸ h1) (by
           rw [B.hd.1, Finset.mem_union] at h2; rcases h2 with h | h <;> simp [totalSupp, h]))⟩⟩
  refine ⟨B', fun t ht ↦ (show t ∈ x.factorialDom ∨ t ∈ B.totalSupp by
      simp only [totalSupp, B', Finset.mem_union, Rat.mem_factorialDomNeg,
        Rat.mem_factorialDomPos] at ht ⊢; tauto).elim (hx.2.2 t) (hB t), fun k₁ k₂ ↦ ?_⟩
  rw [eval, eval, rationalBlockEval_eq_factorialDigitsEval_add B'.hd.1 B'.disj_C,
    rationalBlockEval_eq_factorialDigitsEval_add B.hd.1 B.disj_C]
  dsimp only [B']; rw [Rat.factorialDigitsEval_add, Rat.factorialDigitsEval_factorialDigits]; ring

private lemma BlockData.add_block {M : ℕ} {B₁ B₂ : BlockData}
    (hB₁ : B₁.Above M) (hB₂ : B₂.Above (max M B₁.suppBound)) :
    ∃ B' : BlockData, B'.Above M ∧
      ∀ k₁ k₂ : ℕ, B'.eval k₁ k₂ = B₁.eval k₁ k₂ + B₂.eval k₁ k₂ := by
  have hdisj : Disjoint B₁.totalSupp B₂.totalSupp := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    have : t.natAbs ≤ B₁.suppBound := Finset.le_sup h1; have := hB₂ t h2; omega
  have sCn : ∀ B : BlockData, B.Cneg ⊆ B.totalSupp := fun _ _ h ↦ by simp [totalSupp, h]
  have sVn : ∀ B : BlockData, B.Vneg ⊆ B.totalSupp := fun _ _ h ↦ by simp [totalSupp, h]
  have sCp : ∀ B : BlockData, B.Cpos ⊆ B.totalSupp := fun _ _ h ↦ by simp [totalSupp, h]
  have sVp : ∀ B : BlockData, B.Vpos ⊆ B.totalSupp := fun _ _ h ↦ by simp [totalSupp, h]
  let B' : BlockData := ⟨B₁.Cneg ∪ B₂.Cneg, B₁.Vneg ∪ B₂.Vneg, B₁.Cpos ∪ B₂.Cpos,
    B₁.Vpos ∪ B₂.Vpos, B₁.d + B₂.d,
    ⟨B₁.hne.1.mono Finset.subset_union_left, B₁.hne.2.1.mono Finset.subset_union_left,
     B₁.hne.2.2.1.mono Finset.subset_union_left, B₁.hne.2.2.2.mono Finset.subset_union_left⟩,
    ⟨fun t ht ↦ (show t ∈ B₁.Cneg ∪ B₁.Vneg ∨ t ∈ B₂.Cneg ∪ B₂.Vneg by
        simp only [Finset.mem_union] at ht ⊢; tauto).elim (B₁.hsign.1 t) (B₂.hsign.1 t),
     fun t ht ↦ (show t ∈ B₁.Cpos ∪ B₁.Vpos ∨ t ∈ B₂.Cpos ∪ B₂.Vpos by
        simp only [Finset.mem_union] at ht ⊢; tauto).elim (B₁.hsign.2 t) (B₂.hsign.2 t)⟩,
    ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨B₁.hdisj.1, hdisj.mono (sCn B₁) (sVn B₂)⟩,
         Finset.disjoint_union_right.mpr ⟨(hdisj.mono (sVn B₁) (sCn B₂)).symm, B₂.hdisj.1⟩⟩,
     Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨B₁.hdisj.2, hdisj.mono (sCp B₁) (sVp B₂)⟩,
         Finset.disjoint_union_right.mpr ⟨(hdisj.mono (sVp B₁) (sCp B₂)).symm, B₂.hdisj.2⟩⟩⟩,
    ⟨by rw [Finsupp.support_add_eq_union, B₁.hd.1, B₂.hd.1]; ext t; simp [Finset.mem_union]; tauto,
     Rat.isFactorialDigits_add_of_disjoint B₁.hd.2 B₂.hd.2 (B₁.hd.1.symm ▸ B₂.hd.1.symm ▸
       hdisj.mono (Finset.union_subset (sCn B₁) (sCp B₁))
         (Finset.union_subset (sCn B₂) (sCp B₂)))⟩⟩
  refine ⟨B', fun t ht ↦ (show t ∈ B₁.totalSupp ∨ t ∈ B₂.totalSupp by
      simp only [totalSupp, B', Finset.mem_union] at ht ⊢; tauto).elim
    (hB₁ t) ((B₂.above_of_le (le_max_left M B₁.suppBound) hB₂) t), fun k₁ k₂ ↦ ?_⟩
  rw [eval, eval, eval, rationalBlockEval_eq_factorialDigitsEval_add B'.hd.1 B'.disj_C,
    rationalBlockEval_eq_factorialDigitsEval_add B₁.hd.1 B₁.disj_C,
    rationalBlockEval_eq_factorialDigitsEval_add B₂.hd.1 B₂.disj_C]
  dsimp only [B']; rw [Rat.factorialDigitsEval_add,
    Finset.sum_union (hdisj.mono (sVn B₁) (sVn B₂)),
    Finset.sum_union (hdisj.mono (sVp B₁) (sVp B₂))]; ring

private lemma coordUltraAdd_mem_iInter_closure {J : Type*} {A B C : ℕ → Set (J → ℚ)}
    (hstep : ∀ M : ℕ, ∀ h ∈ A M, ∃ N : ℕ, ∀ k ∈ B N, (fun j ↦ h j + k j) ∈ C M)
    {p q : J → Ultrafilter ℚ}
    (hp : p ∈ ⋂ M, closure ((fun f : J → ℚ ↦ fun j ↦ (pure (f j) : Ultrafilter ℚ)) '' A M))
    (hq : q ∈ ⋂ N, closure ((fun f : J → ℚ ↦ fun j ↦ (pure (f j) : Ultrafilter ℚ)) '' B N)) :
    (fun j ↦ Ultrafilter.ultraAdd (p j) (q j)) ∈
      ⋂ M, closure ((fun f : J → ℚ ↦ fun j ↦ (pure (f j) : Ultrafilter ℚ)) '' C M) := by
  rw [mem_iInter] at hp hq ⊢; intro M
  refine closure_minimal ?_ (isClosed_closure.preimage (continuous_pi fun j ↦
    (Ultrafilter.continuous_ultraAdd_left (q j)).comp (continuous_apply j))) (hp M)
  rintro _ ⟨h, hhA, rfl⟩; obtain ⟨N, hN⟩ := hstep M h hhA
  refine closure_minimal ?_ (isClosed_closure.preimage (continuous_pi fun j ↦
    (Ultrafilter.continuous_ultraAdd_pure (h j)).comp (continuous_apply j))) (hq N)
  rintro _ ⟨k, hkB, rfl⟩
  exact subset_closure ⟨fun j ↦ h j + k j, hN k hkB,
    funext fun j ↦ (Ultrafilter.ultraAdd_pure_pure (h j) (k j)).symm⟩

private lemma exists_block_in_minimal_idempotent {L : Set (Ultrafilter ℚ)}
    (hL : Minimal (Ultrafilter.IsClosedLeftIdeal tailUltrafilters) L)
    {e : Ultrafilter ℚ} (heL : e ∈ L) (he_idem : Ultrafilter.ultraAdd e e = e)
    (n M : ℕ) {A : Set ℚ} (hA : A ∈ e) :
    ∃ B : BlockData, B.Above M ∧ ∀ k₁ ≤ n, ∀ k₂ ≤ n, B.eval k₁ k₂ ∈ A := by
  let J := Fin (n + 1) × Fin (n + 1)
  let emb : (J → ℚ) → (J → Ultrafilter ℚ) := fun f j ↦ pure (f j)
  let E : ℕ → Set (J → ℚ) := fun m ↦ {f | ∃ q ∈ tailRat m, f = fun _ ↦ q}
  let G : ℕ → Set (J → ℚ) := fun m ↦
    {f | ∃ B : BlockData, B.Above m ∧ f = fun j : J ↦ B.eval j.1.val j.2.val}
  let Y : Set (J → Ultrafilter ℚ) := ⋂ m : ℕ, closure (emb '' (E m ∪ G m))
  let I : Set (J → Ultrafilter ℚ) := ⋂ m : ℕ, closure (emb '' G m)
  have hI_ne : I.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m ↦ closure (emb '' G m))
    (fun m ↦ closure_mono (image_mono (by
      rintro _ ⟨B, hB, rfl⟩; exact ⟨B, B.above_of_le (Nat.le_succ m) hB, rfl⟩)))
    (fun m ↦ by rcases BlockData.exists_above m with ⟨B, hB⟩
                exact ⟨emb _, subset_closure ⟨_, ⟨B, hB, rfl⟩, rfl⟩⟩)
    isClosed_closure.isCompact (fun _ ↦ isClosed_closure)
  have he_mem_Y : (fun _ : J ↦ e) ∈ Y := mem_iInter.mpr fun m ↦ mem_closure_iff.mpr fun U hU h ↦ by
    rcases ultrafilterBasis_is_basis.mem_nhds_iff.mp
      ((hU.preimage (continuous_pi fun _ ↦ continuous_id)).mem_nhds h) with ⟨_, ⟨s, rfl⟩, hse, hsU⟩
    rcases Filter.nonempty_of_mem (Filter.inter_mem hse
      (mem_iInter.mp (hL.prop.2.2.1 heL) m)) with ⟨q, hqs, hqm⟩
    exact ⟨emb fun _ ↦ q, hsU hqs, _, Or.inl ⟨q, hqm, rfl⟩, rfl⟩
  have hY_coord : ∀ f ∈ Y, ∀ j : J, f j ∈ tailUltrafilters := fun f hf j ↦ mem_iInter.mpr fun m ↦
    mem_preimage.mp (closure_minimal (by
      rintro _ ⟨h, ⟨q, hq, rfl⟩ | ⟨B, hB, rfl⟩, rfl⟩
      · exact tailRat_antitone (le_max_left m n) hq
      · exact B.eval_mem_tailRat hB (Nat.lt_succ_iff.mp j.1.isLt) (Nat.lt_succ_iff.mp j.2.isLt))
      ((ultrafilter_isClosed_basic (tailRat m)).preimage (continuous_apply j))
      (mem_iInter.mp hf (max m n)))
  have hadd_xB : ∀ {m : ℕ} {x : ℚ} (_ : x ∈ tailRat m) {B : BlockData}
      (_ : B.Above (max m (Rat.factorialSupportBound x.factorialDigits))),
      (fun j : J ↦ x + B.eval j.1.val j.2.val) ∈ G m := fun {m x} hx {B} hB ↦ by
    obtain ⟨B', hB', heq⟩ := BlockData.add_disjoint_rat hx (B.above_of_le (le_max_left _ _) hB)
      (Finset.disjoint_left.mpr fun t htx htB ↦ by
        have := Rat.natAbs_le_factorialSupportBound (Rat.factorialDom_def _ ▸ htx)
        have := hB t htB; omega)
    exact ⟨B', hB', funext fun j ↦ (heq j.1.val j.2.val).symm⟩
  have hstep_GE : ∀ m, ∀ h ∈ G m, ∃ N, ∀ k ∈ E N ∪ G N, (fun j ↦ h j + k j) ∈ G m := by
    rintro m _ ⟨B₁, hB₁, rfl⟩; refine ⟨max m B₁.suppBound, fun k hk ↦ ?_⟩
    rcases hk with ⟨y, hy, rfl⟩ | ⟨B₂, hB₂, rfl⟩
    · obtain ⟨B', hB', heq⟩ := BlockData.add_disjoint_rat (tailRat_antitone (le_max_left _ _) hy)
        hB₁ (Finset.disjoint_left.mpr fun t hty htB ↦ by
          have : t.natAbs ≤ B₁.suppBound := Finset.le_sup htB; have := hy.2.2 t hty; omega)
      exact ⟨B', hB', funext fun j ↦ by rw [heq, add_comm]⟩
    · obtain ⟨B', hB', heq⟩ := BlockData.add_block hB₁ hB₂
      exact ⟨B', hB', funext fun j ↦ (heq j.1.val j.2.val).symm⟩
  have he_in_I : (fun _ : J ↦ e) ∈ I :=
    Ultrafilter.diag_mem_ideal_of_minimal_idempotent isClosed_tailUltrafilters
      tailUltrafilters_add hL heL he_idem (isClosed_iInter fun _ ↦ isClosed_closure) hY_coord
      (fun _ hf _ hg ↦ coordUltraAdd_mem_iInter_closure (by
        rintro m h (⟨x, hx, rfl⟩ | hG)
        · refine ⟨max m (Rat.factorialSupportBound x.factorialDigits), fun k hk ↦ ?_⟩
          rcases hk with ⟨y, hy, rfl⟩ | ⟨B₂, hB₂, rfl⟩
          · exact Or.inl ⟨x + y, add_mem_tailRat hx y hy, rfl⟩
          · exact Or.inr (hadd_xB hx hB₂)
        · obtain ⟨N, hN⟩ := hstep_GE m h hG; exact ⟨N, fun k hk ↦ Or.inr (hN k hk)⟩) hf hg)
      he_mem_Y (isClosed_iInter fun _ ↦ isClosed_closure) hI_ne
      (iInter_mono fun _ ↦ closure_mono (image_mono subset_union_right))
      (fun _ hf _ hg ↦ coordUltraAdd_mem_iInter_closure (by
        rintro m h (⟨x, hx, rfl⟩ | hG)
        · exact ⟨max m (Rat.factorialSupportBound x.factorialDigits),
            by rintro _ ⟨B₂, hB₂, rfl⟩; exact hadd_xB hx hB₂⟩
        · obtain ⟨N, hN⟩ := hstep_GE m h hG; exact ⟨N, fun k hk ↦ hN k (Or.inr hk)⟩) hf hg)
      (fun _ hf _ hg ↦ coordUltraAdd_mem_iInter_closure hstep_GE hf hg)
  rcases mem_closure_iff.mp (mem_iInter.mp he_in_I M) {g : J → Ultrafilter ℚ | ∀ j : J, A ∈ g j}
      (by rw [show {g : J → Ultrafilter ℚ | ∀ j : J, A ∈ g j} =
            ⋂ j : J, (fun g : J → Ultrafilter ℚ ↦ g j) ⁻¹' {u | A ∈ u} by ext g; simp]
          exact isOpen_iInter_of_finite fun j ↦
            (ultrafilter_isOpen_basic A).preimage (continuous_apply j)) (fun _ ↦ hA) with
    ⟨_, hgU, _, ⟨B, hB, rfl⟩, rfl⟩
  exact ⟨B, hB, fun k₁ hk₁ k₂ hk₂ ↦
    hgU (⟨k₁, Nat.lt_succ_of_le hk₁⟩, ⟨k₂, Nat.lt_succ_of_le hk₂⟩)⟩

private structure StepState (A₀ : Set ℚ) where
  S : Finset ℚ
  M : ℕ
  hS : ∀ x ∈ S, x ∈ A₀

end RationalPartitionProof

/-- **Farmaki–Koutsogiannis Rational Partition Theorem**: for every finite cover
`⋃ i, Q i = Set.univ` of `ℚ`, there exist a cell index `i₀`, sequences of nonempty finite support
sets `Cneg, Vneg : ℕ+ → Finset ℤ` (negative) and `Cpos, Vpos : ℕ+ → Finset ℤ` (positive), and base
digit sequences `d : ℕ+ → (ℤ →₀ ℕ)` such that each block is valid and supported strictly beyond
`n`, consecutive blocks are strictly separated on both sides (so `Rat.factorialPrec` holds for all
multipliers `0 ≤ k₁, k₂ ≤ n`, `0 ≤ l₁, l₂ ≤ n + 1`), and for every choice `0 ≤ k₁ n, k₂ n ≤ n`,
the finite-sum set `Combinatorics.finSumSet` lies inside `Q i₀`. -/
theorem exists_rational_partition_blocks {ι : Type*} [Finite ι] (Q : ι → Set ℚ)
    (hQ : ⋃ i, Q i = Set.univ) :
    ∃ (i₀ : ι) (Cneg Vneg Cpos Vpos : ℕ+ → Finset ℤ) (d : ℕ+ → (ℤ →₀ ℕ)),
      (∀ n : ℕ+,
        (Cneg n).Nonempty ∧ (Vneg n).Nonempty ∧ (Cpos n).Nonempty ∧ (Vpos n).Nonempty ∧
        (∀ t ∈ Cneg n, t < 0) ∧ (∀ t ∈ Vneg n, t < 0) ∧
        (∀ t ∈ Cpos n, 0 < t) ∧ (∀ t ∈ Vpos n, 0 < t) ∧
        Disjoint (Cneg n) (Vneg n) ∧ Disjoint (Cpos n) (Vpos n) ∧
        (d n).support = Cneg n ∪ Cpos n ∧ Rat.IsFactorialDigits (d n) ∧
        ∀ t ∈ Cneg n ∪ Vneg n ∪ Cpos n ∪ Vpos n, (n : ℕ) < t.natAbs) ∧
      (∀ n : ℕ+,
        (∀ a ∈ Cneg (n + 1) ∪ Vneg (n + 1), ∀ b ∈ Cneg n ∪ Vneg n, a < b) ∧
        (∀ a ∈ Cpos n ∪ Vpos n, ∀ b ∈ Cpos (n + 1) ∪ Vpos (n + 1), a < b)) ∧
      (∀ n : ℕ+, ∀ k₁ k₂ l₁ l₂ : ℕ,
        k₁ ≤ (n : ℕ) → k₂ ≤ (n : ℕ) → l₁ ≤ ((n + 1 : ℕ+) : ℕ) → l₂ ≤ ((n + 1 : ℕ+) : ℕ) →
        Rat.factorialPrec
          (rationalBlockEval (Cneg n) (Vneg n) (Cpos n) (Vpos n) (d n) k₁ k₂)
          (rationalBlockEval (Cneg (n + 1)) (Vneg (n + 1)) (Cpos (n + 1)) (Vpos (n + 1))
            (d (n + 1)) l₁ l₂)) ∧
      (∀ k₁ k₂ : ℕ+ → ℕ, (∀ n : ℕ+, k₁ n ≤ (n : ℕ) ∧ k₂ n ≤ (n : ℕ)) →
        finSumSet (fun n ↦ rationalBlockEval (Cneg n) (Vneg n) (Cpos n) (Vpos n)
          (d n) (k₁ n) (k₂ n)) ⊆ Q i₀) := by
  classical
  obtain ⟨L, hL, e, heL, he_idem⟩ := Ultrafilter.exists_minimal_closedLeftIdeal_and_idempotent
    tailUltrafilters isClosed_tailUltrafilters tailUltrafilters_nonempty tailUltrafilters_add
  obtain ⟨i₀, _, hi₀⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp
    (show (⋃ i ∈ (univ : Set ι), Q i) ∈ e by rw [biUnion_univ, hQ]; exact Filter.univ_mem)
  let A₀ : Set ℚ := Q i₀ ∩ {x : ℚ | {y : ℚ | x + y ∈ Q i₀} ∈ e}
  have hA₀ : A₀ ∈ e := Filter.inter_mem hi₀ (Ultrafilter.mem_ultraAdd.mp (he_idem.symm ▸ hi₀))
  have hshift : ∀ x ∈ A₀, {y : ℚ | x + y ∈ A₀} ∈ e := fun x hx ↦ Filter.inter_mem hx.2 <| by
    have h1' : {y : ℚ | {z : ℚ | x + (y + z) ∈ Q i₀} ∈ e} ∈ (e : Filter ℚ) :=
      Ultrafilter.mem_ultraAdd.mp (he_idem.symm ▸ (hx.2 : {y : ℚ | x + y ∈ Q i₀} ∈ e))
    simpa only [← add_assoc] using h1'
  have hex_step : ∀ (m : ℕ) (st : StepState A₀),
      ∃ B : BlockData, B.Above (max (m + 1) st.M) ∧
        ∀ k₁ ≤ m + 1, ∀ k₂ ≤ m + 1, B.eval k₁ k₂ ∈ A₀ ∧ ∀ x ∈ st.S, x + B.eval k₁ k₂ ∈ A₀ := by
    intro m st
    obtain ⟨B, hBa, hBm⟩ := exists_block_in_minimal_idempotent hL heL he_idem (m + 1)
      (max (m + 1) st.M) (Filter.inter_mem hA₀
        ((Filter.biInter_finset_mem st.S).mpr fun x hx ↦ hshift x (st.hS x hx)))
    exact ⟨B, hBa, fun k₁ hk₁ k₂ hk₂ ↦
      ⟨(hBm k₁ hk₁ k₂ hk₂).1, fun x hx ↦ mem_iInter₂.mp (hBm k₁ hk₁ k₂ hk₂).2 x hx⟩⟩
  let nextState : (m : ℕ) → StepState A₀ → StepState A₀ := fun m st ↦
    let B := (hex_step m st).choose
    let E := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).image fun p ↦ B.eval p.1 p.2
    ⟨st.S ∪ E ∪ (st.S ×ˢ E).image fun p ↦ p.1 + p.2, max (max (m + 1) st.M) B.suppBound,
      fun z hz ↦ by
        have hs := (hex_step m st).choose_spec.2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
          E] at hz
        rcases hz with (hz | ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩) |
            ⟨⟨x, y⟩, ⟨hx, ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩⟩, rfl⟩
        · exact st.hS z hz
        · exact (hs k₁ (by omega) k₂ (by omega)).1
        · exact (hs k₁ (by omega) k₂ (by omega)).2 x hx⟩
  let st : ℕ → StepState A₀ := Nat.rec ⟨∅, 0, by simp⟩ nextState
  let B : ℕ → BlockData := fun m ↦ (hex_step m (st m)).choose
  have hB_above : ∀ m, (B m).Above (max (m + 1) (st m).M) :=
    fun m ↦ (hex_step m (st m)).choose_spec.1
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → (st a).S ⊆ (st b).S := fun hab ↦ by
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hsum_mem : ∀ (k₁ k₂ : ℕ → ℕ), (∀ m, k₁ m ≤ m + 1 ∧ k₂ m ≤ m + 1) →
      ∀ (F : Finset ℕ) (hF : F.Nonempty),
        (∑ m ∈ F, (B m).eval (k₁ m) (k₂ m)) ∈ (st (F.max' hF + 1)).S := by
    intro k₁ k₂ hk F; induction F using Finset.strongInduction with
    | H F ih =>
      intro hF; let m₀ := F.max' hF; have hm₀ : m₀ ∈ F := Finset.max'_mem F hF
      have hE : (B m₀).eval (k₁ m₀) (k₂ m₀) ∈
          (Finset.range (m₀ + 2) ×ˢ Finset.range (m₀ + 2)).image fun p ↦ (B m₀).eval p.1 p.2 :=
        Finset.mem_image.mpr ⟨(k₁ m₀, k₂ m₀), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by have := (hk m₀).1; omega),
           Finset.mem_range.mpr (by have := (hk m₀).2; omega)⟩, rfl⟩
      rw [← Finset.add_sum_erase _ _ hm₀]
      rcases (F.erase m₀).eq_empty_or_nonempty with hemp | hne'
      · rw [hemp, Finset.sum_empty, add_zero]
        exact Finset.subset_union_left (Finset.subset_union_right hE)
      · have hlt : (F.erase m₀).max' hne' < m₀ :=
          lt_of_le_of_ne (Finset.le_max' F _ (Finset.mem_erase.mp (Finset.max'_mem _ hne')).2)
            (Finset.mem_erase.mp (Finset.max'_mem _ hne')).1
        rw [add_comm ((B m₀).eval _ _)]
        exact Finset.subset_union_right (Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr
          ⟨hS_mono (Nat.succ_le_of_lt hlt) (ih _ (Finset.erase_ssubset hm₀) hne'), hE⟩, rfl⟩)
  let Bp : ℕ+ → BlockData := fun n ↦ B ((n : ℕ) - 1)
  have hgt : ∀ (n : ℕ+) (t : ℤ), t ∈ (Bp n).totalSupp → (n : ℕ) < t.natAbs := fun n t ht ↦ by
    have := Nat.sub_add_cancel n.pos
    have := lt_of_le_of_lt (le_max_left _ (st ((n : ℕ) - 1)).M) (hB_above ((n : ℕ) - 1) t ht); omega
  have hsep_abs : ∀ (n : ℕ+) (a b : ℤ), a ∈ (Bp n).totalSupp →
      b ∈ (Bp (n + 1)).totalSupp → a.natAbs < b.natAbs := fun n a b ha hb ↦ by
    have hm : ((n + 1 : ℕ+) : ℕ) - 1 = (n : ℕ) - 1 + 1 := by
      have := n.pos; simp only [PNat.add_coe, PNat.val_ofNat]; omega
    rw [show Bp (n + 1) = B ((n : ℕ) - 1 + 1) by simp only [Bp, hm]] at hb
    have : a.natAbs ≤ (B ((n : ℕ) - 1)).suppBound := Finset.le_sup ha
    have : (B ((n : ℕ) - 1)).suppBound ≤ (st ((n : ℕ) - 1 + 1)).M := le_max_right _ _
    have := lt_of_le_of_lt (le_max_right _ _) (hB_above ((n : ℕ) - 1 + 1) b hb); omega
  have hsep : ∀ n : ℕ+,
      (∀ a ∈ (Bp (n + 1)).Cneg ∪ (Bp (n + 1)).Vneg, ∀ b ∈ (Bp n).Cneg ∪ (Bp n).Vneg, a < b) ∧
      (∀ a ∈ (Bp n).Cpos ∪ (Bp n).Vpos, ∀ b ∈ (Bp (n + 1)).Cpos ∪ (Bp (n + 1)).Vpos, a < b) :=
    fun n ↦ ⟨fun a ha b hb ↦ by
      have := (Bp _).hsign.1 a ha; have := (Bp _).hsign.1 b hb
      have := hsep_abs n b a (by simp only [BlockData.totalSupp, Finset.mem_union] at hb ⊢; tauto)
        (by simp only [BlockData.totalSupp, Finset.mem_union] at ha ⊢; tauto); omega,
     fun a ha b hb ↦ by
      have := (Bp _).hsign.2 a ha; have := (Bp _).hsign.2 b hb
      have := hsep_abs n a b (by simp only [BlockData.totalSupp, Finset.mem_union] at ha ⊢; tauto)
        (by simp only [BlockData.totalSupp, Finset.mem_union] at hb ⊢; tauto); omega⟩
  refine ⟨i₀, fun n ↦ (Bp n).Cneg, fun n ↦ (Bp n).Vneg, fun n ↦ (Bp n).Cpos, fun n ↦ (Bp n).Vpos,
    fun n ↦ (Bp n).d, fun n ↦ ⟨(Bp n).hne.1, (Bp n).hne.2.1, (Bp n).hne.2.2.1, (Bp n).hne.2.2.2,
      (Bp n).hCn, (Bp n).hVn, (Bp n).hCp, (Bp n).hVp, (Bp n).hdisj.1, (Bp n).hdisj.2, (Bp n).hd.1,
      (Bp n).hd.2, hgt n⟩, hsep, fun n k₁ k₂ l₁ l₂ hk₁ hk₂ hl₁ hl₂ ↦
      factorialPrec_rationalBlockEval (Bp n).hne.1 (Bp n).hne.2.2.1 (Bp _).hne.1 (Bp _).hne.2.2.1
        (Bp n).hCn (Bp n).hVn (Bp n).hCp (Bp n).hVp (Bp n).hdisj.1 (Bp n).hdisj.2 (Bp n).hd.1
        (Bp n).hd.2 (fun t h ↦ le_trans hk₁ (le_of_lt (hgt n t (by simp [BlockData.totalSupp, h]))))
        (fun t h ↦ le_trans hk₂ (le_of_lt (hgt n t (by simp [BlockData.totalSupp, h]))))
        (Bp _).hCn (Bp _).hVn (Bp _).hCp (Bp _).hVp (Bp _).hdisj.1 (Bp _).hdisj.2 (Bp _).hd.1
        (Bp _).hd.2
        (fun t h ↦ le_trans hl₁ (le_of_lt (hgt (n + 1) t (by simp [BlockData.totalSupp, h]))))
        (fun t h ↦ le_trans hl₂ (le_of_lt (hgt (n + 1) t (by simp [BlockData.totalSupp, h]))))
        (hsep n).1 (hsep n).2, fun k₁ k₂ hk x hx ↦ ?_⟩
  rcases mem_finSumSet_iff.mp hx with ⟨F, hF, rfl⟩
  let g : ℕ+ → ℕ := fun n ↦ (n : ℕ) - 1
  have hsum_eq : (∑ n ∈ F, (Bp n).eval (k₁ n) (k₂ n)) =
      ∑ m ∈ F.image g, (B m).eval (k₁ m.succPNat) (k₂ m.succPNat) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (Nat.pred_inj a.pos b.pos hab) :
      Set.InjOn g F)]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [show (g n).succPNat = n from Subtype.ext (Nat.sub_add_cancel n.pos)]
  exact hsum_eq.symm ▸ ((st ((F.image g).max' (hF.image g) + 1)).hS _
    (hsum_mem _ _ (fun m ↦ hk m.succPNat) (F.image g) (hF.image g))).1

/-- **Isolated Rational Block Corollary**: for every finite cover `⋃ i, Q i = Set.univ` of `ℚ`
and arbitrary `k, M : ℕ`, there exist `i₀` and rationals `c, vneg, vpos : ℚ` with pairwise
disjoint factorial supports strictly beyond `max k M`, unit digits on `vneg` (negative support)
and `vpos` (positive support), nonempty two-sided support on `c`, and
`c + k₁ * vneg + k₂ * vpos ∈ Q i₀` for all `0 ≤ k₁, k₂ ≤ k`. -/
theorem exists_isolated_rational_block {ι : Type*} [Finite ι] (Q : ι → Set ℚ)
    (hQ : ⋃ i, Q i = Set.univ) (k M : ℕ) :
    ∃ (i₀ : ι) (c vneg vpos : ℚ),
      c.factorialDomNeg.Nonempty ∧ c.factorialDomPos.Nonempty ∧
      vneg.factorialDomNeg.Nonempty ∧ vneg.factorialDomPos = ∅ ∧
      vpos.factorialDomPos.Nonempty ∧ vpos.factorialDomNeg = ∅ ∧
      (∀ t : ℤ, vneg.factorialDigits t ≤ 1) ∧ (∀ t : ℤ, vpos.factorialDigits t ≤ 1) ∧
      Disjoint c.factorialDom vneg.factorialDom ∧ Disjoint c.factorialDom vpos.factorialDom ∧
      Disjoint vneg.factorialDom vpos.factorialDom ∧
      (∀ t ∈ c.factorialDom ∪ vneg.factorialDom ∪ vpos.factorialDom, max k M < t.natAbs) ∧
      ∀ k₁ k₂ : ℕ, k₁ ≤ k → k₂ ≤ k → c + (k₁ : ℚ) * vneg + (k₂ : ℚ) * vpos ∈ Q i₀ := by
  obtain ⟨i₀, Cneg, Vneg, Cpos, Vpos, d, hvalid, _, _, hFS⟩ := exists_rational_partition_blocks Q hQ
  let n : ℕ+ := (max k M).succPNat
  obtain ⟨hCn, hVn, hCp, hVp, hCneg, hVneg, hCpos, hVpos, hdn, hdp, hdsupp, hdval, hgt⟩ := hvalid n
  let c := Rat.factorialDigitsEval (d n)
  let vneg := ∑ t ∈ Vneg n, Rat.factorialBasis t; let vpos := ∑ t ∈ Vpos n, Rat.factorialBasis t
  have hdj : ∀ {A B : Finset ℤ}, (∀ t ∈ A, t < 0) → (∀ t ∈ B, 0 < t) → Disjoint A B :=
    fun hA hB ↦ Finset.disjoint_left.mpr fun t h1 h2 ↦ by have := hA t h1; have := hB t h2; omega
  have hc_dom : c.factorialDom = Cneg n ∪ Cpos n :=
    (Rat.factorialDom_def c).trans ((Rat.factorialDigits_of_isFactorialDigits hdval rfl) ▸ hdsupp)
  have hunit : ∀ (V : Finset ℤ), (∀ t ∈ V, 1 ≤ t.natAbs) →
      (∑ t ∈ V, Rat.factorialBasis t).factorialDigits = ∑ t ∈ V, Finsupp.single t 1 ∧
      (∑ t ∈ V, Rat.factorialBasis t).factorialDom = V := fun V hV ↦ by
    have hdig : (∑ t ∈ V, Rat.factorialBasis t).factorialDigits = ∑ t ∈ V, Finsupp.single t 1 :=
      Rat.factorialDigits_of_isFactorialDigits (Rat.isFactorialDigits_iff.mpr fun t ↦ by
        rw [finset_sum_single_apply]; split_ifs with ht <;> [exact hV t ht; exact Nat.zero_le _])
        (by rw [Rat.factorialDigitsEval_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp)
    exact ⟨hdig, by rw [Rat.factorialDom_def, hdig, support_finset_sum_single]; simp⟩
  obtain ⟨hvneg_dig, hvneg_dom⟩ := hunit (Vneg n) fun t h ↦ by have := hgt t (by simp [h]); omega
  obtain ⟨hvpos_dig, hvpos_dom⟩ := hunit (Vpos n) fun t h ↦ by have := hgt t (by simp [h]); omega
  refine ⟨i₀, c, vneg, vpos,
    hCn.imp fun t h ↦ Rat.mem_factorialDomNeg.mpr ⟨hc_dom ▸ Finset.mem_union_left _ h, hCneg t h⟩,
    hCp.imp fun t h ↦ Rat.mem_factorialDomPos.mpr ⟨hc_dom ▸ Finset.mem_union_right _ h, hCpos t h⟩,
    hVn.imp fun t h ↦ Rat.mem_factorialDomNeg.mpr ⟨hvneg_dom ▸ h, hVneg t h⟩,
    Finset.eq_empty_of_forall_notMem fun t h ↦ by
      rcases Rat.mem_factorialDomPos.mp h with ⟨ht, hp⟩; have := hVneg t (hvneg_dom ▸ ht); omega,
    hVp.imp fun t h ↦ Rat.mem_factorialDomPos.mpr ⟨hvpos_dom ▸ h, hVpos t h⟩,
    Finset.eq_empty_of_forall_notMem fun t h ↦ by
      rcases Rat.mem_factorialDomNeg.mp h with ⟨ht, hn⟩; have := hVpos t (hvpos_dom ▸ ht); omega,
    fun t ↦ by rw [hvneg_dig, finset_sum_single_apply]; split_ifs <;> omega,
    fun t ↦ by rw [hvpos_dig, finset_sum_single_apply]; split_ifs <;> omega,
    hc_dom ▸ hvneg_dom ▸ Finset.disjoint_union_left.mpr ⟨hdn, (hdj hVneg hCpos).symm⟩,
    hc_dom ▸ hvpos_dom ▸ Finset.disjoint_union_left.mpr ⟨hdj hCneg hVpos, hdp⟩,
    hvneg_dom ▸ hvpos_dom ▸ hdj hVneg hVpos,
    fun t ht ↦ by
      rw [hc_dom, hvneg_dom, hvpos_dom] at ht
      have := hgt t (by simp only [Finset.mem_union] at ht ⊢; tauto); change max k M + 1 < _ at this
      omega,
    fun k₁ k₂ hk₁ hk₂ ↦ by
      rw [(rationalBlockEval_eq_factorialDigitsEval_add hdsupp (hdj hCneg hCpos) k₁ k₂).symm]
      simpa using hFS (fun m ↦ if m = n then k₁ else 0) (fun m ↦ if m = n then k₂ else 0) (fun m ↦
        by split_ifs with hm <;> [subst hm; exact ⟨Nat.zero_le _, Nat.zero_le _⟩]
           change _ ≤ max k M + 1 ∧ _ ≤ max k M + 1; omega) (apply_mem_finSumSet _ n)⟩

end Combinatorics

end
