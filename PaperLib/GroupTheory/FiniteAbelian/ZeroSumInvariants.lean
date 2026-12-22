module

public import PaperLib.GroupTheory.FiniteAbelian.Olson
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Finset.Interval
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Set.Card

/-!
# Zero-Sum Invariants, Cross Numbers, and Narkiewicz Constants of Finite Abelian Groups

This module develops the zero-sum sequence theory of finite abelian groups in the free commutative
monoid `Multiset G`, extending `PaperLib.GroupTheory.FiniteAbelian.{Davenport, Olson}` and
`TauCeti.GroupTheory.FiniteAbelian.InvariantFactors` with:
* the small Davenport constant $d(G) = D(G) - 1$, small invariant-factor bound
  $d^*(G) = D^*(G) - 1$, and Davenport excess $\delta(G) = D(G) - D^*(G) = d(G) - d^*(G)$;
* zero-sum-free sequences (`AddCommMonoid.IsZeroSumFreeSeq`) and minimal zero-sum sequences
  (`AddCommMonoid.IsMinimalZeroSumSeq`) in `Multiset M`, bridged to `Fin n → M` and $D(G)$;
* Krause's cross number $\mathsf{k}(S) = \sum_{g \in S} \mathrm{ord}(g)^{-1}$ and little cross
  number $\mathsf{k}(G) = \sup\{\mathsf{k}(S) \mid S \text{ zero-sum-free over } G\}$;
* the squarefree labeling map $\tau : \mathrm{Multiset}\,G \to \mathrm{Multiset}\,(G \times
  \mathbb{N})$, labeled minimal zero-sum factorizations $\mathsf{Z}(\tau(B))$, and Narkiewicz's
  $k$-th factorization constants $\mathsf{N}_k(G)$, including the Geroldinger--Halter-Koch chain
  $D(G) \le \mathsf{N}_1(G) \le \cdots \le \mathsf{N}_k(G) \le \mathsf{N}_1(G) + (k - 1)\,D(G)$.

## Main declarations

* **Small Davenport constant, small invariant-factor bound, and Davenport excess**:
  `AddCommGroup.smallDavenportConstant`, `AddCommGroup.smallInvariantFactorBound`,
  `AddCommGroup.davenportExcess`,
  `AddCommGroup.davenportConstant_eq_smallDavenportConstant_add_one`,
  `AddCommGroup.invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one`,
  `AddCommGroup.davenportExcess_eq_small_sub`,
  `AddCommGroup.smallInvariantFactorBound_le_smallDavenportConstant`,
  `AddCommGroup.smallInvariantFactorBound_zmod`, `AddCommGroup.smallDavenportConstant_zmod`.
* **Zero-sum-free and minimal zero-sum sequences in `Multiset M`**:
  `AddCommMonoid.IsZeroSumFreeSeq`, `AddCommMonoid.IsMinimalZeroSumSeq`,
  `AddCommMonoid.isZeroSumFree_iff_isZeroSumFreeSeq_ofFn`, `AddEquiv.isZeroSumFreeSeq_map_iff`,
  `AddEquiv.isMinimalZeroSumSeq_map_iff`,
  `AddCommMonoid.IsMinimalZeroSumSeq.card_le_davenportConstant`,
  `AddCommGroup.lt_davenportConstant_iff_exists_isZeroSumFreeSeq`,
  `AddCommGroup.le_smallDavenportConstant_of_isZeroSumFreeSeq`,
  `AddCommGroup.exists_isZeroSumFreeSeq_smallDavenportConstant`.
* **Cross number and little cross number**:
  `AddCommMonoid.crossNumber`, `AddCommMonoid.crossNumber_mono`,
  `AddCommMonoid.crossNumber_map_of_injective`, `AddCommMonoid.crossNumber_map_addEquiv`,
  `AddCommGroup.littleCrossNumber`, `AddCommGroup.bddAbove_crossNumber_isZeroSumFreeSeq`,
  `AddCommGroup.crossNumber_le_littleCrossNumber_of_isZeroSumFreeSeq`,
  `AddCommGroup.littleCrossNumber_le_smallDavenportConstant`,
  `AddCommGroup.littleCrossNumber_congr`.
* **Squarefree labeling, labeled factorizations, and Narkiewicz constants**:
  `AddCommGroup.labelSeq`, `AddCommGroup.labelSeq_nodup`, `AddCommGroup.map_fst_labelSeq`,
  `AddCommGroup.IsLabeledZeroSumFactorization`, `AddCommGroup.labeledFactorizations`,
  `AddCommGroup.finite_labeledFactorizations`, `AddCommGroup.labeledFactorizationCount`,
  `AddCommGroup.labeledFactorizationCount_zero`,
  `AddCommGroup.labeledFactorizationCount_eq_one_of_isMinimalZeroSumSeq`,
  `AddCommGroup.card_le_card_sub_one_mul_davenportConstant_of_labeledFactorizationCount_le_one`,
  `AddCommGroup.narkiewiczConstant`, `AddCommGroup.bddAbove_narkiewiczSet`,
  `AddCommGroup.davenportConstant_le_narkiewiczConstant_one`,
  `AddCommGroup.narkiewiczConstant_mono`,
  `AddCommGroup.narkiewiczConstant_le_add_mul_davenportConstant`,
  `AddCommGroup.narkiewiczConstant_congr`.

## References

* Guoqing Wang, *Disproving Conjectures on the Davenport and Narkiewicz Constants*,
  arXiv:2609.29878 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Small Davenport constant, small invariant-factor bound, and Davenport excess -/

namespace AddCommGroup

section SmallDefs

variable (G : Type*) [AddCommGroup G]

/-- The *small Davenport constant* $d(G) = D(G) - 1$ of an additive abelian group $G$: for a
finite group $G$, the maximum length of a zero-sum-free sequence over $G$. -/
noncomputable def smallDavenportConstant : ℕ := davenportConstant G - 1

/-- Definitional unfolding of `AddCommGroup.smallDavenportConstant`. -/
theorem smallDavenportConstant_def : smallDavenportConstant G = davenportConstant G - 1 := by rfl

end SmallDefs

section SmallFiniteDefs

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- The *small invariant-factor zero-sum bound* $d^*(G) = D^*(G) - 1 = \sum_{i=1}^r (d_i - 1)$
of a finite additive abelian group $G$ with invariant factors $[d_1, \dots, d_r]$. -/
noncomputable def smallInvariantFactorBound : ℕ := invariantFactorDavenportBound G - 1

/-- Definitional unfolding of `AddCommGroup.smallInvariantFactorBound`. -/
theorem smallInvariantFactorBound_def :
    smallInvariantFactorBound G = invariantFactorDavenportBound G - 1 := by rfl

/-- Exact sum formula $d^*(G) = \sum_{d \in \mathrm{invariantFactors}(G)} (d - 1)$. -/
theorem smallInvariantFactorBound_eq_sum_invariantFactors :
    smallInvariantFactorBound G =
      ((TauCeti.AddCommGroup.invariantFactors G).map (fun d ↦ d - 1)).sum := by
  rw [smallInvariantFactorBound_def, invariantFactorDavenportBound_def]; omega

/-- The *Davenport excess* $\delta(G) = D(G) - D^*(G)$ of a finite additive abelian group $G$. -/
noncomputable def davenportExcess : ℕ := davenportConstant G - invariantFactorDavenportBound G

/-- Definitional unfolding of `AddCommGroup.davenportExcess`. -/
theorem davenportExcess_def :
    davenportExcess G = davenportConstant G - invariantFactorDavenportBound G := by rfl

/-- Decomposition $D(G) = d(G) + 1$ for every finite additive abelian group $G$. -/
theorem davenportConstant_eq_smallDavenportConstant_add_one :
    davenportConstant G = smallDavenportConstant G + 1 := by
  have := one_le_davenportConstant G; rw [smallDavenportConstant_def]; omega

/-- Decomposition $D^*(G) = d^*(G) + 1$ for every finite additive abelian group $G$. -/
theorem invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one :
    invariantFactorDavenportBound G = smallInvariantFactorBound G + 1 := by
  have := one_le_invariantFactorDavenportBound G; rw [smallInvariantFactorBound_def]; omega

/-- Small-invariant-factor lower bound $d^*(G) \le d(G)$ for every finite additive abelian
group $G$. -/
theorem smallInvariantFactorBound_le_smallDavenportConstant :
    smallInvariantFactorBound G ≤ smallDavenportConstant G := by
  have := invariantFactorDavenportBound_le_davenportConstant G
  rw [smallInvariantFactorBound_def, smallDavenportConstant_def]; omega

/-- Equivalence of Davenport excess in large and small invariants: $\delta(G) = d(G) - d^*(G)$. -/
theorem davenportExcess_eq_small_sub :
    davenportExcess G = smallDavenportConstant G - smallInvariantFactorBound G := by
  have := one_le_davenportConstant G; have := one_le_invariantFactorDavenportBound G
  rw [davenportExcess_def, smallDavenportConstant_def, smallInvariantFactorBound_def]; omega

end SmallFiniteDefs

section SmallCongr

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]

/-- Isomorphism invariance of the small Davenport constant $d(G)$. -/
theorem smallDavenportConstant_congr (e : G ≃+ H) :
    smallDavenportConstant G = smallDavenportConstant H := by
  rw [smallDavenportConstant_def, smallDavenportConstant_def, davenportConstant_congr e]

/-- Isomorphism invariance of the small invariant-factor bound $d^*(G)$. -/
theorem smallInvariantFactorBound_congr (e : G ≃+ H) :
    smallInvariantFactorBound G = smallInvariantFactorBound H := by
  rw [smallInvariantFactorBound_def, smallInvariantFactorBound_def,
    invariantFactorDavenportBound_congr e]

/-- Isomorphism invariance of the Davenport excess $\delta(G)$. -/
theorem davenportExcess_congr (e : G ≃+ H) : davenportExcess G = davenportExcess H := by
  rw [davenportExcess_def, davenportExcess_def, davenportConstant_congr e,
    invariantFactorDavenportBound_congr e]

@[simp]
theorem smallDavenportConstant_eq_zero_iff : smallDavenportConstant G = 0 ↔ Subsingleton G := by
  rw [← davenportConstant_eq_one_iff, davenportConstant_eq_smallDavenportConstant_add_one G]; omega

@[simp]
theorem smallInvariantFactorBound_eq_zero_iff :
    smallInvariantFactorBound G = 0 ↔ Subsingleton G := by
  rw [← invariantFactorDavenportBound_eq_one_iff,
    invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one G]; omega

end SmallCongr

@[simp]
theorem smallDavenportConstant_zmod (n : ℕ) [NeZero n] :
    smallDavenportConstant (ZMod n) = n - 1 := by
  rw [smallDavenportConstant_def, davenportConstant_zmod]

@[simp]
theorem smallInvariantFactorBound_zmod (n : ℕ) [NeZero n] :
    smallInvariantFactorBound (ZMod n) = n - 1 := by
  rw [smallInvariantFactorBound_def, invariantFactorDavenportBound_zmod]

@[simp]
theorem davenportExcess_zmod (n : ℕ) [NeZero n] : davenportExcess (ZMod n) = 0 := by
  rw [davenportExcess_def, davenportConstant_zmod, invariantFactorDavenportBound_zmod, Nat.sub_self]

end AddCommGroup

/-! ### 2. Zero-sum-free and minimal zero-sum sequences in `Multiset M` -/

namespace AddCommMonoid

private lemma exists_le_of_le_map {α β : Type*} {f : α → β} {s : Multiset α} {u : Multiset β}
    (hu : u ≤ s.map f) : ∃ t ≤ s, u = t.map f := by
  classical
  induction s using Multiset.induction_on generalizing u with
  | empty => exact ⟨0, le_rfl, by simpa using Multiset.le_zero.mp hu⟩
  | cons a s ih =>
    rw [Multiset.map_cons] at hu
    by_cases hmem : f a ∈ u
    · obtain ⟨t, hts, heq⟩ := ih (Multiset.erase_le_iff_le_cons.mpr hu)
      exact ⟨a ::ₘ t, Multiset.cons_le_cons a hts,
        by rw [Multiset.map_cons, ← heq, Multiset.cons_erase hmem]⟩
    · obtain ⟨t, hts, heq⟩ := ih ((Multiset.le_cons_of_notMem hmem).mp hu)
      exact ⟨t, hts.trans (Multiset.le_cons_self s a), heq⟩

section SeqBasic

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- A finite sequence $S \in \mathrm{Multiset}\,M$ in an additive commutative monoid $M$ is
*zero-sum-free* if every nonempty submultiset $T \le S$ satisfies $\sigma(T) \neq 0$. -/
def IsZeroSumFreeSeq (S : Multiset M) : Prop := ∀ T ≤ S, T ≠ 0 → T.sum ≠ 0

/-- Definitional unfolding of `AddCommMonoid.IsZeroSumFreeSeq`. -/
theorem isZeroSumFreeSeq_def (S : Multiset M) :
    IsZeroSumFreeSeq S = ∀ T ≤ S, T ≠ 0 → T.sum ≠ 0 := by rfl

@[grind =]
theorem isZeroSumFreeSeq_iff {S : Multiset M} :
    IsZeroSumFreeSeq S ↔ ∀ T ≤ S, T ≠ 0 → T.sum ≠ 0 := Iff.rfl

/-- A multiset fails to be zero-sum-free iff it has a nonempty submultiset with sum $0$. -/
theorem not_isZeroSumFreeSeq_iff {S : Multiset M} :
    ¬ IsZeroSumFreeSeq S ↔ ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0 := by
  simp only [isZeroSumFreeSeq_iff]; push Not; rfl

@[simp]
theorem isZeroSumFreeSeq_zero : IsZeroSumFreeSeq (0 : Multiset M) :=
  fun _ hT hne ↦ (hne (Multiset.le_zero.mp hT)).elim

@[simp]
theorem isZeroSumFreeSeq_singleton_iff {a : M} :
    IsZeroSumFreeSeq ({a} : Multiset M) ↔ a ≠ 0 := by
  refine ⟨fun h ↦ by simpa using h {a} le_rfl (Multiset.singleton_ne_zero a),
    fun ha T hT hne ↦ ?_⟩
  rcases Multiset.le_singleton.mp hT with rfl | rfl
  · exact (hne rfl).elim
  · simpa using ha

/-- Every element occurring in a zero-sum-free sequence is nonzero. -/
theorem IsZeroSumFreeSeq.ne_zero_of_mem {S : Multiset M} (hS : IsZeroSumFreeSeq S)
    {a : M} (ha : a ∈ S) : a ≠ 0 := by
  simpa using hS {a} (Multiset.singleton_le.mpr ha) (Multiset.singleton_ne_zero a)

/-- Zero-sum-freeness is hereditary under submultisets $T \le S$. -/
theorem IsZeroSumFreeSeq.of_le {S T : Multiset M} (hS : IsZeroSumFreeSeq S) (hTS : T ≤ S) :
    IsZeroSumFreeSeq T :=
  fun U hU ↦ hS U (hU.trans hTS)

/-- Pulling back zero-sum-freeness of multisets along an additive monoid homomorphism. -/
theorem IsZeroSumFreeSeq.of_map {S : Multiset M} (φ : M →+ N)
    (h : IsZeroSumFreeSeq (S.map φ)) : IsZeroSumFreeSeq S := fun T hT hne hsum ↦
  h (T.map φ) (Multiset.map_le_map hT) (by simpa using hne)
    (by rw [← φ.map_multiset_sum, hsum, map_zero])

/-- Pushing forward a zero-sum-free multiset along an injective additive monoid homomorphism. -/
theorem IsZeroSumFreeSeq.map_of_injective {S : Multiset M} (hS : IsZeroSumFreeSeq S)
    (φ : M →+ N) (hφ : Function.Injective φ) : IsZeroSumFreeSeq (S.map φ) := by
  intro U hU hne hsum
  obtain ⟨T, hTS, rfl⟩ := exists_le_of_le_map hU
  exact hS T hTS (fun h0 ↦ hne (by simp [h0])) (hφ (by simpa [φ.map_multiset_sum] using hsum))

/-- A finite sequence $S \in \mathrm{Multiset}\,M$ in an additive commutative monoid $M$ is a
*minimal zero-sum sequence* if $S$ is nonempty, $\sigma(S) = 0$, and every nonempty proper
submultiset $T \le S$ ($T \neq S$) satisfies $\sigma(T) \neq 0$. -/
def IsMinimalZeroSumSeq (S : Multiset M) : Prop :=
  S ≠ 0 ∧ S.sum = 0 ∧ ∀ T ≤ S, T ≠ 0 → T ≠ S → T.sum ≠ 0

/-- Definitional unfolding of `AddCommMonoid.IsMinimalZeroSumSeq`. -/
theorem isMinimalZeroSumSeq_def (S : Multiset M) :
    IsMinimalZeroSumSeq S = (S ≠ 0 ∧ S.sum = 0 ∧ ∀ T ≤ S, T ≠ 0 → T ≠ S → T.sum ≠ 0) := by rfl

@[grind =]
theorem isMinimalZeroSumSeq_iff {S : Multiset M} :
    IsMinimalZeroSumSeq S ↔ S ≠ 0 ∧ S.sum = 0 ∧ ∀ T ≤ S, T ≠ 0 → T ≠ S → T.sum ≠ 0 := Iff.rfl

@[simp]
theorem not_isMinimalZeroSumSeq_zero : ¬ IsMinimalZeroSumSeq (0 : Multiset M) := fun h ↦ h.1 rfl

@[simp]
theorem isMinimalZeroSumSeq_singleton_iff {a : M} :
    IsMinimalZeroSumSeq ({a} : Multiset M) ↔ a = 0 := by
  refine ⟨fun h ↦ by simpa using h.2.1, fun ha ↦ ?_⟩
  subst ha
  refine ⟨Multiset.singleton_ne_zero 0, by simp, fun T hT hne hneS ↦ ?_⟩
  rcases Multiset.le_singleton.mp hT with rfl | rfl
  · exact (hne rfl).elim
  · exact (hneS rfl).elim

/-- If $S$ is a minimal zero-sum sequence containing $0$, then $S = \{0\}$. -/
theorem IsMinimalZeroSumSeq.eq_singleton_zero_of_zero_mem {S : Multiset M}
    (hS : IsMinimalZeroSumSeq S) (h0 : (0 : M) ∈ S) : S = {0} := by
  by_contra hne
  exact hS.2.2 {0} (Multiset.singleton_le.mpr h0) (Multiset.singleton_ne_zero 0)
    (Ne.symm hne) (by simp)

/-- Pushing forward a minimal zero-sum sequence along an injective additive homomorphism. -/
theorem IsMinimalZeroSumSeq.map_of_injective {S : Multiset M} (hS : IsMinimalZeroSumSeq S)
    (φ : M →+ N) (hφ : Function.Injective φ) : IsMinimalZeroSumSeq (S.map φ) := by
  refine ⟨by simpa using hS.1, by rw [← φ.map_multiset_sum, hS.2.1, map_zero], ?_⟩
  intro U hU hne hneU hsum
  obtain ⟨T, hTS, rfl⟩ := exists_le_of_le_map hU
  exact hS.2.2 T hTS (fun h0 ↦ hne (by simp [h0])) (fun hTS_eq ↦ hneU (by simp [hTS_eq]))
    (hφ (by simpa [φ.map_multiset_sum] using hsum))

/-- Pulling back minimal zero-sum structure along an injective additive homomorphism. -/
theorem IsMinimalZeroSumSeq.of_map_of_injective {S : Multiset M} (φ : M →+ N)
    (hφ : Function.Injective φ) (h : IsMinimalZeroSumSeq (S.map φ)) :
    IsMinimalZeroSumSeq S := by
  refine ⟨fun h0 ↦ h.1 (by simp [h0]), hφ (by simpa [φ.map_multiset_sum] using h.2.1), ?_⟩
  intro T hT hne hneS hsum
  exact h.2.2 (T.map φ) (Multiset.map_le_map hT) (by simpa using hne)
    (fun heq ↦ hneS (Multiset.map_injective hφ heq))
    (by rw [← φ.map_multiset_sum, hsum, map_zero])

/-- Exact bridge between `AddCommMonoid.IsZeroSumFree` on indexed tuples `Fin n → M` and
`AddCommMonoid.IsZeroSumFreeSeq` on `Multiset.ofList (List.ofFn g)`. -/
theorem isZeroSumFree_iff_isZeroSumFreeSeq_ofFn {n : ℕ} {g : Fin n → M} :
    IsZeroSumFree g ↔ IsZeroSumFreeSeq (Multiset.ofList (List.ofFn g)) := by
  have hmap : Multiset.ofList (List.ofFn g) = (Finset.univ : Finset (Fin n)).val.map g := by simp
  rw [hmap, isZeroSumFree_iff, isZeroSumFreeSeq_iff]
  refine ⟨fun hg T hT hne ↦ ?_, fun hS s hs ↦ ?_⟩
  · obtain ⟨U, hU, rfl⟩ := exists_le_of_le_map hT
    let s : Finset (Fin n) := ⟨U, Multiset.nodup_of_le hU (Finset.univ : Finset (Fin n)).nodup⟩
    have hs : s.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦
      hne (by rw [show U = 0 from congrArg Finset.val h0, Multiset.map_zero])
    exact hg s hs
  · refine hS (s.val.map g) (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ s))) ?_
    obtain ⟨i, hi⟩ := hs
    exact fun h0 ↦ Multiset.notMem_zero i (Multiset.map_eq_zero.mp h0 ▸ hi)

end SeqBasic

end AddCommMonoid

namespace AddEquiv

@[simp]
theorem isZeroSumFreeSeq_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) {S : Multiset M} :
    AddCommMonoid.IsZeroSumFreeSeq (S.map e) ↔ AddCommMonoid.IsZeroSumFreeSeq S :=
  ⟨fun h ↦ h.of_map e.toAddMonoidHom, fun h ↦ h.map_of_injective e.toAddMonoidHom e.injective⟩

@[simp]
theorem isMinimalZeroSumSeq_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) {S : Multiset M} :
    AddCommMonoid.IsMinimalZeroSumSeq (S.map e) ↔ AddCommMonoid.IsMinimalZeroSumSeq S :=
  ⟨fun h ↦ h.of_map_of_injective e.toAddMonoidHom e.injective,
    fun h ↦ h.map_of_injective e.toAddMonoidHom e.injective⟩

end AddEquiv

namespace AddCommGroup

section SeqDavenportImplicit

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Strict lower-bound characterization of Davenport's constant in `Multiset G`:
$n < D(G)$ if and only if $G$ admits a zero-sum-free multiset of cardinality $n$. -/
theorem lt_davenportConstant_iff_exists_isZeroSumFreeSeq {n : ℕ} :
    n < davenportConstant G ↔ ∃ S : Multiset G, AddCommMonoid.IsZeroSumFreeSeq S ∧ S.card = n := by
  rw [lt_davenportConstant_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨Multiset.ofList (List.ofFn g),
      AddCommMonoid.isZeroSumFree_iff_isZeroSumFreeSeq_ofFn.mp hg, by simp⟩,
    fun ⟨S, hS, hcard⟩ ↦ ?_⟩
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  have hlen : l.length = n := by simpa using hcard
  subst hlen
  exact ⟨l.get, AddCommMonoid.isZeroSumFree_iff_isZeroSumFreeSeq_ofFn.mpr
    (by simpa [List.ofFn_get] using hS)⟩

/-- Every zero-sum-free multiset in a finite additive abelian group $G$ has cardinality strictly
less than $D(G)$. -/
theorem card_lt_davenportConstant_of_isZeroSumFreeSeq {S : Multiset G}
    (hS : AddCommMonoid.IsZeroSumFreeSeq S) : S.card < davenportConstant G :=
  lt_davenportConstant_iff_exists_isZeroSumFreeSeq.mpr ⟨S, hS, rfl⟩

/-- Every zero-sum-free multiset in a finite additive abelian group $G$ has cardinality at most
the small Davenport constant $d(G)$. -/
theorem le_smallDavenportConstant_of_isZeroSumFreeSeq {S : Multiset G}
    (hS : AddCommMonoid.IsZeroSumFreeSeq S) : S.card ≤ smallDavenportConstant G := by
  have := card_lt_davenportConstant_of_isZeroSumFreeSeq hS
  rw [davenportConstant_eq_smallDavenportConstant_add_one G] at this; omega

end SeqDavenportImplicit

/-- Extremal zero-sum-free multiset witness of length $d(G)$. -/
theorem exists_isZeroSumFreeSeq_smallDavenportConstant (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ S : Multiset G, AddCommMonoid.IsZeroSumFreeSeq S ∧ S.card = smallDavenportConstant G :=
  lt_davenportConstant_iff_exists_isZeroSumFreeSeq.mp
    (by rw [davenportConstant_eq_smallDavenportConstant_add_one G]; omega)

end AddCommGroup

namespace AddCommMonoid

/-- Every minimal zero-sum sequence in a finite additive abelian group $G$ has length at most
$D(G)$. -/
theorem IsMinimalZeroSumSeq.card_le_davenportConstant {G : Type*} [AddCommGroup G] [Finite G]
    {S : Multiset G} (hS : IsMinimalZeroSumSeq S) :
    S.card ≤ AddCommGroup.davenportConstant G := by
  classical
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hS.1
  have hfree : IsZeroSumFreeSeq (S.erase a) := fun T hT hne ↦
    hS.2.2 T (hT.trans (Multiset.erase_le a S)) hne (by
      rintro rfl
      exact (Multiset.card_erase_lt_of_mem ha).not_ge (Multiset.card_le_card hT))
  have hlt := AddCommGroup.card_lt_davenportConstant_of_isZeroSumFreeSeq hfree
  have hcard := Multiset.card_erase_add_one ha
  omega

end AddCommMonoid

/-! ### 3. Krause's cross number and little cross number -/

namespace AddCommMonoid

section CrossNumber

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Krause's *cross number* $\mathsf{k}(S) = \sum_{g \in S} \mathrm{ord}(g)^{-1}$ of a multiset
$S \in \mathrm{Multiset}\,G$ in an additive abelian group $G$. -/
noncomputable def crossNumber (S : Multiset G) : ℝ :=
  (S.map fun g ↦ (addOrderOf g : ℝ)⁻¹).sum

/-- Definitional unfolding of `AddCommMonoid.crossNumber`. -/
theorem crossNumber_def (S : Multiset G) :
    crossNumber S = (S.map fun g ↦ (addOrderOf g : ℝ)⁻¹).sum := by rfl

@[simp, grind =]
theorem crossNumber_zero : crossNumber (0 : Multiset G) = 0 := by simp [crossNumber_def]

@[simp, grind =]
theorem crossNumber_singleton (g : G) : crossNumber ({g} : Multiset G) = (addOrderOf g : ℝ)⁻¹ := by
  simp [crossNumber_def]

@[simp, grind =]
theorem crossNumber_cons (g : G) (S : Multiset G) :
    crossNumber (g ::ₘ S) = (addOrderOf g : ℝ)⁻¹ + crossNumber S := by simp [crossNumber_def]

@[simp, grind =]
theorem crossNumber_add (S T : Multiset G) :
    crossNumber (S + T) = crossNumber S + crossNumber T := by simp [crossNumber_def]

@[simp, grind =]
theorem crossNumber_replicate (n : ℕ) (g : G) :
    crossNumber (Multiset.replicate n g) = n * (addOrderOf g : ℝ)⁻¹ := by simp [crossNumber_def]

@[simp, grind =]
theorem crossNumber_nsmul (n : ℕ) (S : Multiset G) :
    crossNumber (n • S) = n * crossNumber S := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, crossNumber_add, ih, Nat.cast_add_one]; ring

/-- Nonnegativity $\mathsf{k}(S) \ge 0$ for every multiset $S \in \mathrm{Multiset}\,G$. -/
theorem crossNumber_nonneg (S : Multiset G) : 0 ≤ crossNumber S :=
  Multiset.sum_nonneg fun _ hx ↦ by obtain ⟨g, _, rfl⟩ := Multiset.mem_map.mp hx; positivity

/-- Monotonicity of the cross number under submultisets: $T \le S \implies
\mathsf{k}(T) \le \mathsf{k}(S)$. -/
theorem crossNumber_mono {T S : Multiset G} (h : T ≤ S) : crossNumber T ≤ crossNumber S := by
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [crossNumber_add]; linarith [crossNumber_nonneg U]

/-- Every term of a multiset has inverse additive order at most $1$, bounding $\mathsf{k}(S)$ by
$|S|$. -/
theorem crossNumber_le_card (S : Multiset G) : crossNumber S ≤ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons g S ih =>
    rw [crossNumber_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm (S.card : ℝ) 1]
    have hinv : (addOrderOf g : ℝ)⁻¹ ≤ 1 := by
      rcases Nat.eq_zero_or_pos (addOrderOf g) with h0 | hpos
      · simp [h0]
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
    linarith

/-- Injective additive homomorphisms preserve element orders and hence the cross number. -/
theorem crossNumber_map_of_injective (S : Multiset G) (φ : G →+ H) (hφ : Function.Injective φ) :
    crossNumber (S.map φ) = crossNumber S := by
  simp [crossNumber_def, addOrderOf_injective φ hφ]

@[simp]
theorem crossNumber_map_addEquiv (S : Multiset G) (e : G ≃+ H) :
    crossNumber (S.map e) = crossNumber S :=
  crossNumber_map_of_injective S e.toAddMonoidHom e.injective

end CrossNumber

end AddCommMonoid

namespace AddCommGroup

section LittleCrossNumberDef

variable (G : Type*) [AddCommGroup G]

/-- The *little cross number* $\mathsf{k}(G)$ of an additive abelian group $G$: the supremum
of $\mathsf{k}(S)$ over all zero-sum-free sequences $S \in \mathrm{Multiset}\,G$. -/
noncomputable def littleCrossNumber : ℝ :=
  sSup {x : ℝ | ∃ S : Multiset G, AddCommMonoid.IsZeroSumFreeSeq S ∧
    AddCommMonoid.crossNumber S = x}

/-- Definitional unfolding of `AddCommGroup.littleCrossNumber`. -/
theorem littleCrossNumber_def :
    littleCrossNumber G = sSup {x : ℝ | ∃ S : Multiset G, AddCommMonoid.IsZeroSumFreeSeq S ∧
      AddCommMonoid.crossNumber S = x} := by rfl

/-- The set of attainable cross numbers of zero-sum-free sequences over $G$ is nonempty. -/
theorem crossNumberSet_nonempty :
    {x : ℝ | ∃ S : Multiset G, AddCommMonoid.IsZeroSumFreeSeq S ∧
      AddCommMonoid.crossNumber S = x}.Nonempty :=
  ⟨0, 0, AddCommMonoid.isZeroSumFreeSeq_zero, AddCommMonoid.crossNumber_zero⟩

end LittleCrossNumberDef

section LittleCrossNumberFinite

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- The set of attainable cross numbers of zero-sum-free sequences over a finite additive abelian
group $G$ is bounded above by $d(G)$. -/
theorem bddAbove_crossNumber_isZeroSumFreeSeq :
    BddAbove {x : ℝ | ∃ S : Multiset G, AddCommMonoid.IsZeroSumFreeSeq S ∧
      AddCommMonoid.crossNumber S = x} := by
  refine ⟨smallDavenportConstant G, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact (AddCommMonoid.crossNumber_le_card S).trans
    (by exact_mod_cast le_smallDavenportConstant_of_isZeroSumFreeSeq hS)

/-- Nonnegativity $\mathsf{k}(G) \ge 0$ of the little cross number. -/
theorem littleCrossNumber_nonneg : 0 ≤ littleCrossNumber G := by
  rw [littleCrossNumber_def]
  exact le_csSup (bddAbove_crossNumber_isZeroSumFreeSeq G)
    ⟨0, AddCommMonoid.isZeroSumFreeSeq_zero (M := G), AddCommMonoid.crossNumber_zero⟩

/-- Universal upper bound $\mathsf{k}(G) \le d(G)$ comparing the little cross number to the small
Davenport constant. -/
theorem littleCrossNumber_le_smallDavenportConstant :
    littleCrossNumber G ≤ smallDavenportConstant G := by
  rw [littleCrossNumber_def]
  refine csSup_le (crossNumberSet_nonempty G) ?_
  rintro _ ⟨S, hS, rfl⟩
  exact (AddCommMonoid.crossNumber_le_card S).trans
    (by exact_mod_cast le_smallDavenportConstant_of_isZeroSumFreeSeq hS)

variable {G}

/-- Every zero-sum-free sequence $S$ over $G$ satisfies $\mathsf{k}(S) \le \mathsf{k}(G)$. -/
theorem crossNumber_le_littleCrossNumber_of_isZeroSumFreeSeq {S : Multiset G}
    (hS : AddCommMonoid.IsZeroSumFreeSeq S) :
    AddCommMonoid.crossNumber S ≤ littleCrossNumber G :=
  le_csSup (bddAbove_crossNumber_isZeroSumFreeSeq G) ⟨S, hS, rfl⟩

end LittleCrossNumberFinite

section LittleCrossNumberCongr

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Isomorphism invariance of the little cross number $\mathsf{k}(G)$. -/
theorem littleCrossNumber_congr (e : G ≃+ H) : littleCrossNumber G = littleCrossNumber H := by
  rw [littleCrossNumber_def, littleCrossNumber_def]
  congr 1; ext x
  exact ⟨fun ⟨S, hS, hx⟩ ↦ ⟨S.map e, e.isZeroSumFreeSeq_map_iff.mpr hS, by simpa using hx⟩,
    fun ⟨T, hT, hx⟩ ↦ ⟨T.map e.symm, e.symm.isZeroSumFreeSeq_map_iff.mpr hT, by simpa using hx⟩⟩

end LittleCrossNumberCongr

end AddCommGroup

/-! ### 4. Squarefree labeling, labeled factorizations, and Narkiewicz constants -/

namespace AddCommGroup

private lemma card_le_sum_map_of_one_le {α : Type*} {F : Multiset α} {f : α → ℕ}
    (hf : ∀ x ∈ F, 1 ≤ f x) : F.card ≤ (F.map f).sum := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha := hf a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)
    omega

private lemma sum_map_le_mul_of_le {α : Type*} {F : Multiset α} {f : α → ℕ} {c : ℕ}
    (hf : ∀ x ∈ F, f x ≤ c) : (F.map f).sum ≤ F.card * c := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, add_one_mul]
    have ha := hf a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)
    omega

private lemma exists_bij_of_map_fst_eq {G : Type*} {U V : Multiset (G × ℕ)}
    (hU : U.Nodup) (hV : V.Nodup) (hmap : U.map Prod.fst = V.map Prod.fst) :
    ∃ f : G × ℕ → G × ℕ, (∀ p ∈ U, (f p).1 = p.1) ∧
      (∀ p₁ ∈ U, ∀ p₂ ∈ U, f p₁ = f p₂ → p₁ = p₂) ∧ U.map f = V := by
  classical
  suffices ∀ n : ℕ, ∀ (U V : Multiset (G × ℕ)), U.card = n → U.Nodup → V.Nodup →
      U.map Prod.fst = V.map Prod.fst →
      ∃ f : G × ℕ → G × ℕ, (∀ p ∈ U, (f p).1 = p.1) ∧
        (∀ p₁ ∈ U, ∀ p₂ ∈ U, f p₁ = f p₂ → p₁ = p₂) ∧ U.map f = V from
    this U.card U V rfl hU hV hmap
  intro n
  induction n with
  | zero =>
    intro U V hcard _ _ hmap
    obtain rfl : U = 0 := Multiset.card_eq_zero.mp hcard
    obtain rfl : V = 0 := by simpa using hmap.symm
    exact ⟨id, by simp, by simp, by simp⟩
  | succ n ih =>
    intro U V hcard hUnd hVnd hmap
    obtain ⟨p₀, hp₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < U.card)
    obtain ⟨q₀, hq₀, hqp_fst⟩ := Multiset.mem_map.mp
      (hmap ▸ Multiset.mem_map_of_mem Prod.fst hp₀)
    have hU_eq : U = p₀ ::ₘ U.erase p₀ := (Multiset.cons_erase hp₀).symm
    have hV_eq : V = q₀ ::ₘ V.erase q₀ := (Multiset.cons_erase hq₀).symm
    have hp₀_not : p₀ ∉ U.erase p₀ := (Multiset.nodup_cons.mp (hU_eq ▸ hUnd)).1
    have hq₀_not : q₀ ∉ V.erase q₀ := (Multiset.nodup_cons.mp (hV_eq ▸ hVnd)).1
    have hcard' : (U.erase p₀).card = n := by have := Multiset.card_erase_add_one hp₀; omega
    have hmap' : (U.erase p₀).map Prod.fst = (V.erase q₀).map Prod.fst := by
      have hm := hmap; rw [hU_eq, hV_eq, Multiset.map_cons, Multiset.map_cons, hqp_fst] at hm
      exact (Multiset.cons_inj_right p₀.1).mp hm
    obtain ⟨f', hf'_fst, hf'_inj, hf'_map⟩ :=
      ih (U.erase p₀) (V.erase q₀) hcard' (hUnd.erase p₀) (hVnd.erase q₀) hmap'
    let f : G × ℕ → G × ℕ := fun p ↦ if p = p₀ then q₀ else f' p
    have hf_on_erase : (U.erase p₀).map f = (U.erase p₀).map f' :=
      Multiset.map_congr rfl fun p hp ↦ by
        have hne : p ≠ p₀ := fun heq ↦ hp₀_not (heq ▸ hp); simp [f, hne]
    refine ⟨f, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, ?_⟩
    · by_cases hpp₀ : p = p₀
      · subst hpp₀; simp [f, hqp_fst]
      · simp [f, hpp₀, hf'_fst p ((Multiset.mem_erase_of_ne hpp₀).mpr hp)]
    · by_cases h1 : p₁ = p₀ <;> by_cases h2 : p₂ = p₀
      · rw [h1, h2]
      · subst h1; simp only [f, ↓reduceIte, h2] at heq
        have hmem : f' p₂ ∈ V.erase q₀ :=
          hf'_map ▸ Multiset.mem_map_of_mem f' ((Multiset.mem_erase_of_ne h2).mpr hp₂)
        exact (hq₀_not (heq ▸ hmem)).elim
      · subst h2; simp only [f, ↓reduceIte, h1] at heq
        have hmem : f' p₁ ∈ V.erase q₀ :=
          hf'_map ▸ Multiset.mem_map_of_mem f' ((Multiset.mem_erase_of_ne h1).mpr hp₁)
        exact (hq₀_not (heq.symm ▸ hmem)).elim
      · simp only [f, h1, h2, ↓reduceIte] at heq
        exact hf'_inj p₁ ((Multiset.mem_erase_of_ne h1).mpr hp₁)
          p₂ ((Multiset.mem_erase_of_ne h2).mpr hp₂) heq
    · rw [hU_eq, hV_eq, Multiset.map_cons, hf_on_erase, hf'_map]; simp [f]

private lemma map_sum_multiset {α β : Type*} (f : α → β) (F : Multiset (Multiset α)) :
    (F.map (Multiset.map f)).sum = F.sum.map f := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons T F ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.map_add, ih]

private lemma map_injective_on_submultiset {α β : Type*} {U : Multiset α} {f : α → β}
    (hinj : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y)
    {T₁ T₂ : Multiset α} (hT₁ : T₁ ≤ U) (hT₂ : T₂ ≤ U) (heq : T₁.map f = T₂.map f) :
    T₁ = T₂ := by
  classical
  induction T₁ using Multiset.induction_on generalizing T₂ with
  | empty => exact (Multiset.map_eq_zero.mp heq.symm).symm
  | cons a s ih =>
    rw [Multiset.map_cons] at heq
    obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp (heq ▸ Multiset.mem_cons_self (f a) (s.map f))
    obtain rfl : a = b := hinj a (Multiset.mem_of_le hT₁ (Multiset.mem_cons_self a s))
      b (Multiset.mem_of_le hT₂ hb) hfb.symm
    have hT₂_eq : T₂ = a ::ₘ T₂.erase a := (Multiset.cons_erase hb).symm
    rw [hT₂_eq, Multiset.map_cons] at heq
    rw [hT₂_eq, ih ((Multiset.le_cons_self s a).trans hT₁)
      ((Multiset.erase_le a T₂).trans hT₂) ((Multiset.cons_inj_right (f a)).mp heq)]

private lemma map_map_injective_on_factorization {α β : Type*} {U : Multiset α} {f : α → β}
    (hinj : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y) {F₁ F₂ : Multiset (Multiset α)}
    (hF₁ : ∀ T ∈ F₁, T ≤ U) (hF₂ : ∀ T ∈ F₂, T ≤ U)
    (heq : F₁.map (Multiset.map f) = F₂.map (Multiset.map f)) : F₁ = F₂ := by
  classical
  induction F₁ using Multiset.induction_on generalizing F₂ with
  | empty => exact (Multiset.map_eq_zero.mp heq.symm).symm
  | cons T₁ s ih =>
    rw [Multiset.map_cons] at heq
    obtain ⟨T₂, hT₂_mem, hT_eq⟩ := Multiset.mem_map.mp
      (heq ▸ Multiset.mem_cons_self (T₁.map f) (s.map (Multiset.map f)))
    obtain rfl : T₁ = T₂ := map_injective_on_submultiset hinj
      (hF₁ T₁ (Multiset.mem_cons_self T₁ s)) (hF₂ T₂ hT₂_mem) hT_eq.symm
    have hF₂_eq : F₂ = T₁ ::ₘ F₂.erase T₁ := (Multiset.cons_erase hT₂_mem).symm
    rw [hF₂_eq, Multiset.map_cons] at heq
    rw [hF₂_eq, ih (fun T hT ↦ hF₁ T (Multiset.mem_cons_of_mem hT))
      (fun T hT ↦ hF₂ T (Multiset.mem_of_mem_erase hT))
      ((Multiset.cons_inj_right (T₁.map f)).mp heq)]

section LabelSeq

variable {G : Type*}

/-- The canonical squarefree labeling map
$\tau : \mathrm{Multiset}\,G \to \mathrm{Multiset}\,(G \times \mathbb{N})$ assigning distinct
labels $1, \dots, \mathsf{v}_g(S)$ to multiple occurrences of each element $g \in S$. -/
noncomputable def labelSeq (S : Multiset G) : Multiset (G × ℕ) := by
  classical
  exact S.toFinset.val.bind fun g ↦ (Finset.Icc 1 (S.count g)).val.map (Prod.mk g)

/-- Definitional unfolding of `AddCommGroup.labelSeq`. -/
theorem labelSeq_def (S : Multiset G) :
    labelSeq S =
      @Multiset.bind G (G × ℕ) (@Multiset.toFinset G (Classical.decEq G) S).val
        (fun g ↦ (Finset.Icc 1 (@Multiset.count G (Classical.decEq G) g S)).val.map
          (Prod.mk g)) := by rfl

private lemma labelSeq_eq [DecidableEq G] (S : Multiset G) :
    labelSeq S = S.toFinset.val.bind fun g ↦ (Finset.Icc 1 (S.count g)).val.map (Prod.mk g) := by
  rw [labelSeq_def]; congr!

private lemma mem_labelSeq [DecidableEq G] {S : Multiset G} {p : G × ℕ} :
    p ∈ labelSeq S ↔ 1 ≤ p.2 ∧ p.2 ≤ S.count p.1 := by
  rw [labelSeq_eq, Multiset.mem_bind]
  refine ⟨fun ⟨g, _, hp⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hp; simpa [Finset.mem_Icc] using hj
  · refine ⟨p.1, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)),
      Multiset.mem_map.mpr ⟨p.2, by simpa [Finset.mem_Icc] using ⟨h1, h2⟩, Prod.eta p⟩⟩

/-- Every labeled sequence $\tau(S)$ is squarefree (`Multiset.Nodup`). -/
theorem labelSeq_nodup (S : Multiset G) : (labelSeq S).Nodup := by
  classical
  rw [labelSeq_eq]
  refine Multiset.nodup_bind.mpr ⟨fun g _ ↦
    (Finset.Icc 1 (S.count g)).nodup.map (Prod.mk_right_injective g), ?_⟩
  refine S.toFinset.nodup.pairwise fun g₁ _ g₂ _ hne ↦ Multiset.disjoint_left.mpr ?_
  intro p hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp₁
  obtain ⟨_, _, heq⟩ := Multiset.mem_map.mp hp₂
  exact hne (Prod.mk.inj heq).1.symm

/-- Forgetting labels via `Prod.fst` recovers the underlying multiset $S$. -/
@[simp, grind =]
theorem map_fst_labelSeq (S : Multiset G) : (labelSeq S).map Prod.fst = S := by
  classical
  ext g; rw [Multiset.count_map]
  have hflt : ((labelSeq S).filter (fun p : G × ℕ ↦ g = p.1)) =
      (Finset.Icc 1 (S.count g)).val.map (Prod.mk g) := by
    refine (Multiset.Nodup.ext ((labelSeq_nodup S).filter _)
      ((Finset.Icc 1 (S.count g)).nodup.map (Prod.mk_right_injective g))).mpr fun ⟨x, j⟩ ↦ ?_
    simp only [Multiset.mem_filter, mem_labelSeq, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc,
      Prod.mk.injEq]
    exact ⟨fun ⟨⟨h1, h2⟩, hgx⟩ ↦ ⟨j, ⟨h1, hgx ▸ h2⟩, hgx, rfl⟩,
      fun ⟨_, ⟨h1, h2⟩, hgx, hj⟩ ↦ ⟨⟨hj ▸ h1, hj ▸ hgx ▸ h2⟩, hgx⟩⟩
  rw [hflt, Multiset.card_map, Finset.card_val, Nat.card_Icc]; omega

@[simp, grind =]
theorem card_labelSeq (S : Multiset G) : (labelSeq S).card = S.card := by
  simpa using (Multiset.card_map Prod.fst (labelSeq S)).symm.trans
    (congrArg Multiset.card (map_fst_labelSeq S))

@[simp, grind =]
theorem labelSeq_zero : labelSeq (0 : Multiset G) = 0 := by
  rw [← Multiset.card_eq_zero, card_labelSeq, Multiset.card_zero]

@[simp]
theorem labelSeq_eq_zero_iff {S : Multiset G} : labelSeq S = 0 ↔ S = 0 := by
  rw [← Multiset.card_eq_zero, card_labelSeq, Multiset.card_eq_zero]

end LabelSeq

section LabeledFactorizationsMonoid

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

/-- A multiset $F$ of labeled sequences in $G \times \mathbb{N}$ is a *labeled minimal zero-sum
factorization* of $U \in \mathrm{Multiset}\,(G \times \mathbb{N})$ if $\sum_{T \in F} T = U$ and
every factor $T \in F$ projects under `Prod.fst` to a minimal zero-sum sequence in $G$. -/
def IsLabeledZeroSumFactorization (U : Multiset (G × ℕ))
    (F : Multiset (Multiset (G × ℕ))) : Prop :=
  F.sum = U ∧ ∀ T ∈ F, AddCommMonoid.IsMinimalZeroSumSeq (T.map Prod.fst)

/-- Definitional unfolding of `AddCommGroup.IsLabeledZeroSumFactorization`. -/
theorem isLabeledZeroSumFactorization_def (U : Multiset (G × ℕ))
    (F : Multiset (Multiset (G × ℕ))) :
    IsLabeledZeroSumFactorization U F =
      (F.sum = U ∧ ∀ T ∈ F, AddCommMonoid.IsMinimalZeroSumSeq (T.map Prod.fst)) := by rfl

@[grind =]
theorem isLabeledZeroSumFactorization_iff {U : Multiset (G × ℕ)}
    {F : Multiset (Multiset (G × ℕ))} :
    IsLabeledZeroSumFactorization U F ↔
      F.sum = U ∧ ∀ T ∈ F, AddCommMonoid.IsMinimalZeroSumSeq (T.map Prod.fst) := Iff.rfl

@[simp]
theorem isLabeledZeroSumFactorization_zero_iff {F : Multiset (Multiset (G × ℕ))} :
    IsLabeledZeroSumFactorization (0 : Multiset (G × ℕ)) F ↔ F = 0 := by
  refine ⟨fun ⟨hsum, hmin⟩ ↦ ?_, fun h0 ↦ by simp [h0, IsLabeledZeroSumFactorization]⟩
  by_contra hne
  obtain ⟨T, hT⟩ := Multiset.exists_mem_of_ne_zero hne
  have hT0 : T = 0 := Multiset.le_zero.mp (hsum ▸ Multiset.le_sum_of_mem hT)
  exact (hmin T hT).1 (by simp [hT0])

/-- The set $\mathsf{Z}(\tau(B))$ of labeled minimal zero-sum factorizations of $\tau(B)$. -/
def labeledFactorizations (B : Multiset G) : Set (Multiset (Multiset (G × ℕ))) :=
  {F | IsLabeledZeroSumFactorization (labelSeq B) F}

/-- Definitional unfolding of `AddCommGroup.labeledFactorizations`. -/
theorem labeledFactorizations_def (B : Multiset G) :
    labeledFactorizations B = {F | IsLabeledZeroSumFactorization (labelSeq B) F} := by rfl

@[simp, grind =]
theorem mem_labeledFactorizations_iff {B : Multiset G} {F : Multiset (Multiset (G × ℕ))} :
    F ∈ labeledFactorizations B ↔ IsLabeledZeroSumFactorization (labelSeq B) F := Iff.rfl

private def boundedMultisets {α : Type*} (P : Multiset α) : ℕ → Multiset (Multiset α)
  | 0 => {0}
  | n + 1 => boundedMultisets P n + P.bind (fun a ↦ (boundedMultisets P n).map (a ::ₘ ·))

private lemma mem_boundedMultisets {α : Type*} {P : Multiset α} :
    ∀ {n : ℕ} {F : Multiset α}, F.card ≤ n → (∀ x ∈ F, x ∈ P) → F ∈ boundedMultisets P n
  | 0, F, hcard, _ => by
    rw [Nat.le_zero, Multiset.card_eq_zero] at hcard; simp [boundedMultisets, hcard]
  | n + 1, F, hcard, hmem => by
    rcases eq_or_ne F 0 with rfl | hne
    · exact Multiset.mem_add.mpr (Or.inl (mem_boundedMultisets (Nat.zero_le n) (by simp)))
    · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      classical
      have hcard' : (F.erase a).card ≤ n := by have := Multiset.card_erase_add_one ha; omega
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_bind.mpr ⟨a, hmem a ha,
        Multiset.mem_map.mpr ⟨F.erase a, mem_boundedMultisets hcard'
          (fun x hx ↦ hmem x (Multiset.mem_of_mem_erase hx)), Multiset.cons_erase ha⟩⟩))

/-- For every labeled sequence $U \in \mathrm{Multiset}\,(G \times \mathbb{N})$, the set of
labeled minimal zero-sum factorizations of $U$ is finite. -/
theorem finite_isLabeledZeroSumFactorization (U : Multiset (G × ℕ)) :
    {F | IsLabeledZeroSumFactorization U F}.Finite := by
  refine (Multiset.finite_toSet (boundedMultisets U.powerset U.card)).subset fun F ⟨hsum, hmin⟩ ↦
    mem_boundedMultisets ?_ fun T hT ↦ Multiset.mem_powerset.mpr (hsum ▸ Multiset.le_sum_of_mem hT)
  have hpos : ∀ T ∈ F, 1 ≤ T.card := fun T hT ↦
    Multiset.card_pos.mpr fun h0 ↦ (hmin T hT).1 (by simp [h0])
  exact (card_le_sum_map_of_one_le hpos).trans_eq
    (by rw [← Multiset.card_join, ← hsum]; rfl)

/-- For every multiset $B \in \mathrm{Multiset}\,G$, the set $\mathsf{Z}(\tau(B))$ of labeled
minimal zero-sum factorizations is finite. -/
theorem finite_labeledFactorizations (B : Multiset G) :
    (labeledFactorizations B).Finite := finite_isLabeledZeroSumFactorization (labelSeq B)

/-- The cardinality $|\mathsf{Z}(\tau(B))|$ of the set of labeled minimal zero-sum factorizations
of $B$. -/
noncomputable def labeledFactorizationCount (B : Multiset G) : ℕ :=
  (labeledFactorizations B).ncard

/-- Definitional unfolding of `AddCommGroup.labeledFactorizationCount`. -/
theorem labeledFactorizationCount_def (B : Multiset G) :
    labeledFactorizationCount B = (labeledFactorizations B).ncard := by rfl

/-- The empty sequence $0$ has a unique labeled factorization (the empty product). -/
@[simp, grind =]
theorem labeledFactorizationCount_zero : labeledFactorizationCount (0 : Multiset G) = 1 := by
  have heq : labeledFactorizations (0 : Multiset G) = {0} := by
    ext F; simp [labeledFactorizations_def]
  rw [labeledFactorizationCount_def, heq, Set.ncard_singleton]

private lemma map_isLabeledZeroSumFactorization {U V : Multiset (G × ℕ)} {f : G × ℕ → G × ℕ}
    (hfst : ∀ p ∈ U, (f p).1 = p.1) (hUV : U.map f = V)
    {F : Multiset (Multiset (G × ℕ))} (hF : IsLabeledZeroSumFactorization U F) :
    IsLabeledZeroSumFactorization V (F.map (Multiset.map f)) := by
  refine ⟨by rw [map_sum_multiset, hF.1, hUV], fun T' hT' ↦ ?_⟩
  obtain ⟨T, hTF, rfl⟩ := Multiset.mem_map.mp hT'
  have hTU : T ≤ U := hF.1 ▸ Multiset.le_sum_of_mem hTF
  have hproj : (T.map f).map Prod.fst = T.map Prod.fst := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun p hp ↦ hfst p (Multiset.mem_of_le hTU hp)
  exact hproj ▸ hF.2 T hTF

private lemma ncard_isLabeledZeroSumFactorization_eq_of_map_fst_eq
    {U V : Multiset (G × ℕ)} (hU : U.Nodup) (hV : V.Nodup)
    (hmap : U.map Prod.fst = V.map Prod.fst) :
    {F | IsLabeledZeroSumFactorization U F}.ncard =
      {F | IsLabeledZeroSumFactorization V F}.ncard := by
  obtain ⟨f, hfst, hinj, hUV⟩ := exists_bij_of_map_fst_eq hU hV hmap
  obtain ⟨g, hgfst, hginj, hVU⟩ := exists_bij_of_map_fst_eq hV hU hmap.symm
  exact le_antisymm
    (Set.ncard_le_ncard_of_injOn _ (fun _ hF ↦ map_isLabeledZeroSumFactorization hfst hUV hF)
      (fun _ hF₁ _ hF₂ ↦ map_map_injective_on_factorization hinj
        (fun _ hT ↦ hF₁.1 ▸ Multiset.le_sum_of_mem hT)
        (fun _ hT ↦ hF₂.1 ▸ Multiset.le_sum_of_mem hT))
      (finite_isLabeledZeroSumFactorization V))
    (Set.ncard_le_ncard_of_injOn _ (fun _ hF ↦ map_isLabeledZeroSumFactorization hgfst hVU hF)
      (fun _ hF₁ _ hF₂ ↦ map_map_injective_on_factorization hginj
        (fun _ hT ↦ hF₁.1 ▸ Multiset.le_sum_of_mem hT)
        (fun _ hT ↦ hF₂.1 ▸ Multiset.le_sum_of_mem hT))
      (finite_isLabeledZeroSumFactorization U))

@[simp]
theorem labeledFactorizationCount_map_addEquiv (e : G ≃+ H) (B : Multiset G) :
    labeledFactorizationCount (B.map e) = labeledFactorizationCount B := by
  let φ : G × ℕ → H × ℕ := Prod.map e id
  let ψ : H × ℕ → G × ℕ := Prod.map e.symm id
  have hφ_inj : Function.Injective φ := e.injective.prodMap Function.injective_id
  let U' : Multiset (H × ℕ) := (labelSeq B).map φ
  have hU'_fst : U'.map Prod.fst = B.map e := by
    rw [Multiset.map_map]; change ((labelSeq B).map (e ∘ Prod.fst)) = B.map e
    rw [← Multiset.map_map, map_fst_labelSeq]
  have h1 : labeledFactorizationCount (B.map e) =
      {F | IsLabeledZeroSumFactorization U' F}.ncard := by
    rw [labeledFactorizationCount_def, labeledFactorizations_def]
    exact ncard_isLabeledZeroSumFactorization_eq_of_map_fst_eq (labelSeq_nodup (B.map e))
      ((labelSeq_nodup B).map hφ_inj) (by rw [map_fst_labelSeq, hU'_fst])
  rw [h1, labeledFactorizationCount_def]; symm
  refine Set.ncard_congr (fun F _ ↦ F.map (Multiset.map φ)) ?_ ?_ ?_
  · intro F ⟨hsum, hmin⟩
    refine ⟨by rw [map_sum_multiset, hsum], fun T' hT' ↦ ?_⟩
    obtain ⟨T, hTF, rfl⟩ := Multiset.mem_map.mp hT'
    have hproj : (T.map φ).map Prod.fst = (T.map Prod.fst).map e := by
      rw [Multiset.map_map, Multiset.map_map]; rfl
    exact hproj ▸ e.isMinimalZeroSumSeq_map_iff.mpr (hmin T hTF)
  · intro _ _ _ _ heq; exact Multiset.map_injective (Multiset.map_injective hφ_inj) heq
  · intro F' ⟨hsum', hmin'⟩
    refine ⟨F'.map (Multiset.map ψ), ⟨?_, fun T hT ↦ ?_⟩, ?_⟩
    · rw [map_sum_multiset, hsum', Multiset.map_map]
      exact (Multiset.map_congr rfl fun ⟨g, j⟩ _ ↦ by simp [φ, ψ]).trans
        (Multiset.map_id' (labelSeq B))
    · obtain ⟨T', hT'F', rfl⟩ := Multiset.mem_map.mp hT
      have hproj : (T'.map ψ).map Prod.fst = (T'.map Prod.fst).map e.symm := by
        rw [Multiset.map_map, Multiset.map_map]; rfl
      exact hproj ▸ e.symm.isMinimalZeroSumSeq_map_iff.mpr (hmin' T' hT'F')
    · rw [Multiset.map_map]
      refine (Multiset.map_congr rfl fun T' _ ↦ ?_).trans (Multiset.map_id' F')
      rw [Function.comp_apply, Multiset.map_map]
      exact (Multiset.map_congr rfl fun ⟨h, j⟩ _ ↦ by simp [φ, ψ]).trans (Multiset.map_id' T')

/-- Every minimal zero-sum sequence $B$ has a unique labeled factorization
($|\mathsf{Z}(\tau(B))| = 1$). -/
theorem labeledFactorizationCount_eq_one_of_isMinimalZeroSumSeq {B : Multiset G}
    (hB : AddCommMonoid.IsMinimalZeroSumSeq B) : labeledFactorizationCount B = 1 := by
  have heq : labeledFactorizations B = {{labelSeq B}} := by
    ext F; simp only [mem_labeledFactorizations_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hsum, hmin⟩ ↦ ?_, fun hF ↦ ?_⟩
    · have hFne : F ≠ 0 := by
        rintro rfl; exact hB.1 (labelSeq_eq_zero_iff.mp hsum.symm)
      obtain ⟨T, hTF⟩ := Multiset.exists_mem_of_ne_zero hFne
      have hTmin := hmin T hTF
      have hTU : T ≤ labelSeq B := hsum ▸ Multiset.le_sum_of_mem hTF
      have hTB : T.map Prod.fst ≤ B := by
        simpa [map_fst_labelSeq] using Multiset.map_le_map (f := Prod.fst) hTU
      have hT_eq_B : T.map Prod.fst = B := by
        by_contra hneB; exact hB.2.2 (T.map Prod.fst) hTB hTmin.1 hneB hTmin.2.1
      have hT_card : (labelSeq B).card ≤ T.card := by
        have := congrArg Multiset.card hT_eq_B
        rw [Multiset.card_map, ← card_labelSeq B] at this; exact this.ge
      obtain rfl : T = labelSeq B := Multiset.eq_of_le_of_card_le hTU hT_card
      classical
      have hF_cons : F = labelSeq B ::ₘ F.erase (labelSeq B) := (Multiset.cons_erase hTF).symm
      have hrest_sum : (F.erase (labelSeq B)).sum = 0 := by
        have hc : ((labelSeq B ::ₘ F.erase (labelSeq B)).sum).card = (labelSeq B).card := by
          rw [← hF_cons, hsum]
        rw [Multiset.sum_cons, Multiset.card_add] at hc
        exact Multiset.card_eq_zero.mp (by omega)
      have hrest0 : F.erase (labelSeq B) = 0 := by
        by_contra hne0
        obtain ⟨T', hT'⟩ := Multiset.exists_mem_of_ne_zero hne0
        have hT'0 : T' = 0 := Multiset.le_zero.mp (hrest_sum ▸ Multiset.le_sum_of_mem hT')
        exact (hmin T' (Multiset.mem_of_mem_erase hT')).1 (by simp [hT'0])
      rw [hF_cons, hrest0]; rfl
    · subst hF; exact ⟨by simp, fun T hT ↦ by
        rw [Multiset.mem_singleton.mp hT, map_fst_labelSeq]; exact hB⟩
  rw [labeledFactorizationCount_def, heq, Set.ncard_singleton]

end LabeledFactorizationsMonoid

section NarkiewiczExist

variable {G : Type*} [AddCommGroup G]

/-- Every labeled sequence $U \in \mathrm{Multiset}\,(G \times \mathbb{N})$ whose first-coordinate
projection sums to $0$ in $G$ admits at least one labeled minimal zero-sum factorization. -/
theorem exists_isLabeledZeroSumFactorization {U : Multiset (G × ℕ)}
    (hsum : (U.map Prod.fst).sum = 0) : ∃ F, IsLabeledZeroSumFactorization U F := by
  classical
  suffices ∀ n : ℕ, ∀ U : Multiset (G × ℕ), U.card = n → (U.map Prod.fst).sum = 0 →
      ∃ F, IsLabeledZeroSumFactorization U F from this U.card U rfl hsum
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hcard hU0
    rcases eq_or_ne U 0 with rfl | hUne
    · exact ⟨0, by simp [IsLabeledZeroSumFactorization]⟩
    · have hex : ∃ m : ℕ, ∃ T ≤ U, T ≠ 0 ∧ (T.map Prod.fst).sum = 0 ∧ T.card = m :=
        ⟨U.card, U, le_rfl, hUne, hU0, rfl⟩
      obtain ⟨T, hTU, hTne, hT0, hTcard⟩ := Nat.find_spec hex
      have hTmin : AddCommMonoid.IsMinimalZeroSumSeq (T.map Prod.fst) := by
        refine ⟨by simpa using hTne, hT0, fun V hV hVne hVneT hV0 ↦ ?_⟩
        obtain ⟨T', hT'T, rfl⟩ := AddCommMonoid.exists_le_of_le_map hV
        have hlt : T'.card < Nat.find hex := by
          have hle := Multiset.card_le_card hT'T
          have hne_c : T'.card ≠ T.card := fun heq ↦
            hVneT (congrArg (Multiset.map Prod.fst) (Multiset.eq_of_le_of_card_le hT'T heq.ge))
          omega
        exact Nat.find_min hex hlt ⟨T', hT'T.trans hTU, fun h0 ↦ hVne (by simp [h0]), hV0, rfl⟩
      obtain ⟨W, rfl⟩ := Multiset.le_iff_exists_add.mp hTU
      have hWcard : W.card < n := by
        have := Multiset.card_pos.mpr hTne; rw [Multiset.card_add] at hcard; omega
      have hW0 : (W.map Prod.fst).sum = 0 := by
        rwa [Multiset.map_add, Multiset.sum_add, hT0, zero_add] at hU0
      obtain ⟨F', hF'sum, hF'min⟩ := ih W.card hWcard W rfl hW0
      refine ⟨T ::ₘ F', by rw [Multiset.sum_cons, hF'sum], fun X hX ↦ ?_⟩
      rcases Multiset.mem_cons.mp hX with rfl | hXF'
      · exact hTmin
      · exact hF'min X hXF'

/-- Every zero-sum multiset $B \in \mathrm{Multiset}\,G$ satisfies $|\mathsf{Z}(\tau(B))| \ge 1$. -/
theorem labeledFactorizationCount_pos_of_sum_eq_zero {B : Multiset G} (hsum : B.sum = 0) :
    0 < labeledFactorizationCount B := by
  obtain ⟨F, hF⟩ := exists_isLabeledZeroSumFactorization (U := labelSeq B)
    (by rw [map_fst_labelSeq, hsum])
  exact (Set.ncard_pos (finite_labeledFactorizations B)).mpr ⟨F, hF⟩

private lemma pair_swap_factorization {U : Multiset (G × ℕ)} (hUnd : U.Nodup)
    {T₁ T₂ : Multiset (G × ℕ)} {R : Multiset (Multiset (G × ℕ))}
    (hF : IsLabeledZeroSumFactorization U (T₁ ::ₘ T₂ ::ₘ R))
    {p₁ p₂ : G × ℕ} (hp₁ : p₁ ∈ T₁) (hp₂ : p₂ ∈ T₂) (hg : p₁.1 = p₂.1) (hg0 : p₁.1 ≠ 0) :
    ∃ F' : Multiset (Multiset (G × ℕ)),
      IsLabeledZeroSumFactorization U F' ∧ F' ≠ T₁ ::ₘ T₂ ::ₘ R := by
  classical
  have hsum_nd : (T₁ + (T₂ + R.sum)).Nodup := by
    have hnd := hUnd; rw [← hF.1, Multiset.sum_cons, Multiset.sum_cons] at hnd; exact hnd
  have hdisj₁₂ : Disjoint T₁ T₂ :=
    (Multiset.nodup_add.mp hsum_nd).2.2.mono_right (Multiset.le_add_right T₂ R.sum)
  have hp₂_not_T₁ : p₂ ∉ T₁ := fun h ↦ Multiset.disjoint_left.mp hdisj₁₂ h hp₂
  let T₁' := p₂ ::ₘ T₁.erase p₁
  let T₂' := p₁ ::ₘ T₂.erase p₂
  have hT₁'_fst : T₁'.map Prod.fst = T₁.map Prod.fst := by
    conv_rhs => rw [(Multiset.cons_erase hp₁).symm]
    simp [T₁', hg]
  have hT₂'_fst : T₂'.map Prod.fst = T₂.map Prod.fst := by
    conv_rhs => rw [(Multiset.cons_erase hp₂).symm]
    simp [T₂', hg]
  have hsum_swap : T₁' + T₂' = T₁ + T₂ := by
    conv_rhs => rw [(Multiset.cons_erase hp₁).symm, (Multiset.cons_erase hp₂).symm]
    dsimp only [T₁', T₂']
    rw [← Multiset.singleton_add, ← Multiset.singleton_add p₁,
      ← Multiset.singleton_add p₁, ← Multiset.singleton_add p₂]; ac_rfl
  refine ⟨T₁' ::ₘ T₂' ::ₘ R, ⟨?_, ?_⟩, ?_⟩
  · rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, hsum_swap, add_assoc, ← hF.1,
      Multiset.sum_cons, Multiset.sum_cons]
  · intro X hX
    rcases Multiset.mem_cons.mp hX with rfl | hX1
    · exact hT₁'_fst ▸ hF.2 T₁ (Multiset.mem_cons_self _ _)
    · rcases Multiset.mem_cons.mp hX1 with rfl | hXR
      · exact hT₂'_fst ▸ hF.2 T₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      · exact hF.2 X (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hXR))
  · intro heq
    have hmem : T₁' = T₁ ∨ T₁' = T₂ := by
      have hc := congrArg (fun M ↦ M.count T₁') heq
      have hgt : R.count T₁' < (T₁' ::ₘ T₂' ::ₘ R).count T₁' := by
        rw [Multiset.count_cons_self]
        exact Nat.lt_succ_of_le (Multiset.count_le_of_le T₁' (Multiset.le_cons_self R T₂'))
      rw [hc] at hgt; by_contra! hnot
      rw [Multiset.count_cons_of_ne hnot.1, Multiset.count_cons_of_ne hnot.2] at hgt
      exact hgt.false
    rcases hmem with h1 | h2
    · exact hp₂_not_T₁ (h1 ▸ Multiset.mem_cons_self p₂ (T₁.erase p₁))
    · have hmin₁ := hF.2 T₁ (Multiset.mem_cons_self _ _)
      have herase_ne : T₁.erase p₁ ≠ 0 := fun h0 ↦ by
        have hT₁_sing : T₁ = {p₁} := by rw [← Multiset.cons_erase hp₁, h0]; rfl
        exact hg0 (AddCommMonoid.isMinimalZeroSumSeq_singleton_iff.mp
          (by simpa [hT₁_sing] using hmin₁))
      obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero herase_ne
      exact Multiset.disjoint_left.mp hdisj₁₂ (Multiset.mem_of_mem_erase hq)
        (h2 ▸ Multiset.mem_cons_of_mem hq)

private lemma nodup_of_isLabeledZeroSumFactorization {U : Multiset (G × ℕ)} (hUnd : U.Nodup)
    {F : Multiset (Multiset (G × ℕ))} (hF : IsLabeledZeroSumFactorization U F) : F.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]; intro X; by_contra hgt
  have hle_F : X ::ₘ {X} ≤ F := by
    simpa [Multiset.replicate_succ] using Multiset.le_count_iff_replicate_le.mp (by omega : 2 ≤ _)
  have hXmin := hF.2 X (Multiset.count_pos.mp (by omega))
  have hXne : X ≠ 0 := fun hX0 ↦ hXmin.1 (by rw [hX0, Multiset.map_zero])
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hXne
  have hsum_le : (X ::ₘ {X}).sum ≤ F.sum := by
    obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp hle_F
    exact Multiset.le_iff_exists_add.mpr ⟨R.sum, Multiset.sum_add _ _⟩
  rw [Multiset.sum_cons, Multiset.sum_singleton, hF.1] at hsum_le
  have hp1 : 1 ≤ X.count p := Multiset.count_pos.mpr hp
  have hadd := Multiset.count_le_of_le p hsum_le; rw [Multiset.count_add] at hadd
  exact (Multiset.nodup_iff_count_le_one.mp hUnd p).not_gt (by omega)

private lemma step_factorization_reduction {B : Multiset G} (h0 : (0 : G) ∉ B)
    (hcount : 2 ≤ labeledFactorizationCount B) :
    ∃ (T B' : Multiset G), AddCommMonoid.IsMinimalZeroSumSeq T ∧ B = T + B' ∧
      (0 : G) ∉ B' ∧ B'.sum = B.sum ∧
      labeledFactorizationCount B' + 1 ≤ labeledFactorizationCount B := by
  classical
  have hfin := finite_labeledFactorizations B
  obtain ⟨F₁, hF₁⟩ := (Set.ncard_pos hfin).mp (by rw [← labeledFactorizationCount_def]; omega)
  have hlt₁ : ({F₁} : Set (Multiset (Multiset (G × ℕ)))).ncard <
      (labeledFactorizations B).ncard := by
    rw [Set.ncard_singleton, ← labeledFactorizationCount_def]; omega
  obtain ⟨F₂, hF₂, hF₂_ne⟩ := Set.not_subset.mp fun hsub ↦ hlt₁.not_ge (Set.ncard_le_ncard hsub)
  have hnot_le : ¬ F₁ ≤ F₂ := fun hle ↦ by
    obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp hle
    have hc := congrArg Multiset.card (hF₁.1.trans hF₂.1.symm)
    rw [Multiset.sum_add, Multiset.card_add] at hc
    have hDsum0 : D.sum = 0 := Multiset.card_eq_zero.mp (by omega)
    have hD0 : D = 0 := by
      by_contra hDne; obtain ⟨X, hX⟩ := Multiset.exists_mem_of_ne_zero hDne
      have hX0 : X = 0 := Multiset.le_zero.mp (hDsum0 ▸ Multiset.le_sum_of_mem hX)
      exact (hF₂.2 X (Multiset.mem_add.mpr (Or.inr hX))).1 (by rw [hX0, Multiset.map_zero])
    exact (Ne.symm hF₂_ne) (by simp [hD0])
  have hF₁_nd : F₁.Nodup := nodup_of_isLabeledZeroSumFactorization (labelSeq_nodup B) hF₁
  have hex_diff : ∃ T₀ ∈ F₁, T₀ ∉ F₂ := by
    by_contra! hall; refine hnot_le (Multiset.le_iff_count.mpr fun X ↦ ?_)
    by_cases hX : X ∈ F₁
    · have := Multiset.nodup_iff_count_le_one.mp hF₁_nd X
      have := Multiset.count_pos.mpr (hall X hX); omega
    · rw [Multiset.count_eq_zero_of_notMem hX]; exact Nat.zero_le _
  obtain ⟨T₀, hT₀_F₁, hT₀_not_F₂⟩ := hex_diff
  obtain ⟨U', hU'_eq⟩ := Multiset.le_iff_exists_add.mp (hF₁.1 ▸ Multiset.le_sum_of_mem hT₀_F₁)
  let T : Multiset G := T₀.map Prod.fst; let B' : Multiset G := U'.map Prod.fst
  have hT_min : AddCommMonoid.IsMinimalZeroSumSeq T := hF₁.2 T₀ hT₀_F₁
  have hB_decomp : B = T + B' := by
    have hm := congrArg (Multiset.map Prod.fst) hU'_eq
    rwa [map_fst_labelSeq, Multiset.map_add] at hm
  have hncard_U' : labeledFactorizationCount B' =
      {G' | IsLabeledZeroSumFactorization U' G'}.ncard := by
    rw [labeledFactorizationCount_def, labeledFactorizations_def]
    exact ncard_isLabeledZeroSumFactorization_eq_of_map_fst_eq (labelSeq_nodup B')
      (Multiset.nodup_of_le (hU'_eq ▸ Multiset.le_add_left U' T₀) (labelSeq_nodup B))
      (map_fst_labelSeq B')
  have hle_sdiff : {G' | IsLabeledZeroSumFactorization U' G'}.ncard ≤
      (labeledFactorizations B \ {F₂}).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun G' ↦ T₀ ::ₘ G') ?_
      (fun _ _ _ _ heq ↦ (Multiset.cons_inj_right T₀).mp heq) (hfin.subset Set.sdiff_subset)
    intro G' ⟨hG'sum, hG'min⟩
    refine ⟨⟨by rw [Multiset.sum_cons, hG'sum, ← hU'_eq], fun X hX ↦ ?_⟩, fun hmem ↦
      hT₀_not_F₂ ((Set.mem_singleton_iff.mp hmem) ▸ Multiset.mem_cons_self T₀ G')⟩
    rcases Multiset.mem_cons.mp hX with rfl | hXG'
    · exact hT_min
    · exact hG'min X hXG'
  have hsdiff_eq : (labeledFactorizations B \ {F₂}).ncard + 1 = labeledFactorizationCount B := by
    rw [labeledFactorizationCount_def]; exact Set.ncard_sdiff_singleton_add_one hF₂ hfin
  exact ⟨T, B', hT_min, hB_decomp, fun h ↦ h0 (hB_decomp ▸ Multiset.mem_add.mpr (Or.inr h)),
    by rw [hB_decomp, Multiset.sum_add, hT_min.2.1, zero_add], by omega⟩

end NarkiewiczExist

/-- For $k \ge 1$, the Narkiewicz length set is nonempty (witnessed by $B = 0$). -/
theorem narkiewiczSet_nonempty (G : Type*) [AddCommGroup G] {k : ℕ} (hk : 1 ≤ k) :
    {n : ℕ | ∃ B : Multiset G, (0 : G) ∉ B ∧ B.sum = 0 ∧
      labeledFactorizationCount B ≤ k ∧ B.card = n}.Nonempty :=
  ⟨0, 0, by simp, by simp, by simpa using hk, by simp⟩

section NarkiewiczFiniteImplicit

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]

/-- **Support-disjointness bound for unique labeled factorization**: if $B \in \mathrm{Multiset}\,G$
contains no $0$, satisfies $\sigma(B) = 0$, and has $|\mathsf{Z}(\tau(B))| \le 1$, then
$|B| \le (|G| - 1)\,D(G)$. -/
theorem card_le_card_sub_one_mul_davenportConstant_of_labeledFactorizationCount_le_one
    {B : Multiset G} (h0 : (0 : G) ∉ B) (hsum : B.sum = 0)
    (h1 : labeledFactorizationCount B ≤ 1) :
    B.card ≤ (Nat.card G - 1) * davenportConstant G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨F, hF⟩ := exists_isLabeledZeroSumFactorization (U := labelSeq B)
    (by rw [map_fst_labelSeq, hsum])
  have huniq : ∀ F', IsLabeledZeroSumFactorization (labelSeq B) F' → F' = F := fun F' hF' ↦ by
    by_contra hne
    have hpair : ({F, F'} : Set (Multiset (Multiset (G × ℕ)))) ⊆ labeledFactorizations B := by
      rintro X (rfl | rfl) <;> assumption
    have h2 : 2 ≤ labeledFactorizationCount B := by
      rw [labeledFactorizationCount_def, ← Set.ncard_pair (Ne.symm hne)]
      exact Set.ncard_le_ncard hpair (finite_labeledFactorizations B)
    omega
  have hrep_ex : ∀ T ∈ F, ∃ p : G × ℕ, p ∈ T ∧ p.1 ≠ 0 := fun T hTF ↦ by
    have hTmin := hF.2 T hTF
    have hTne : T ≠ 0 := fun hT0 ↦ hTmin.1 (by rw [hT0, Multiset.map_zero])
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hTne
    have hpB : p.1 ∈ B := by
      have hpU : p ∈ labelSeq B := Multiset.mem_of_le (hF.1 ▸ Multiset.le_sum_of_mem hTF) hp
      simpa [map_fst_labelSeq] using Multiset.mem_map_of_mem Prod.fst hpU
    exact ⟨p, hp, fun hp0 ↦ h0 (hp0 ▸ hpB)⟩
  let sF : Finset (Multiset (G × ℕ)) :=
    ⟨F, nodup_of_isLabeledZeroSumFactorization (labelSeq_nodup B) hF⟩
  let rep : {T // T ∈ sF} → {g : G // g ≠ 0} :=
    fun T ↦ ⟨(hrep_ex T.val T.property).choose.1, (hrep_ex T.val T.property).choose_spec.2⟩
  have hrep_inj : Function.Injective rep := by
    rintro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ heq; by_contra hne
    have hT₁₂ : T₁ ≠ T₂ := fun h ↦ hne (Subtype.ext h)
    have hT₂_mem : T₂ ∈ F.erase T₁ := (Multiset.mem_erase_of_ne hT₁₂.symm).mpr hT₂
    let R := (F.erase T₁).erase T₂
    have hF_eq : F = T₁ ::ₘ T₂ ::ₘ R :=
      (Multiset.cons_erase hT₁).symm.trans (congrArg (T₁ ::ₘ ·) (Multiset.cons_erase hT₂_mem).symm)
    obtain ⟨F', hF', hF'_ne⟩ := pair_swap_factorization (labelSeq_nodup B) (hF_eq ▸ hF)
      (hrep_ex T₁ hT₁).choose_spec.1 (hrep_ex T₂ hT₂).choose_spec.1
      (Subtype.ext_iff.mp heq) (hrep_ex T₁ hT₁).choose_spec.2
    exact hF'_ne ((huniq F' hF').trans hF_eq)
  have hcard_F : F.card ≤ Nat.card G - 1 := by
    have hle := Fintype.card_le_of_injective rep hrep_inj
    have hdom : Fintype.card {T // T ∈ sF} = F.card := Fintype.card_coe sF
    have hcod : Fintype.card {g : G // g ≠ 0} = Nat.card G - 1 := by
      have hflt : Fintype.card {g : G // g ≠ 0} = ((Finset.univ : Finset G).erase 0).card :=
        Fintype.card_of_subtype ((Finset.univ : Finset G).erase 0) fun g ↦ by simp
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        Nat.card_eq_fintype_card]
    omega
  have hcard_T : ∀ T ∈ F, T.card ≤ davenportConstant G := fun T hTF ↦ by
    simpa using (hF.2 T hTF).card_le_davenportConstant
  have hsum_card : B.card = (F.map Multiset.card).sum := by
    rw [← card_labelSeq B, ← hF.1, ← Multiset.card_join]; rfl
  exact hsum_card ▸ (sum_map_le_mul_of_le hcard_T).trans (Nat.mul_le_mul_right _ hcard_F)

/-- **Universal polynomial upper bound on sequence length for bounded factorization counts**:
for every $k \ge 1$ and $B \in \mathrm{Multiset}\,G$ with $0 \notin B$, $\sigma(B) = 0$, and
$|\mathsf{Z}(\tau(B))| \le k$, one has $|B| \le (|G| - 1)\,D(G) + (k - 1)\,D(G)$. -/
theorem card_le_of_labeledFactorizationCount_le {k : ℕ} (hk : 1 ≤ k) {B : Multiset G}
    (h0 : (0 : G) ∉ B) (hsum : B.sum = 0) (hle : labeledFactorizationCount B ≤ k) :
    B.card ≤ (Nat.card G - 1) * davenportConstant G + (k - 1) * davenportConstant G := by
  suffices ∀ (m : ℕ) {B : Multiset G}, (0 : G) ∉ B → B.sum = 0 →
      labeledFactorizationCount B ≤ 1 + m →
      B.card ≤ (Nat.card G - 1) * davenportConstant G + m * davenportConstant G by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; simpa using this m h0 hsum hle
  intro m; induction m with
  | zero =>
    intro B h0 hsum hle
    simpa using card_le_card_sub_one_mul_davenportConstant_of_labeledFactorizationCount_le_one
      h0 hsum hle
  | succ m ih =>
    intro B h0 hsum hle
    by_cases hle' : labeledFactorizationCount B ≤ 1 + m
    · exact (ih h0 hsum hle').trans (by rw [add_one_mul]; omega)
    · obtain ⟨T, B', hTmin, rfl, h0', hsum', hcnt'⟩ := step_factorization_reduction h0 (by omega)
      have ihB' := ih h0' (hsum'.trans hsum) (by omega)
      have hTcard := hTmin.card_le_davenportConstant
      rw [Multiset.card_add, add_one_mul]; omega

end NarkiewiczFiniteImplicit

section NarkiewiczDef

variable (G : Type*) [AddCommGroup G]

/-- The *$k$-th Narkiewicz constant* $\mathsf{N}_k(G)$ of a finite additive abelian group $G$:
the supremum of $|B|$ over all zero-sum sequences $B \in \mathrm{Multiset}\,G$ with $0 \notin B$
and $|\mathsf{Z}(\tau(B))| \le k$. -/
noncomputable def narkiewiczConstant (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ B : Multiset G, (0 : G) ∉ B ∧ B.sum = 0 ∧
    labeledFactorizationCount B ≤ k ∧ B.card = n}

/-- Definitional unfolding of `AddCommGroup.narkiewiczConstant`. -/
theorem narkiewiczConstant_def (k : ℕ) :
    narkiewiczConstant G k =
      sSup {n : ℕ | ∃ B : Multiset G, (0 : G) ∉ B ∧ B.sum = 0 ∧
        labeledFactorizationCount B ≤ k ∧ B.card = n} := by rfl

/-- At $k = 0$, no zero-sum sequence has $|\mathsf{Z}(\tau(B))| \le 0$, so $\mathsf{N}_0(G) = 0$. -/
@[simp]
theorem narkiewiczConstant_zero : narkiewiczConstant G 0 = 0 := by
  have hempty : {n : ℕ | ∃ B : Multiset G, (0 : G) ∉ B ∧ B.sum = 0 ∧
      labeledFactorizationCount B ≤ 0 ∧ B.card = n} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun B _ hsum hcnt _ ↦ (labeledFactorizationCount_pos_of_sum_eq_zero hsum).not_ge hcnt
  rw [narkiewiczConstant_def, hempty]; simp

end NarkiewiczDef

section NarkiewiczFiniteExplicit

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- For every finite additive abelian group $G$ and $k \in \mathbb{N}$, the Narkiewicz length set
is bounded above. -/
theorem bddAbove_narkiewiczSet (k : ℕ) :
    BddAbove {n : ℕ | ∃ B : Multiset G, (0 : G) ∉ B ∧ B.sum = 0 ∧
      labeledFactorizationCount B ≤ k ∧ B.card = n} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, ?_⟩; rintro _ ⟨B, _, hsum, hcnt, rfl⟩
    exact ((labeledFactorizationCount_pos_of_sum_eq_zero hsum).not_ge hcnt).elim
  · refine ⟨(Nat.card G - 1) * davenportConstant G + (k - 1) * davenportConstant G, ?_⟩
    rintro _ ⟨B, h0, hsum, hcnt, rfl⟩
    exact card_le_of_labeledFactorizationCount_le hk h0 hsum hcnt

end NarkiewiczFiniteExplicit

section NarkiewiczChain

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]

/-- Every zero-sum sequence $B$ over $G \setminus \{0\}$ with $|\mathsf{Z}(\tau(B))| \le k$ has
length at most $\mathsf{N}_k(G)$. -/
theorem card_le_narkiewiczConstant_of_labeledFactorizationCount_le {k : ℕ} {B : Multiset G}
    (h0 : (0 : G) ∉ B) (hsum : B.sum = 0) (hle : labeledFactorizationCount B ≤ k) :
    B.card ≤ narkiewiczConstant G k :=
  le_csSup (bddAbove_narkiewiczSet G k) ⟨B, h0, hsum, hle, rfl⟩

/-- Monotonicity of Narkiewicz constants: $j \le k \implies \mathsf{N}_j(G) \le \mathsf{N}_k(G)$. -/
theorem narkiewiczConstant_mono {j k : ℕ} (hjk : j ≤ k) :
    narkiewiczConstant G j ≤ narkiewiczConstant G k := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [narkiewiczConstant_def G j]; refine csSup_le (narkiewiczSet_nonempty G hj) ?_
    rintro _ ⟨B, h0, hsum, hcnt, rfl⟩
    exact card_le_narkiewiczConstant_of_labeledFactorizationCount_le h0 hsum (hcnt.trans hjk)

/-- **Geroldinger--Halter-Koch lower bound**: for every nontrivial finite additive abelian group
$G$, $D(G) \le \mathsf{N}_1(G)$. -/
theorem davenportConstant_le_narkiewiczConstant_one [Nontrivial G] :
    davenportConstant G ≤ narkiewiczConstant G 1 := by
  obtain ⟨S, hS_free, hS_card⟩ := exists_isZeroSumFreeSeq_smallDavenportConstant G
  have hd_gt1 : 1 < davenportConstant G := by
    by_contra hle1; have := one_le_davenportConstant G
    exact not_subsingleton G (davenportConstant_eq_one_iff.mp (by omega))
  have hS_pos : 0 < S.card := by
    have := davenportConstant_eq_smallDavenportConstant_add_one G; omega
  let B : Multiset G := (-S.sum) ::ₘ S
  have hsum_ne0 : S.sum ≠ 0 := hS_free S le_rfl (Multiset.card_pos.mp hS_pos)
  have h0_not_B : (0 : G) ∉ B := fun hmem ↦ by
    rcases Multiset.mem_cons.mp hmem with hneg0 | hmemS
    · exact hsum_ne0 (neg_eq_zero.mp hneg0.symm)
    · exact hS_free.ne_zero_of_mem hmemS rfl
  have hB_min : AddCommMonoid.IsMinimalZeroSumSeq B := by
    refine ⟨Multiset.cons_ne_zero, by simp [B], fun T hT hTne hTneB hTsum ↦ ?_⟩
    classical
    by_cases hneg_mem : -S.sum ∈ T
    · set s := -S.sum
      obtain ⟨U, hSU⟩ := Multiset.le_iff_exists_add.mp (Multiset.erase_le_iff_le_cons.mpr hT)
      have hUne : U ≠ 0 := fun hU0 ↦ hTneB <| by
        rw [hU0, add_zero] at hSU; rw [← Multiset.cons_erase hneg_mem, ← hSU]
      have hT_sum_eq : T.sum = s + (T.erase s).sum := by
        conv_lhs => rw [← Multiset.cons_erase hneg_mem]
        rw [Multiset.sum_cons]
      have hUsum0 : U.sum = 0 := by
        have hlin : -((T.erase s).sum + U.sum) + (T.erase s).sum = 0 := by
          rw [← Multiset.sum_add, ← hSU]; exact hT_sum_eq.symm.trans hTsum
        calc U.sum = -(-((T.erase s).sum + U.sum) + (T.erase s).sum) := by abel
          _ = 0 := by rw [hlin, neg_zero]
      exact hS_free U (hSU ▸ Multiset.le_add_left U _) hUne hUsum0
    · exact hS_free T ((Multiset.le_cons_of_notMem hneg_mem).mp hT) hTne hTsum
  have hle_nark := card_le_narkiewiczConstant_of_labeledFactorizationCount_le h0_not_B hB_min.2.1
    (labeledFactorizationCount_eq_one_of_isMinimalZeroSumSeq hB_min).le
  rwa [Multiset.card_cons, hS_card, ← davenportConstant_eq_smallDavenportConstant_add_one G]
    at hle_nark

/-- **Geroldinger--Halter-Koch upper bound**: for every $k \ge 1$ and every finite additive abelian
group $G$, $\mathsf{N}_k(G) \le \mathsf{N}_1(G) + (k - 1)\,D(G)$. -/
theorem narkiewiczConstant_le_add_mul_davenportConstant {k : ℕ} (hk : 1 ≤ k) :
    narkiewiczConstant G k ≤ narkiewiczConstant G 1 + (k - 1) * davenportConstant G := by
  suffices ∀ (m : ℕ) {B : Multiset G}, (0 : G) ∉ B → B.sum = 0 →
      labeledFactorizationCount B ≤ 1 + m →
      B.card ≤ narkiewiczConstant G 1 + m * davenportConstant G by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [narkiewiczConstant_def G (1 + m)]; refine csSup_le (narkiewiczSet_nonempty G hk) ?_
    rintro _ ⟨B, h0, hsum, hcnt, rfl⟩; simpa using this m h0 hsum hcnt
  intro m; induction m with
  | zero =>
    intro B h0 hsum hle
    simpa using card_le_narkiewiczConstant_of_labeledFactorizationCount_le h0 hsum hle
  | succ m ih =>
    intro B h0 hsum hle
    by_cases hle' : labeledFactorizationCount B ≤ 1 + m
    · exact (ih h0 hsum hle').trans (by rw [add_one_mul]; omega)
    · obtain ⟨T, B', hTmin, rfl, h0', hsum', hcnt'⟩ := step_factorization_reduction h0 (by omega)
      have ihB' := ih h0' (hsum'.trans hsum) (by omega)
      have hTcard := hTmin.card_le_davenportConstant
      rw [Multiset.card_add, add_one_mul]; omega

end NarkiewiczChain

section NarkiewiczCongr

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Isomorphism invariance of the $k$-th Narkiewicz constant $\mathsf{N}_k(G)$. -/
theorem narkiewiczConstant_congr (e : G ≃+ H) (k : ℕ) :
    narkiewiczConstant G k = narkiewiczConstant H k := by
  rw [narkiewiczConstant_def, narkiewiczConstant_def]; congr 1; ext n
  refine ⟨fun ⟨B, h0, hsum, hcnt, hcard⟩ ↦ ⟨B.map e, ?_, ?_, by simpa using hcnt,
      by simpa using hcard⟩,
    fun ⟨B', h0', hsum', hcnt', hcard'⟩ ↦ ⟨B'.map e.symm, ?_, ?_, by simpa using hcnt',
      by simpa using hcard'⟩⟩
  · intro hmem; obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp hmem
    exact h0 (e.injective (hx0.trans (map_zero e).symm) ▸ hx)
  · rw [← map_multiset_sum e, hsum, map_zero]
  · intro hmem; obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp hmem
    exact h0' (e.symm.injective (hy0.trans (map_zero e.symm).symm) ▸ hy)
  · rw [← map_multiset_sum e.symm, hsum', map_zero]

end NarkiewiczCongr

/-! ### 5. Concrete benchmark witnesses on `ZMod` -/

section ZModBenchmarks

/-- Positive and negative witnesses for `IsZeroSumFreeSeq` and `IsMinimalZeroSumSeq` on
`ZMod 6`, together with exact cross-number evaluation $\mathsf{k}(\{2, 3\}) = 5/6$. -/
theorem zeroSumInvariants_witness_zmod_six :
    Nontrivial (ZMod 6) ∧
      AddCommMonoid.IsZeroSumFreeSeq ({(2 : ZMod 6), (3 : ZMod 6)} : Multiset (ZMod 6)) ∧
      ¬ AddCommMonoid.IsZeroSumFreeSeq
        ({(1 : ZMod 6), (2 : ZMod 6), (3 : ZMod 6)} : Multiset (ZMod 6)) ∧
      AddCommMonoid.IsMinimalZeroSumSeq
        ({(1 : ZMod 6), (2 : ZMod 6), (3 : ZMod 6)} : Multiset (ZMod 6)) ∧
      ¬ AddCommMonoid.IsMinimalZeroSumSeq
        ({(3 : ZMod 6), (3 : ZMod 6), (0 : ZMod 6)} : Multiset (ZMod 6)) ∧
      AddCommMonoid.crossNumber ({(2 : ZMod 6), (3 : ZMod 6)} : Multiset (ZMod 6)) = 5 / 6 := by
  have : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · have hpow : ∀ T ∈ ({(2 : ZMod 6), (3 : ZMod 6)} : Multiset (ZMod 6)).powerset,
        T ≠ 0 → T.sum ≠ 0 := by decide
    exact fun T hT ↦ hpow T (Multiset.mem_powerset.mpr hT)
  · rw [AddCommMonoid.not_isZeroSumFreeSeq_iff]
    exact ⟨{(1 : ZMod 6), (2 : ZMod 6), (3 : ZMod 6)}, le_rfl, Multiset.cons_ne_zero, by decide⟩
  · have hpow : ∀ T ∈ ({(1 : ZMod 6), (2 : ZMod 6), (3 : ZMod 6)} : Multiset (ZMod 6)).powerset,
        T ≠ 0 → T ≠ {(1 : ZMod 6), (2 : ZMod 6), (3 : ZMod 6)} → T.sum ≠ 0 := by decide
    exact ⟨Multiset.cons_ne_zero, by decide, fun T hT ↦ hpow T (Multiset.mem_powerset.mpr hT)⟩
  · intro hmin
    have hc := congrArg Multiset.card (hmin.eq_singleton_zero_of_zero_mem (by decide))
    simp at hc
  · have ho2 : addOrderOf (2 : ZMod 6) = 3 := by
      simpa using ZMod.addOrderOf_coe 2 (by decide : (6 : ℕ) ≠ 0)
    have ho3 : addOrderOf (3 : ZMod 6) = 2 := by
      simpa using ZMod.addOrderOf_coe 3 (by decide : (6 : ℕ) ≠ 0)
    rw [Multiset.insert_eq_cons, AddCommMonoid.crossNumber_cons,
      AddCommMonoid.crossNumber_singleton, ho2, ho3]
    norm_num

/-- Concrete evaluation $\mathsf{N}_1(\mathbb{Z}/2\mathbb{Z}) = 2$. -/
theorem narkiewiczConstant_one_zmod_two : narkiewiczConstant (ZMod 2) 1 = 2 := by
  have : Fact (1 < 2) := ⟨by decide⟩
  refine le_antisymm ?_
    (by simpa [davenportConstant_zmod] using
      davenportConstant_le_narkiewiczConstant_one (G := ZMod 2))
  rw [narkiewiczConstant_def]
  refine csSup_le (narkiewiczSet_nonempty (ZMod 2) le_rfl) ?_
  rintro _ ⟨B, h0, hsum, hcnt, rfl⟩
  simpa [Nat.card_zmod, davenportConstant_zmod] using
    card_le_card_sub_one_mul_davenportConstant_of_labeledFactorizationCount_le_one h0 hsum hcnt

end ZModBenchmarks

end AddCommGroup

end
