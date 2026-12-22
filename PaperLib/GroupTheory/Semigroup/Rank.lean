module

public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import Mathlib.Data.Set.Card

/-!
# Finite Generation, Minimal Generating Sets, and Rank of Semigroups

Reusable algebraic infrastructure for finite generation of semigroups (`PaperLib.Semigroup.FG`),
minimal generating sets (`PaperLib.Semigroup.IsMinGeneratingSet`), semigroup rank
(`PaperLib.Semigroup.rank`), closure factorizations in `WithOne S`, invariant and Green's
$\mathcal{R}^*$-class lower bounds on rank, exact rank of monoids with trivial unit group, and
concrete evaluations on finite left-zero bands:

1. **Finite generation (`PaperLib.Semigroup.FG`)**: finite `Finset` and `Set.Finite`
   characterizations (`PaperLib.Semigroup.fg_iff`,
   `PaperLib.Semigroup.fg_iff_exists_finite_set`), finite semigroups
   (`PaperLib.Semigroup.instFGOfFinite`), and preservation under surjective `MulHom`s
   (`PaperLib.Semigroup.FG.of_surjective`).
2. **Semigroup rank (`PaperLib.Semigroup.rank`)**: infimum definition via `sInf`
   (`PaperLib.Semigroup.rank_def`), attainment (`PaperLib.Semigroup.rank_spec`), upper and lower
   bound characterizations via `Finset.card` and `Set.ncard` (`PaperLib.Semigroup.rank_le`,
   `PaperLib.Semigroup.rank_le_ncard`, `PaperLib.Semigroup.le_rank_iff`,
   `PaperLib.Semigroup.le_rank_iff_ncard`, `PaperLib.Semigroup.rank_eq_iff`), empty, nonempty,
   and singleton cases (`PaperLib.Semigroup.rank_eq_zero_of_isEmpty`,
   `PaperLib.Semigroup.rank_pos`, `PaperLib.Semigroup.rank_unique`), monotonicity along surjective
   homomorphisms (`PaperLib.Semigroup.rank_le_of_surjective`), isomorphism invariance
   (`PaperLib.Semigroup.rank_congr`, `PaperLib.Subsemigroup.rank_congr`), and closure bounds
   (`PaperLib.Subsemigroup.rank_closure_finset_le_card`,
   `PaperLib.Subsemigroup.rank_closure_le_ncard`).
3. **Minimal generating sets (`PaperLib.Semigroup.IsMinGeneratingSet`)**: cardinality equality with
   `PaperLib.Semigroup.rank` (`PaperLib.Semigroup.IsMinGeneratingSet.ncard_eq_rank`,
   `PaperLib.Semigroup.isMinGeneratingSet_iff_ncard_eq_rank`,
   `PaperLib.Semigroup.isMinGeneratingSet_finset_iff`), existence
   (`PaperLib.Semigroup.exists_isMinGeneratingSet`), and irredundancy of proper subsets
   (`PaperLib.Semigroup.IsMinGeneratingSet.closure_ssubset_ne_top`).
4. **Closure factorizations, $\mathcal{R}^*$-bounds, trivial-unit monoids, and left-zero bands**:
   leftmost generator factorization (`PaperLib.Semigroup.exists_first_factor_of_mem_closure`), first
   factor outside a multiplicatively closed subset
   (`PaperLib.Semigroup.exists_first_nonMem_factor_of_mem_closure`), apex-subsemigroup generation
   above a two-sided ideal (`PaperLib.Semigroup.closure_subsemigroup_eq_top_of_mul_mem_imp`),
   right-multiplication-invariant layer lower bound
   (`PaperLib.Semigroup.card_le_rank_of_invariant_on_layer`), unit-subsemigroup and layer-orbit
   lower bound (`PaperLib.Semigroup.rank_add_card_le_rank_of_unit_subsemigroup`), Green's
   $\mathcal{R}^*$-class counting lower bound (`PaperLib.Semigroup.card_greenRStar_le_rank`),
   rank formula $\mathrm{rank}(M) = \mathrm{rank}(M \setminus \{1\}) + 1$ when $M \setminus \{1\}$
   is a subsemigroup (`PaperLib.Semigroup.fg_monoid_of_fg_nonOne`,
   `PaperLib.Semigroup.rank_monoid_eq_rank_nonOne_add_one`), and exact rank formulas on finite
   left-zero semigroups and their unitizations (`PaperLib.Semigroup.rank_eq_card_of_mul_eq_left`,
   `PaperLib.Semigroup.rank_withOne_eq_card_add_one_of_mul_eq_left`).

## Main declarations

- `PaperLib.Semigroup.FG`, `PaperLib.Semigroup.fg_iff`,
  `PaperLib.Semigroup.fg_iff_exists_finite_set`, `PaperLib.Semigroup.instFGOfFinite`,
  `PaperLib.Semigroup.FG.of_surjective`.
- `PaperLib.Semigroup.rank`, `PaperLib.Semigroup.rank_def`, `PaperLib.Semigroup.rank_spec`,
  `PaperLib.Semigroup.rank_le`, `PaperLib.Semigroup.rank_le_ncard`,
  `PaperLib.Semigroup.le_rank_iff`, `PaperLib.Semigroup.le_rank_iff_ncard`,
  `PaperLib.Semigroup.rank_eq_iff`, `PaperLib.Semigroup.rank_eq_zero_of_isEmpty`,
  `PaperLib.Semigroup.rank_pos`, `PaperLib.Semigroup.rank_unique`,
  `PaperLib.Semigroup.rank_le_of_surjective`, `PaperLib.Semigroup.rank_congr`,
  `PaperLib.Subsemigroup.rank_congr`, `PaperLib.Subsemigroup.rank_closure_finset_le_card`,
  `PaperLib.Subsemigroup.rank_closure_le_ncard`.
- `PaperLib.Semigroup.IsMinGeneratingSet`, `PaperLib.Semigroup.isMinGeneratingSet_def`,
  `PaperLib.Semigroup.isMinGeneratingSet_iff`,
  `PaperLib.Semigroup.IsMinGeneratingSet.ncard_eq_rank`,
  `PaperLib.Semigroup.isMinGeneratingSet_iff_ncard_eq_rank`,
  `PaperLib.Semigroup.isMinGeneratingSet_finset_iff`,
  `PaperLib.Semigroup.exists_isMinGeneratingSet`,
  `PaperLib.Semigroup.IsMinGeneratingSet.closure_ssubset_ne_top`.
- `PaperLib.Semigroup.exists_first_factor_of_mem_closure`,
  `PaperLib.Semigroup.exists_first_nonMem_factor_of_mem_closure`,
  `PaperLib.Semigroup.closure_subsemigroup_eq_top_of_mul_mem_imp`,
  `PaperLib.Semigroup.card_le_rank_of_invariant_on_layer`,
  `PaperLib.Semigroup.rank_add_card_le_rank_of_unit_subsemigroup`,
  `PaperLib.Semigroup.card_greenRStar_le_rank`, `PaperLib.Semigroup.fg_monoid_of_fg_nonOne`,
  `PaperLib.Semigroup.rank_monoid_eq_rank_nonOne_add_one`,
  `PaperLib.Semigroup.rank_eq_card_of_mul_eq_left`,
  `PaperLib.Semigroup.rank_withOne_eq_card_add_one_of_mul_eq_left`.

## References

* B. Ali, M. A. Jada, M. M. Zubairu, *On the Ranks of Semigroup of Order-preserving or
  Order-reversing Partial Contraction Mappings on a Finite Chain*, arXiv:2206.15299 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Semigroup (GreenRStar greenRStar_equivalence)

namespace PaperLib.Semigroup

/-! ### 1. Finite Generation of Semigroups -/

/-- A semigroup $S$ is *finitely generated* if it admits a finite subset generating $S$ as a
semigroup. -/
class FG (S : Type*) [Semigroup S] : Prop where
  /-- Existence of a finite generating subset of the semigroup. -/
  out : ∃ A : Finset S, Subsemigroup.closure (A : Set S) = ⊤

/-- `PaperLib.Semigroup.FG S` holds if and only if some `Finset S` generates $S$ as a semigroup. -/
theorem fg_iff {S : Type*} [Semigroup S] :
    FG S ↔ ∃ A : Finset S, Subsemigroup.closure (A : Set S) = ⊤ :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- `PaperLib.Semigroup.FG S` holds if and only if $S$ admits a finite subset whose semigroup
closure is `⊤`. -/
theorem fg_iff_exists_finite_set {S : Type*} [Semigroup S] :
    FG S ↔ ∃ A : Set S, A.Finite ∧ Subsemigroup.closure A = ⊤ :=
  fg_iff.trans
    ⟨fun ⟨A, hA⟩ ↦ ⟨A, A.finite_toSet, hA⟩,
     fun ⟨A, hFin, hA⟩ ↦ ⟨hFin.toFinset, by rwa [hFin.coe_toFinset]⟩⟩

/-- Every finite semigroup is finitely generated. -/
instance instFGOfFinite (S : Type*) [Semigroup S] [Finite S] : FG S := by
  cases nonempty_fintype S
  exact ⟨⟨Finset.univ, by simp⟩⟩

private lemma mem_closure_image {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    {A : Set S} {x : S} (hx : x ∈ Subsemigroup.closure A) :
    f x ∈ Subsemigroup.closure (f '' A) :=
  Subsemigroup.closure_induction
    (fun a ha ↦ Subsemigroup.subset_closure ⟨a, ha, rfl⟩)
    (fun y z _ _ hy hz ↦ by rw [map_mul]; exact mul_mem hy hz)
    hx

/-- A surjective semigroup homomorphism transfers `PaperLib.Semigroup.FG` from domain to
codomain. -/
theorem FG.of_surjective {S T : Type*} [Semigroup S] [Semigroup T] [FG S] (f : S →ₙ* T)
    (hf : Function.Surjective f) : FG T := by
  classical
  obtain ⟨A, hA⟩ := FG.out (S := S)
  refine ⟨⟨A.image f, eq_top_iff.mpr fun t _ ↦ ?_⟩⟩
  obtain ⟨s, rfl⟩ := hf t
  have hs : s ∈ Subsemigroup.closure (A : Set S) := by rw [hA]; trivial
  rw [Finset.coe_image]
  exact mem_closure_image f hs

/-! ### 2. Semigroup Rank -/

/-- The *rank* $\mathrm{rank}(S)$ of a semigroup $S$, defined as the minimum cardinality of a
finite generating set of $S$ (taking the infimum value $0$ if no finite generating set exists). -/
@[expose] noncomputable def rank (S : Type*) [Semigroup S] : ℕ :=
  sInf {k : ℕ | ∃ A : Finset S, A.card = k ∧ Subsemigroup.closure (A : Set S) = ⊤}

lemma rank_def (S : Type*) [Semigroup S] :
    rank S = sInf {k : ℕ | ∃ A : Finset S, A.card = k ∧ Subsemigroup.closure (A : Set S) = ⊤} :=
  rfl

/-- Every finitely generated semigroup admits a generating `Finset` of cardinality `rank S`. -/
theorem rank_spec (S : Type*) [Semigroup S] [FG S] :
    ∃ A : Finset S, A.card = rank S ∧ Subsemigroup.closure (A : Set S) = ⊤ := by
  obtain ⟨A, hA⟩ := FG.out (S := S)
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ B : Finset S, B.card = k ∧ Subsemigroup.closure (B : Set S) = ⊤})
    ⟨A.card, A, rfl, hA⟩

/-- The rank of $S$ is bounded above by the cardinality of any generating `Finset`. -/
theorem rank_le {S : Type*} [Semigroup S] {A : Finset S}
    (hA : Subsemigroup.closure (A : Set S) = ⊤) : rank S ≤ A.card :=
  Nat.sInf_le ⟨A, rfl, hA⟩

/-- The rank of $S$ is bounded above by `A.ncard` for any finite generating subset $A \subseteq S$.
-/
theorem rank_le_ncard {S : Type*} [Semigroup S] {A : Set S} (hFin : A.Finite)
    (hA : Subsemigroup.closure A = ⊤) : rank S ≤ A.ncard := by
  rw [Set.ncard_eq_toFinset_card A hFin]
  exact rank_le (by rwa [hFin.coe_toFinset])

/-- For a finitely generated semigroup $S$, $k \le \mathrm{rank}(S)$ holds iff every generating
`Finset` has cardinality at least $k$. -/
theorem le_rank_iff {S : Type*} [Semigroup S] [FG S] {k : ℕ} :
    k ≤ rank S ↔ ∀ A : Finset S, Subsemigroup.closure (A : Set S) = ⊤ → k ≤ A.card :=
  ⟨fun hk _ hA ↦ hk.trans (rank_le hA),
   fun h ↦ let ⟨A, hcard, hA⟩ := rank_spec S; hcard ▸ h A hA⟩

/-- For a finitely generated semigroup $S$, $k \le \mathrm{rank}(S)$ holds iff every finite
generating set $A \subseteq S$ has `k ≤ A.ncard`. -/
theorem le_rank_iff_ncard {S : Type*} [Semigroup S] [FG S] {k : ℕ} :
    k ≤ rank S ↔ ∀ A : Set S, A.Finite → Subsemigroup.closure A = ⊤ → k ≤ A.ncard :=
  ⟨fun hk _ hFin hA ↦ hk.trans (rank_le_ncard hFin hA),
   fun h ↦ le_rank_iff.mpr fun A hA ↦ by
     simpa only [Set.ncard_coe_finset] using h A A.finite_toSet hA⟩

/-- Characterization of `rank S = k` for a finitely generated semigroup $S$ via existence of a
generating `Finset` of size $k$ and lower bound $k$ on all generating `Finset`s. -/
theorem rank_eq_iff {S : Type*} [Semigroup S] [FG S] {k : ℕ} :
    rank S = k ↔
      (∃ A : Finset S, A.card = k ∧ Subsemigroup.closure (A : Set S) = ⊤) ∧
        (∀ B : Finset S, Subsemigroup.closure (B : Set S) = ⊤ → k ≤ B.card) :=
  ⟨by rintro rfl; exact ⟨rank_spec S, le_rank_iff.mp le_rfl⟩,
   fun ⟨⟨A, hcard, hA⟩, hle⟩ ↦ le_antisymm (hcard ▸ rank_le hA) (le_rank_iff.mpr hle)⟩

/-- An empty semigroup has rank $0$. -/
theorem rank_eq_zero_of_isEmpty (S : Type*) [Semigroup S] [IsEmpty S] : rank S = 0 :=
  Nat.eq_zero_of_le_zero (rank_le (A := ∅) (eq_top_iff.mpr fun x _ ↦ isEmptyElim x))

/-- Every nonempty finitely generated semigroup has strictly positive rank. -/
theorem rank_pos (S : Type*) [Semigroup S] [Nonempty S] [FG S] : 0 < rank S := by
  obtain ⟨x⟩ := ‹Nonempty S›
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨A, hcard, hA⟩ := rank_spec S
  rw [h0, Finset.card_eq_zero] at hcard
  subst hcard
  have hx : x ∈ (⊤ : Subsemigroup S) := trivial
  rw [← hA, Finset.coe_empty, Subsemigroup.closure_empty] at hx
  exact hx

/-- A singleton semigroup has rank $1$. -/
theorem rank_unique (S : Type*) [Semigroup S] [Unique S] : rank S = 1 := by
  refine le_antisymm ?_ (rank_pos S)
  have htop : Subsemigroup.closure (({default} : Finset S) : Set S) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Subsingleton.elim default x ▸
      Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_singleton_self default))
  simpa only [Finset.card_singleton] using rank_le htop

/-- Surjective semigroup homomorphisms do not increase rank when the domain is finitely generated.
-/
theorem rank_le_of_surjective {S T : Type*} [Semigroup S] [Semigroup T] [FG S] (f : S →ₙ* T)
    (hf : Function.Surjective f) : rank T ≤ rank S := by
  classical
  obtain ⟨A, hcard, hA⟩ := rank_spec S
  have hAT : Subsemigroup.closure ((A.image f : Finset T) : Set T) = ⊤ :=
    eq_top_iff.mpr fun t _ ↦ by
      obtain ⟨s, rfl⟩ := hf t
      have hs : s ∈ Subsemigroup.closure (A : Set S) := by rw [hA]; trivial
      rw [Finset.coe_image]
      exact mem_closure_image f hs
  exact (rank_le hAT).trans (Finset.card_image_le.trans_eq hcard)

private lemma card_generating_finset_subset_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) :
    {k : ℕ | ∃ A : Finset S, A.card = k ∧ Subsemigroup.closure (A : Set S) = ⊤} ⊆
      {k : ℕ | ∃ B : Finset T, B.card = k ∧ Subsemigroup.closure (B : Set T) = ⊤} := by
  rintro _ ⟨A, rfl, hA⟩
  refine ⟨A.map ⟨e, e.injective⟩, Finset.card_map _, eq_top_iff.mpr fun t _ ↦ ?_⟩
  have hs : e.symm t ∈ Subsemigroup.closure (A : Set S) := by rw [hA]; trivial
  have ht := mem_closure_image e.toMulHom hs
  simpa only [Finset.coe_map, Function.Embedding.coeFn_mk, MulEquiv.coe_toMulHom,
    e.apply_symm_apply] using ht

/-- Isomorphic semigroups have equal rank. -/
theorem rank_congr {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) : rank S = rank T :=
  congrArg sInf (Set.Subset.antisymm (card_generating_finset_subset_of_mulEquiv e)
    (card_generating_finset_subset_of_mulEquiv e.symm))

end PaperLib.Semigroup

namespace PaperLib.Subsemigroup

/-- Equal subsemigroups have equal rank. -/
theorem rank_congr {S : Type*} [Semigroup S] {H K : _root_.Subsemigroup S}
    (h : H = K) : PaperLib.Semigroup.rank H = PaperLib.Semigroup.rank K :=
  h ▸ rfl

/-- The rank of the subsemigroup generated by `A : Finset S` is at most `A.card`. -/
theorem rank_closure_finset_le_card {S : Type*} [Semigroup S] (A : Finset S) :
    PaperLib.Semigroup.rank (_root_.Subsemigroup.closure (A : Set S)) ≤ A.card := by
  classical
  let H := _root_.Subsemigroup.closure (A : Set S)
  let f : {x // x ∈ A} → H := fun x ↦ ⟨x.val, _root_.Subsemigroup.subset_closure x.property⟩
  let B : Finset H := A.attach.image f
  have hB : _root_.Subsemigroup.closure (B : Set H) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    exact _root_.Subsemigroup.closure_induction
      (p := fun z hz ↦ (⟨z, hz⟩ : H) ∈ _root_.Subsemigroup.closure (B : Set H))
      (fun z hz ↦ _root_.Subsemigroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)))
      (fun _ _ _ _ hy hz ↦ mul_mem hy hz) hx
  exact (PaperLib.Semigroup.rank_le hB).trans (Finset.card_image_le.trans_eq A.card_attach)

/-- The rank of the subsemigroup generated by a finite set `A : Set S` is at most `A.ncard`. -/
theorem rank_closure_le_ncard {S : Type*} [Semigroup S] {A : Set S}
    (hFin : A.Finite) : PaperLib.Semigroup.rank (_root_.Subsemigroup.closure A) ≤ A.ncard := by
  rw [Set.ncard_eq_toFinset_card A hFin,
    ← rank_congr (congrArg _root_.Subsemigroup.closure hFin.coe_toFinset)]
  exact rank_closure_finset_le_card hFin.toFinset

end PaperLib.Subsemigroup

namespace PaperLib.Semigroup

/-! ### 3. Minimal Generating Sets -/

/-- A subset $A \subseteq S$ is a *minimal generating set* (of minimum cardinality) of $S$ if $A$
is finite, generates $S$, and has minimum `Set.ncard` among all finite generating subsets of $S$. -/
@[expose] def IsMinGeneratingSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  A.Finite ∧ Subsemigroup.closure A = ⊤ ∧
    ∀ B : Set S, B.Finite → Subsemigroup.closure B = ⊤ → A.ncard ≤ B.ncard

lemma isMinGeneratingSet_def {S : Type*} [Semigroup S] (A : Set S) :
    IsMinGeneratingSet A =
      (A.Finite ∧ Subsemigroup.closure A = ⊤ ∧
        ∀ B : Set S, B.Finite → Subsemigroup.closure B = ⊤ → A.ncard ≤ B.ncard) :=
  rfl

@[grind =]
theorem isMinGeneratingSet_iff {S : Type*} [Semigroup S] {A : Set S} :
    IsMinGeneratingSet A ↔
      A.Finite ∧ Subsemigroup.closure A = ⊤ ∧
        ∀ B : Set S, B.Finite → Subsemigroup.closure B = ⊤ → A.ncard ≤ B.ncard :=
  Iff.rfl

/-- Every minimal generating set of $S$ has cardinality equal to `PaperLib.Semigroup.rank S`. -/
theorem IsMinGeneratingSet.ncard_eq_rank {S : Type*} [Semigroup S] {A : Set S}
    (h : IsMinGeneratingSet A) : A.ncard = rank S := by
  have : FG S := fg_iff_exists_finite_set.mpr ⟨A, h.1, h.2.1⟩
  exact le_antisymm (le_rank_iff_ncard.mpr h.2.2) (rank_le_ncard h.1 h.2.1)

/-- A subset $A \subseteq S$ of a semigroup $S$ is a minimal generating set iff $A$ is finite,
generates $S$, and satisfies `A.ncard = rank S`. -/
theorem isMinGeneratingSet_iff_ncard_eq_rank {S : Type*} [Semigroup S] {A : Set S} :
    IsMinGeneratingSet A ↔ A.Finite ∧ Subsemigroup.closure A = ⊤ ∧ A.ncard = rank S :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.ncard_eq_rank⟩,
   fun ⟨hFin, hA, hcard⟩ ↦ ⟨hFin, hA, fun _ hBFin hB ↦ hcard ▸ rank_le_ncard hBFin hB⟩⟩

/-- For a `Finset` $A$ in a semigroup $S$, `(A : Set S)` is a minimal generating set iff it
generates $S$ and `A.card = rank S`. -/
theorem isMinGeneratingSet_finset_iff {S : Type*} [Semigroup S] {A : Finset S} :
    IsMinGeneratingSet (A : Set S) ↔ Subsemigroup.closure (A : Set S) = ⊤ ∧ A.card = rank S := by
  rw [isMinGeneratingSet_iff_ncard_eq_rank, Set.ncard_coe_finset]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨A.finite_toSet, h1, h2⟩⟩

/-- Every finitely generated semigroup possesses a minimal generating set. -/
theorem exists_isMinGeneratingSet (S : Type*) [Semigroup S] [FG S] :
    ∃ A : Set S, IsMinGeneratingSet A := by
  obtain ⟨A, hcard, hA⟩ := rank_spec S
  exact ⟨A, isMinGeneratingSet_finset_iff.mpr ⟨hA, hcard⟩⟩

/-- Irredundancy of minimal generating sets: no proper subset of a minimal generating set can
generate the whole semigroup. -/
theorem IsMinGeneratingSet.closure_ssubset_ne_top {S : Type*} [Semigroup S] {A B : Set S}
    (hA : IsMinGeneratingSet A) (hBA : B ⊂ A) : Subsemigroup.closure B ≠ ⊤ := fun hB ↦
  not_lt_of_ge (hA.2.2 B (hA.1.subset hBA.subset) hB) (Set.ncard_lt_ncard hBA hA.1)

/-! ### 4. Closure Factorizations, $\mathcal{R}^*$-Orbit Lower Bounds, and Trivial-Unit Monoids -/

/-- Every element $x \in \langle A \rangle$ factors in $S^1 = \mathrm{WithOne}(S)$ as $x = a v$ for
some leftmost generator $a \in A$ and $v \in S^1$. -/
theorem exists_first_factor_of_mem_closure {S : Type*} [Semigroup S] {A : Set S} {x : S}
    (hx : x ∈ Subsemigroup.closure A) :
    ∃ a ∈ A, ∃ v : WithOne S, (x : WithOne S) = (a : WithOne S) * v :=
  Subsemigroup.closure_induction
    (fun a ha ↦ ⟨a, ha, 1, (mul_one _).symm⟩)
    (fun y z _ _ ⟨a, ha, v, hv⟩ _ ↦
      ⟨a, ha, v * (z : WithOne S), by rw [WithOne.coe_mul, hv, mul_assoc]⟩)
    hx

/-- First non-$U$ factor in a semigroup closure: if $U \subseteq S$ is closed under multiplication
and $x \in \langle A \rangle \setminus U$, then $x = u a v$ in $S^1$ for some $a \in A \setminus U$
and $u, v \in S^1$ with $u \in U \cup \{1\}$. -/
theorem exists_first_nonMem_factor_of_mem_closure {S : Type*} [Semigroup S] {A U : Set S}
    (hU : ∀ ⦃x y : S⦄, x ∈ U → y ∈ U → x * y ∈ U) {x : S}
    (hx : x ∈ Subsemigroup.closure A) (hxU : x ∉ U) :
    ∃ a ∈ A \ U, ∃ u v : WithOne S,
      (∀ s : S, u = (s : WithOne S) → s ∈ U) ∧ (x : WithOne S) = u * (a : WithOne S) * v := by
  revert hxU
  refine Subsemigroup.closure_induction (p := fun z _ ↦ z ∉ U →
      ∃ a ∈ A \ U, ∃ u v : WithOne S,
        (∀ s : S, u = (s : WithOne S) → s ∈ U) ∧ (z : WithOne S) = u * (a : WithOne S) * v)
    (fun a ha haU ↦ ⟨a, ⟨ha, haU⟩, 1, 1,
      fun _ hs ↦ False.elim (WithOne.one_ne_coe hs), by rw [one_mul, mul_one]⟩)
    (fun y z _ _ ihy ihz hyzU ↦ ?_) hx
  by_cases hyU : y ∈ U
  · have hzU : z ∉ U := fun hzU ↦ hyzU (hU hyU hzU)
    obtain ⟨a, ha, u, v, hu, hz_eq⟩ := ihz hzU
    refine ⟨a, ha, (y : WithOne S) * u, v, fun s hs ↦ ?_, ?_⟩
    · cases u with
      | one =>
        rw [mul_one] at hs
        exact WithOne.coe_inj.mp hs ▸ hyU
      | coe t =>
        rw [← WithOne.coe_mul] at hs
        exact WithOne.coe_inj.mp hs ▸ hU hyU (hu t rfl)
    · rw [WithOne.coe_mul, hz_eq, ← mul_assoc, ← mul_assoc]
  · obtain ⟨a, ha, u, v, hu, hy_eq⟩ := ihy hyU
    exact ⟨a, ha, u, v * (z : WithOne S), hu, by rw [WithOne.coe_mul, hy_eq, mul_assoc]⟩

/-- Apex-subsemigroup generation above a two-sided ideal: if $U \le S$ is a subsemigroup whose
complement $S \setminus U$ is a two-sided ideal (equivalently, $x y \in U \implies x \in U \land
y \in U$), then for every generating subset $A \subseteq S$, the intersection
$\{u \in U \mid (u : S) \in A\}$ generates $U$. -/
theorem closure_subsemigroup_eq_top_of_mul_mem_imp {S : Type*} [Semigroup S] (U : Subsemigroup S)
    (hIdeal : ∀ ⦃x y : S⦄, x * y ∈ U → x ∈ U ∧ y ∈ U) {A : Set S}
    (hA : Subsemigroup.closure A = ⊤) :
    Subsemigroup.closure {u : U | (u : S) ∈ A} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hxU⟩ _
  have hxA : x ∈ Subsemigroup.closure A := by rw [hA]; trivial
  exact Subsemigroup.closure_induction
    (p := fun z _ ↦ ∀ hzU : z ∈ U, (⟨z, hzU⟩ : U) ∈ Subsemigroup.closure {u : U | (u : S) ∈ A})
    (fun a ha haU ↦ Subsemigroup.subset_closure ha)
    (fun _ _ _ _ ihy ihz hyzU ↦
      let ⟨hyU, hzU⟩ := hIdeal hyzU
      mul_mem (ihy hyU) (ihz hzU))
    hxA hxU

/-- Layer-invariant lower bound on rank: if $f : S \to \iota$ satisfies $f(x) = f(a)$ whenever
$x \in K$ factors as $x = a v$ in $S^1$, then any finite set $I$ of values attained on $K$ satisfies
$|I| \le \mathrm{rank}(S)$. -/
theorem card_le_rank_of_invariant_on_layer {S ι : Type*} [Semigroup S] [FG S] {K : Set S}
    {f : S → ι}
    (hinv : ∀ x ∈ K, ∀ a : S, ∀ v : WithOne S, (x : WithOne S) = (a : WithOne S) * v → f x = f a)
    {I : Finset ι} (hI : ∀ i ∈ I, ∃ x ∈ K, f x = i) : I.card ≤ rank S := by
  classical
  refine le_rank_iff.mpr fun A hA ↦ ?_
  have hsub : I ⊆ A.image f := fun i hi ↦ by
    obtain ⟨x, hxK, rfl⟩ := hI i hi
    have hxA : x ∈ Subsemigroup.closure (A : Set S) := by rw [hA]; trivial
    obtain ⟨a, haA, v, hv⟩ := exists_first_factor_of_mem_closure hxA
    exact Finset.mem_image.mpr ⟨a, haA, (hinv x hxK a v hv).symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Unit-subsemigroup and layer-orbit lower bound on rank: if $S$ is finitely generated,
$U \le S$ is a subsemigroup whose complement $S \setminus U$ is a two-sided ideal
($x y \in U \implies x \in U \land y \in U$, which automatically makes $U$ finitely generated),
$K \subseteq S \setminus U$, and $f : S \to \iota$ satisfies $f(x) = f(a)$ whenever $x \in K$
factors in $S^1$ as $x = u a v$ with $a \notin U$ and $u \in U \cup \{1\}$, then any finite set $I$
of values attained by $f$ on $K$ satisfies $\mathrm{rank}(U) + |I| \le \mathrm{rank}(S)$. -/
theorem rank_add_card_le_rank_of_unit_subsemigroup {S ι : Type*} [Semigroup S] [FG S]
    (U : Subsemigroup S) (hIdeal : ∀ ⦃x y : S⦄, x * y ∈ U → x ∈ U ∧ y ∈ U) {K : Set S}
    (hKU : ∀ x ∈ K, x ∉ U) {f : S → ι}
    (hinv : ∀ x ∈ K, ∀ a : S, a ∉ U → ∀ u v : WithOne S,
      (∀ s : S, u = (s : WithOne S) → s ∈ U) →
      (x : WithOne S) = u * (a : WithOne S) * v → f x = f a)
    {I : Finset ι} (hI : ∀ i ∈ I, ∃ x ∈ K, f x = i) :
    rank U + I.card ≤ rank S := by
  classical
  refine le_rank_iff.mpr fun A hA ↦ ?_
  let g : {a // a ∈ A.filter (· ∈ U)} → U := fun a ↦ ⟨a.val, (Finset.mem_filter.mp a.property).2⟩
  let B : Finset U := (A.filter (· ∈ U)).attach.image g
  have hBset : (B : Set U) = {u : U | (u : S) ∈ (A : Set S)} := by
    ext ⟨u, huU⟩
    simp only [B, g, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Set.mem_ofPred_eq, Subtype.exists, Finset.mem_filter, Subtype.mk.injEq]
    exact ⟨fun ⟨_, ⟨haA, _⟩, rfl⟩ ↦ haA, fun huA ↦ ⟨u, ⟨huA, huU⟩, rfl⟩⟩
  have hBtop : Subsemigroup.closure (B : Set U) = ⊤ := by
    rw [hBset]
    exact closure_subsemigroup_eq_top_of_mul_mem_imp U hIdeal hA
  have hleU : rank U ≤ (A.filter (· ∈ U)).card :=
    (rank_le hBtop).trans (Finset.card_image_le.trans_eq (A.filter (· ∈ U)).card_attach)
  have hsubI : I ⊆ (A.filter (· ∉ U)).image f := fun i hi ↦ by
    obtain ⟨x, hxK, rfl⟩ := hI i hi
    have hxA : x ∈ Subsemigroup.closure (A : Set S) := by rw [hA]; trivial
    obtain ⟨a, ⟨haA, haU⟩, u, v, hu, hx_eq⟩ :=
      exists_first_nonMem_factor_of_mem_closure (U := (U : Set S))
        (fun _ _ hx hy ↦ U.mul_mem hx hy) hxA (hKU x hxK)
    exact Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp haA, haU⟩,
        (hinv x hxK a haU u v hu hx_eq).symm⟩
  have hleI : I.card ≤ (A.filter (· ∉ U)).card :=
    (Finset.card_le_card hsubI).trans Finset.card_image_le
  calc rank U + I.card
      ≤ (A.filter (· ∈ U)).card + (A.filter (· ∉ U)).card := Nat.add_le_add hleU hleI
    _ = A.card := A.card_filter_add_card_filter_not (· ∈ U)

/-- Green's $\mathcal{R}^*$-class lower bound on rank: if $R$ is a finite set of pairwise
non-$\mathcal{R}^*$-equivalent elements whose $\mathcal{R}^*$-class is preserved by passing to any
leftmost factor in $S^1$, then $|R| \le \mathrm{rank}(S)$. -/
theorem card_greenRStar_le_rank {S : Type*} [Semigroup S] [FG S] {R : Finset S}
    (hpair : (R : Set S).Pairwise fun a b ↦ ¬ GreenRStar a b)
    (hinv : ∀ c ∈ R, ∀ a : S, ∀ v : WithOne S,
      (c : WithOne S) = (a : WithOne S) * v → GreenRStar c a) :
    R.card ≤ rank S := by
  classical
  let s : Setoid S := ⟨GreenRStar, greenRStar_equivalence⟩
  let q : S → Quotient s := @Quotient.mk S s
  have hinj : Set.InjOn q (R : Set S) := fun a ha b hb hab ↦ by
    by_contra hne
    exact hpair ha hb hne (@Quotient.exact S s a b hab)
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_rank_of_invariant_on_layer (K := (R : Set S)) (f := q)
    (fun c hc a v hv ↦ @Quotient.sound S s c a (hinv c hc a v hv))
    (fun i hi ↦ ?_)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨c, hc, rfl⟩

/-- If $I = \{x \in M \mid x \neq 1\}$ is a finitely generated subsemigroup of a monoid $M$, then
$M$ is finitely generated as a semigroup. -/
theorem fg_monoid_of_fg_nonOne {M : Type*} [Monoid M] (I : Subsemigroup M)
    (hI : (I : Set M) = {x : M | x ≠ 1}) [FG I] : FG M := by
  classical
  have hmemI : ∀ {x : M}, x ∈ I ↔ x ≠ 1 := fun {x} ↦ by
    change x ∈ (I : Set M) ↔ x ≠ 1
    rw [hI, Set.mem_ofPred_eq]
  obtain ⟨B, _, hB⟩ := rank_spec I
  refine ⟨⟨insert 1 (B.image Subtype.val), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  by_cases hx : x = 1
  · subst hx
    exact Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self 1 _))
  · have hxB : (⟨x, hmemI.mpr hx⟩ : I) ∈ Subsemigroup.closure (B : Set I) := by rw [hB]; trivial
    have hxMap := mem_closure_image (MulMemClass.subtype I) hxB
    refine Subsemigroup.closure_mono ?_ hxMap
    rintro _ ⟨b, hb, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))

/-- If $I = \{x \in M \mid x \neq 1\}$ is a finitely generated subsemigroup of a monoid $M$ (i.e.
$M$ has trivial group of units), then $\mathrm{rank}(M) = \mathrm{rank}(I) + 1$. -/
theorem rank_monoid_eq_rank_nonOne_add_one {M : Type*} [Monoid M] (I : Subsemigroup M)
    (hI : (I : Set M) = {x : M | x ≠ 1}) [FG I] : rank M = rank I + 1 := by
  classical
  have : FG M := fg_monoid_of_fg_nonOne I hI
  have hmemI : ∀ {x : M}, x ∈ I ↔ x ≠ 1 := fun {x} ↦ by
    change x ∈ (I : Set M) ↔ x ≠ 1
    rw [hI, Set.mem_ofPred_eq]
  refine le_antisymm ?_ (le_rank_iff.mpr fun A hA ↦ ?_)
  · obtain ⟨B, hBcard, hB⟩ := rank_spec I
    let A : Finset M := insert 1 (B.image Subtype.val)
    have h1not : (1 : M) ∉ B.image Subtype.val := fun h1 ↦ by
      obtain ⟨b, _, hb1⟩ := Finset.mem_image.mp h1
      exact hmemI.mp b.property hb1
    have hAtop : Subsemigroup.closure (A : Set M) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      by_cases hx : x = 1
      · exact hx ▸ Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self 1 _))
      · have hxB : (⟨x, hmemI.mpr hx⟩ : I) ∈ Subsemigroup.closure (B : Set I) := by
          rw [hB]; trivial
        have hxMap := mem_closure_image (MulMemClass.subtype I) hxB
        refine Subsemigroup.closure_mono ?_ hxMap
        rintro _ ⟨b, hb, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))
    calc rank M ≤ A.card := rank_le hAtop
      _ = (B.image Subtype.val).card + 1 := Finset.card_insert_of_notMem h1not
      _ = B.card + 1 := by rw [Finset.card_image_of_injective _ Subtype.coe_injective]
      _ = rank I + 1 := by rw [hBcard]
  · have h1A : (1 : M) ∈ A := by
      by_contra h1not
      have hle : Subsemigroup.closure (A : Set M) ≤ I :=
        Subsemigroup.closure_le.mpr fun a ha ↦ hmemI.mpr fun ha1 ↦ h1not (ha1 ▸ ha)
      have h1I : (1 : M) ∈ I := hle (by rw [hA]; trivial)
      exact hmemI.mp h1I rfl
    have hsplit : ∀ z ∈ Subsemigroup.closure (A : Set M),
        z = 1 ∨ z ∈ Subsemigroup.closure ((A.erase 1 : Finset M) : Set M) := fun z hz ↦
      Subsemigroup.closure_induction
        (fun a ha ↦ by
          by_cases ha1 : a = 1
          · exact Or.inl ha1
          · exact Or.inr (Subsemigroup.subset_closure
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha1, ha⟩))))
        (fun y w _ _ ihy ihw ↦ by
          rcases ihy with rfl | hy <;> rcases ihw with rfl | hw
          · exact Or.inl (mul_one 1)
          · exact Or.inr (by rwa [one_mul])
          · exact Or.inr (by rwa [mul_one])
          · exact Or.inr (mul_mem hy hw))
        hz
    have hsubI : Subsemigroup.closure ((A.erase 1 : Finset M) : Set M) ≤ I :=
      Subsemigroup.closure_le.mpr fun a ha ↦
        hmemI.mpr (Finset.ne_of_mem_erase (Finset.mem_coe.mp ha))
    let f : {a // a ∈ A.erase 1} → I :=
      fun a ↦ ⟨a.val, hmemI.mpr (Finset.ne_of_mem_erase a.property)⟩
    let B : Finset I := (A.erase 1).attach.image f
    have hBtop : Subsemigroup.closure (B : Set I) = ⊤ := eq_top_iff.mpr fun ⟨w, hwI⟩ _ ↦ by
      have hwA : w ∈ Subsemigroup.closure (A : Set M) := by rw [hA]; trivial
      have hwErase : w ∈ Subsemigroup.closure ((A.erase 1 : Finset M) : Set M) :=
        (hsplit w hwA).resolve_left (hmemI.mp hwI)
      exact Subsemigroup.closure_induction
        (p := fun z hz ↦ (⟨z, hsubI hz⟩ : I) ∈ Subsemigroup.closure (B : Set I))
        (fun a ha ↦ Subsemigroup.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨a, Finset.mem_coe.mp ha⟩, Finset.mem_attach _ _, rfl⟩)))
        (fun _ _ _ _ hy hz ↦ mul_mem hy hz)
        hwErase
    have hleB : rank I ≤ (A.erase 1).card :=
      (rank_le hBtop).trans (Finset.card_image_le.trans_eq (A.erase 1).card_attach)
    calc rank I + 1 ≤ (A.erase 1).card + 1 := Nat.add_le_add_right hleB 1
      _ = A.card := Finset.card_erase_add_one h1A

/-! ### 5. Exact Rank Benchmarks on Finite Left-Zero Bands and Unitizations -/

/-- The rank of any finite left-zero semigroup $S$ ($x y = x$) equals `Fintype.card S`. -/
theorem rank_eq_card_of_mul_eq_left {S : Type*} [Semigroup S] [Fintype S]
    (hS : ∀ x y : S, x * y = x) : rank S = Fintype.card S := by
  refine le_antisymm ?_ ?_
  · have hle := rank_le (A := (Finset.univ : Finset S))
      (by rw [Finset.coe_univ, Subsemigroup.closure_univ])
    rwa [Finset.card_univ] at hle
  · have hge := card_le_rank_of_invariant_on_layer (K := Set.univ) (f := id)
      (I := (Finset.univ : Finset S))
      (fun x _ a v hv ↦ by
        cases v with
        | one => exact WithOne.coe_inj.mp ((mul_one (a : WithOne S)) ▸ hv)
        | coe b =>
          rw [← WithOne.coe_mul, hS a b] at hv
          exact WithOne.coe_inj.mp hv)
      (fun x _ ↦ ⟨x, trivial, rfl⟩)
    rwa [Finset.card_univ] at hge

/-- For any finite left-zero semigroup $S$ ($x y = x$), the unitized monoid `WithOne S` has rank
`Fintype.card S + 1`. -/
theorem rank_withOne_eq_card_add_one_of_mul_eq_left {S : Type*} [Semigroup S] [Fintype S]
    (hS : ∀ x y : S, x * y = x) : rank (WithOne S) = Fintype.card S + 1 := by
  let I : Subsemigroup (WithOne S) :=
    { carrier := {x | x ≠ 1}
      mul_mem' := fun {x y} hx hy ↦ by
        cases x with
        | one => exact False.elim (hx rfl)
        | coe a =>
          cases y with
          | one => exact False.elim (hy rfl)
          | coe b =>
            rw [← WithOne.coe_mul]
            exact WithOne.coe_ne_one }
  let e : S ≃* I :=
    { toFun := fun a ↦ ⟨(a : WithOne S), WithOne.coe_ne_one⟩
      invFun := fun ⟨x, hx⟩ ↦
        WithOne.recOneCoe (motive := fun u ↦ u ≠ 1 → S) (fun h ↦ False.elim (h rfl))
          (fun a _ ↦ a) x hx
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨x, hx⟩
        cases x with
        | one => exact False.elim (hx rfl)
        | coe _ => rfl
      map_mul' := fun a b ↦ Subtype.ext (WithOne.coe_mul a b).symm }
  have : FG I := FG.of_surjective e.toMulHom e.surjective
  rw [rank_monoid_eq_rank_nonOne_add_one I rfl, ← rank_congr e, rank_eq_card_of_mul_eq_left hS]

private structure FinLeftZeroBand (n : ℕ) where
  val : Fin n
  deriving DecidableEq

private instance (n : ℕ) : Semigroup (FinLeftZeroBand n) where
  mul x _ := x
  mul_assoc _ _ _ := rfl

private instance (n : ℕ) : Fintype (FinLeftZeroBand n) :=
  Fintype.ofEquiv (Fin n)
    ⟨FinLeftZeroBand.mk, FinLeftZeroBand.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private theorem rank_finLeftZeroBand_three :
    Nontrivial (FinLeftZeroBand 3) ∧ rank (FinLeftZeroBand 3) = 3 ∧
      rank (WithOne (FinLeftZeroBand 3)) = 4 := by
  have hcard : Fintype.card (FinLeftZeroBand 3) = 3 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (⟨FinLeftZeroBand.val, FinLeftZeroBand.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ :
        FinLeftZeroBand 3 ≃ Fin 3)
  refine ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, ?_, ?_⟩
  · rw [rank_eq_card_of_mul_eq_left (fun _ _ ↦ rfl), hcard]
  · rw [rank_withOne_eq_card_add_one_of_mul_eq_left (fun _ _ ↦ rfl), hcard]

private theorem unit_subsemigroup_bound_finLeftZeroBand_three :
    ∃ (U : Subsemigroup (WithOne (FinLeftZeroBand 3)))
      (I : Finset (WithOne (FinLeftZeroBand 3))),
      rank U = 1 ∧ I.card = 3 ∧
        rank U + I.card = rank (WithOne (FinLeftZeroBand 3)) := by
  have : Finite (WithOne (FinLeftZeroBand 3)) :=
    Finite.of_equiv (Option (FinLeftZeroBand 3))
      { toFun := fun o ↦ o.elim 1 WithOne.coe
        invFun := WithOne.recOneCoe none some
        left_inv := fun o ↦ by cases o <;> rfl
        right_inv := fun x ↦ by cases x <;> rfl }
  let U : Subsemigroup (WithOne (FinLeftZeroBand 3)) :=
    { carrier := {1}
      mul_mem' := by rintro _ _ rfl rfl; exact mul_one 1 }
  have hIdeal : ∀ ⦃x y : WithOne (FinLeftZeroBand 3)⦄, x * y ∈ U → x ∈ U ∧ y ∈ U := by
    intro x y hxy
    cases x with
    | one =>
      rw [one_mul] at hxy
      exact ⟨rfl, hxy⟩
    | coe a =>
      cases y with
      | one =>
        rw [mul_one] at hxy
        exact False.elim (WithOne.coe_ne_one hxy)
      | coe b =>
        rw [← WithOne.coe_mul] at hxy
        exact False.elim (WithOne.coe_ne_one hxy)
  have : Unique U := ⟨⟨⟨1, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  let I : Finset (WithOne (FinLeftZeroBand 3)) :=
    (Finset.univ : Finset (FinLeftZeroBand 3)).map ⟨WithOne.coe, WithOne.coe_injective⟩
  have hIcard : I.card = 3 := by
    rw [Finset.card_map, Finset.card_univ]
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (⟨FinLeftZeroBand.val, FinLeftZeroBand.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ :
        FinLeftZeroBand 3 ≃ Fin 3)
  have hle : rank U + I.card ≤ rank (WithOne (FinLeftZeroBand 3)) :=
    rank_add_card_le_rank_of_unit_subsemigroup U hIdeal
      (K := {x | x ≠ 1}) (fun _ hx hxU ↦ hx hxU) (f := id)
      (fun x _ a haU u v hu hxv ↦ by
        cases a with
        | one => exact False.elim (haU rfl)
        | coe a₀ =>
          have hua : u * (WithOne.coe (WithOne.coe a₀) :
              WithOne (WithOne (FinLeftZeroBand 3))) =
              WithOne.coe (WithOne.coe a₀) := by
            cases u with
            | one => exact one_mul _
            | coe s =>
              have hs1 : s = 1 := hu s rfl
              subst hs1
              rw [← WithOne.coe_mul, one_mul]
          change WithOne.coe x = u * WithOne.coe (WithOne.coe a₀) * v at hxv
          rw [hua] at hxv
          cases v with
          | one =>
            rw [mul_one] at hxv
            exact WithOne.coe_inj.mp hxv
          | coe t =>
            rw [← WithOne.coe_mul] at hxv
            cases t with
            | one =>
              rw [mul_one] at hxv
              exact WithOne.coe_inj.mp hxv
            | coe b₀ =>
              rw [← WithOne.coe_mul] at hxv
              exact WithOne.coe_inj.mp hxv)
      (fun i hi ↦ by
        obtain ⟨a₀, _, rfl⟩ := Finset.mem_map.mp hi
        exact ⟨WithOne.coe a₀, WithOne.coe_ne_one, rfl⟩)
  refine ⟨U, I, rank_unique U, hIcard, le_antisymm hle ?_⟩
  rw [rank_unique U, hIcard, rank_finLeftZeroBand_three.2.2]

end PaperLib.Semigroup
