module

public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.Compactification.StoneCech

import PaperLib.SetTheory.Descriptive.CantorEngelking
import PaperLib.Topology.Connected.UltrafilterTree
import PaperLib.Topology.Metrizable.TychonoffCube

/-!
# Parovichenko's Remainder Theorem and Continuous Images of $\beta\mathbb{N} \setminus \mathbb{N}$

This module formalizes **Parovichenko's 1963 theorem** under standard Lean axioms (without the
Continuum Hypothesis): every nonempty compact Hausdorff space of topological weight at most
$\aleph_1$ is a continuous image of the Stone--Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$
and is homeomorphic to the remainder of a Hausdorff compactification of the discrete natural numbers
$\mathbb{N}$.

The proof proceeds in four self-contained stages over `Mathlib` and `PaperLib`:

1. **Topological and cardinal properties of $\beta\mathbb{N} \setminus \mathbb{N}$**:
   `TopologicalSpace.NatStoneCechRemainder` is compact, Hausdorff, nonempty, and has cardinality at
   most $2^{\mathfrak{c}}$; every infinite subset of $\mathbb{N}$ has closure meeting
   $\beta\mathbb{N} \setminus \mathbb{N}$.
2. **Coordinatewise Hausdorff--Parovichenko surjection onto closed subsets of $I \to
   \mathrm{Bool}$**:
   for any index type $I$ of cardinality at most $\aleph_1$ and every nonempty closed subset
   $Z \subseteq (I \to \mathrm{Bool})$, a transfinite $\omega_1$-recursion with countable
   diagonalization constructs a family $S : \omega_1 \to \mathcal{P}(\mathbb{N})$ whose clopen
   extensions in $\beta\mathbb{N}$ yield a continuous surjection
   $\beta\mathbb{N} \setminus \mathbb{N} \twoheadrightarrow Z$.
3. **Parovichenko's weight-$\le \aleph_1$ surjection and remainder theorem**:
   combining Tychonoff's closed embedding into $I \to [0, 1]$ with the binary surjection
   $(\mathbb{N} \to \mathrm{Bool}) \twoheadrightarrow [0, 1]$ yields a continuous surjection
   $\beta\mathbb{N} \setminus \mathbb{N} \twoheadrightarrow X$ for every nonempty compact Hausdorff
   space $X$ with $w(X) \le \aleph_1$. Attaching $X$ to $\mathbb{N}$ via the coinduced quotient
   of $\beta\mathbb{N}$ (the Chandrasekhara Rao / Aull--Thron construction) yields a separable
   Hausdorff compactification of $\mathbb{N}$ with remainder homeomorphic to $X$, and hence a
   separable compact Hausdorff space $Y$ of cardinality $|X|$ when $X$ is infinite.
4. **Positive witnesses and cardinal sharpness**:
   `unitInterval`, `ℕ → Bool`, and `((Cardinal.aleph 1).ord.ToType → Bool)` are realized as
   remainders of $\mathbb{N}$, whereas `Set (ℕ → Bool) → Bool` (of cardinality
   $2^{2^{\mathfrak{c}}}$ and weight $> \aleph_1$) and `Set (Set (ℕ → Bool)) → Bool` are neither
   continuous images of $\beta\mathbb{N} \setminus \mathbb{N}$ nor remainders of any Hausdorff
   compactification of $\mathbb{N}$.

## Main declarations

- `TopologicalSpace.NatStoneCechRemainder`,
  `TopologicalSpace.isClopen_singleton_stoneCechUnit_nat`,
  `TopologicalSpace.isOpen_range_stoneCechUnit_nat`,
  `TopologicalSpace.isClosed_compactificationRemainder_stoneCechUnit_nat`,
  `TopologicalSpace.isCompact_compactificationRemainder_stoneCechUnit_nat`,
  `TopologicalSpace.instCompactSpaceNatStoneCechRemainder`,
  `TopologicalSpace.nonempty_inter_closure_stoneCechUnit_remainder_of_infinite`,
  `TopologicalSpace.instNonemptyNatStoneCechRemainder`,
  `TopologicalSpace.cardinalMk_stoneCech_nat_le`,
  `TopologicalSpace.cardinalMk_natStoneCechRemainder_le`: compactness, Hausdorffness,
  nonemptiness, infinite-closure accumulation, and cardinality bound for
  $\beta\mathbb{N} \setminus \mathbb{N}$.
- `TopologicalSpace.exists_continuous_map_range_eq_of_isClosed_pi_bool`,
  `TopologicalSpace.exists_continuous_surjective_natStoneCechRemainder_of_isClosed_pi_bool`:
  continuous surjections from $\beta\mathbb{N} \setminus \mathbb{N}$ onto nonempty closed subsets of
  Cantor cubes $I \to \mathrm{Bool}$ with $|I| \le \aleph_1$.
- `TopologicalSpace.exists_continuous_surjective_natStoneCechRemainder`: continuous surjection from
  $\beta\mathbb{N} \setminus \mathbb{N}$ onto every nonempty compact Hausdorff space of weight
  $\le \aleph_1$.
- `TopologicalSpace.exists_nat_compactification_remainder_homeomorph`,
  `TopologicalSpace.parovichenko_remainder_nat`,
  `TopologicalSpace.exists_separable_compact_t2_cardinalMk_eq_of_weight_le_aleph1`:
  quotient compactification of $\mathbb{N}$ realizing any continuous compact Hausdorff image of
  $\beta\mathbb{N} \setminus \mathbb{N}$, Parovichenko's remainder theorem, and the separable
  compact Hausdorff cardinality theorem.
- `TopologicalSpace.parovichenko_remainder_nat_unitInterval`,
  `TopologicalSpace.parovichenko_remainder_nat_cantorSpace`,
  `TopologicalSpace.parovichenko_remainder_nat_cantorCube`,
  `TopologicalSpace.cardinalMk_le_two_power_continuum_of_surjective_natStoneCechRemainder`,
  `TopologicalSpace.cardinalMk_remainder_nat_le`,
  `TopologicalSpace.not_exists_surjective_natStoneCechRemainder_set_cantor`,
  `TopologicalSpace.not_exists_nat_compactification_remainder_set_cantor`,
  `TopologicalSpace.aleph_one_lt_topologicalWeight_set_cantor`,
  `TopologicalSpace.not_exists_nat_compactification_remainder_powerset_cantor`: positive and
  cardinal-sharpness witnesses.

## References

* István Juhász, Jan van Mill, Lajos Soukup, *Condensations with extra properties*,
  arXiv:2511.13850 (2025) (source licensed under CC0 1.0).
-/

namespace TopologicalSpace

open Cardinal Filter Function Set Topology

universe u

/-! ### 1. The Stone--Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$ -/

section NatStoneCechRemainderSection

@[expose] public section

/-- The Stone--Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$ of the discrete natural
numbers, realized as the subtype of `compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)`.
-/
abbrev NatStoneCechRemainder : Type :=
  ↥(compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ))

end

public section

/-- Every singleton `{stoneCechUnit n}` in `StoneCech ℕ` is clopen. -/
theorem isClopen_singleton_stoneCechUnit_nat (n : ℕ) :
    IsClopen ({stoneCechUnit n} : Set (StoneCech ℕ)) := by
  have hcl :
      stoneCechClopen (isClopen_discrete ({n} : Set ℕ)) = {stoneCechUnit n} := by
    rw [stoneCechClopen_eq_closure_image, Set.image_singleton, isClosed_singleton.closure_eq]
  rw [← hcl]
  exact isClopen_stoneCechClopen (isClopen_discrete ({n} : Set ℕ))

/-- The embedded image `Set.range (stoneCechUnit : ℕ → StoneCech ℕ)` is open in `StoneCech ℕ`. -/
theorem isOpen_range_stoneCechUnit_nat :
    IsOpen (Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) := by
  rw [← Set.iUnion_singleton_eq_range]
  exact isOpen_iUnion fun n ↦ (isClopen_singleton_stoneCechUnit_nat n).isOpen

/-- The Stone--Čech remainder `compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)` is
closed in `StoneCech ℕ`. -/
theorem isClosed_compactificationRemainder_stoneCechUnit_nat :
    IsClosed (compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)) := by
  rw [IsHausdorffCompactification.isClosed_remainder_iff_isOpen_range]
  exact isOpen_range_stoneCechUnit_nat

/-- The Stone--Čech remainder `compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)` is
compact in `StoneCech ℕ`. -/
theorem isCompact_compactificationRemainder_stoneCechUnit_nat :
    IsCompact (compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)) :=
  isClosed_compactificationRemainder_stoneCechUnit_nat.isCompact

/-- Compactness of `NatStoneCechRemainder`. -/
instance instCompactSpaceNatStoneCechRemainder : CompactSpace NatStoneCechRemainder :=
  isCompact_iff_compactSpace.mp isCompact_compactificationRemainder_stoneCechUnit_nat

/-- The closure in `StoneCech ℕ` of the image of any infinite subset `K ⊆ ℕ` meets the
remainder `compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)`. -/
theorem nonempty_inter_closure_stoneCechUnit_remainder_of_infinite {K : Set ℕ} (hK : K.Infinite) :
    (closure (stoneCechUnit '' K) ∩
      compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
    compactificationRemainder_def, Set.disjoint_compl_right_iff_subset] at hemp
  have hcov : closure (stoneCechUnit '' K) ⊆ ⋃ n : ℕ, ({stoneCechUnit n} : Set (StoneCech ℕ)) := by
    simpa [Set.iUnion_singleton_eq_range] using hemp
  obtain ⟨t, ht⟩ := isClosed_closure.isCompact.elim_finite_subcover
    (fun n : ℕ ↦ ({stoneCechUnit n} : Set (StoneCech ℕ)))
    (fun n ↦ (isClopen_singleton_stoneCechUnit_nat n).isOpen) hcov
  have hKt : K ⊆ (t : Set ℕ) := fun n hnK ↦ by
    have hmem : stoneCechUnit n ∈ ⋃ m ∈ t, ({stoneCechUnit m} : Set (StoneCech ℕ)) :=
      ht (subset_closure ⟨n, hnK, rfl⟩)
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hmem
    rcases hmem with ⟨m, hm, heq⟩
    rwa [isEmbedding_stoneCechUnit.injective heq]
  exact hK (t.finite_toSet.subset hKt)

/-- Nonemptiness of `NatStoneCechRemainder`. -/
instance instNonemptyNatStoneCechRemainder : Nonempty NatStoneCechRemainder := by
  obtain ⟨x, -, hx_rem⟩ := nonempty_inter_closure_stoneCechUnit_remainder_of_infinite
    (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  exact ⟨⟨x, hx_rem⟩⟩

/-- Cardinality upper bound `#(StoneCech ℕ) ≤ 2 ^ 𝔠`. -/
theorem cardinalMk_stoneCech_nat_le :
    #(StoneCech ℕ) ≤ (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) := by
  have h := (isHausdorffCompactification_stoneCechUnit (X := ℕ)).cardinalMk_le
  simpa [Cardinal.mk_nat, Cardinal.two_power_aleph0] using h

/-- Cardinality upper bound `#NatStoneCechRemainder ≤ 2 ^ 𝔠`. -/
theorem cardinalMk_natStoneCechRemainder_le :
    #NatStoneCechRemainder ≤ (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) :=
  (Cardinal.mk_le_of_injective Subtype.val_injective).trans cardinalMk_stoneCech_nat_le

end

end NatStoneCechRemainderSection

/-! ### 2. Coordinatewise Hausdorff--Parovichenko surjection onto closed subsets of `I → Bool` -/

section CantorCubeSurjection

private def boolSide (A : Set ℕ) (b : Bool) : Set ℕ :=
  cond b A Aᶜ

@[simp]
private lemma boolSide_true (A : Set ℕ) : boolSide A true = A := rfl

@[simp]
private lemma boolSide_false (A : Set ℕ) : boolSide A false = Aᶜ := rfl

private lemma stoneCechClopen_compl {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsClopen K) :
    stoneCechClopen hK.compl = (stoneCechClopen hK)ᶜ := by
  refine Subset.antisymm ?_ ?_
  · exact (disjoint_stoneCechClopen hK.compl hK disjoint_compl_left).subset_compl_right
  · intro x hx
    have huniv : stoneCechClopen (hK.union hK.compl) = Set.univ := by
      rw [stoneCechClopen_eq_closure_image, Set.union_compl_self, Set.image_univ]
      exact denseRange_stoneCechUnit.closure_range
    have hmem : x ∈ stoneCechClopen hK ∪ stoneCechClopen hK.compl := by
      rw [← stoneCechClopen_union, huniv]
      trivial
    exact hmem.resolve_left hx

private lemma stoneCechClopen_boolSide {A : Set ℕ} (b : Bool) :
    stoneCechClopen (isClopen_discrete (boolSide A b)) =
      cond b (stoneCechClopen (isClopen_discrete A))
        (stoneCechClopen (isClopen_discrete A))ᶜ := by
  cases b
  · simpa [boolSide] using stoneCechClopen_compl (isClopen_discrete A)
  · rfl

private lemma stoneCechClopen_eq_of_eq {T : Type*} [TopologicalSpace T] {K₁ K₂ : Set T}
    (hK₁ : IsClopen K₁) (hK₂ : IsClopen K₂) (h : K₁ = K₂) :
    stoneCechClopen hK₁ = stoneCechClopen hK₂ := by
  subst h
  rfl

private lemma stoneCechClopen_iInter_finset {ι : Type*} (F : Finset ι) (T : ι → Set ℕ) :
    stoneCechClopen (isClopen_discrete (⋂ i : F, T i.val)) =
      ⋂ i : F, stoneCechClopen (isClopen_discrete (T i.val)) := by
  classical
  have hgen : ∀ (G : Finset ι),
      stoneCechClopen (isClopen_discrete (⋂ i ∈ G, T i)) =
        ⋂ i ∈ G, stoneCechClopen (isClopen_discrete (T i)) := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      have hemp : (⋂ i ∈ (∅ : Finset ι), T i) = Set.univ := by simp
      rw [stoneCechClopen_eq_of_eq _ (isClopen_discrete Set.univ) hemp,
        stoneCechClopen_eq_closure_image, Set.image_univ, denseRange_stoneCechUnit.closure_range]
      simp
    | @insert a s has ih =>
      have hins : (⋂ i ∈ insert a s, T i) = T a ∩ ⋂ i ∈ s, T i := by
        simp [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
      have hstep : stoneCechClopen (isClopen_discrete (⋂ i ∈ insert a s, T i)) =
          stoneCechClopen (isClopen_discrete (T a)) ∩
            stoneCechClopen (isClopen_discrete (⋂ i ∈ s, T i)) :=
        (stoneCechClopen_eq_of_eq (isClopen_discrete (⋂ i ∈ insert a s, T i))
          ((isClopen_discrete (T a)).inter (isClopen_discrete (⋂ i ∈ s, T i))) hins).trans
          (stoneCechClopen_inter (isClopen_discrete (T a)) (isClopen_discrete (⋂ i ∈ s, T i)))
      rw [hstep, ih]
      simp [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
  have h1 : (⋂ i : F, T i.val) = ⋂ i ∈ F, T i := by ext x; simp
  have h2 : (⋂ i : F, stoneCechClopen (isClopen_discrete (T i.val))) =
      ⋂ i ∈ F, stoneCechClopen (isClopen_discrete (T i)) := by ext x; simp
  rw [stoneCechClopen_eq_of_eq _ (isClopen_discrete (⋂ i ∈ F, T i)) h1, h2]
  exact hgen F

private abbrev OmegaOne : Type := (Cardinal.aleph.{0} 1).ord.ToType

private lemma countable_Iio_omegaOne (α : OmegaOne) : Countable (Set.Iio α) := by
  let o : Ordinal.{0} := (Ordinal.ToType.mk.symm α).val
  have ho : o < Ordinal.omega 1 := by
    simpa [Cardinal.ord_aleph] using (Ordinal.ToType.mk.symm α).property
  have hcnt : (Set.Iio o).Countable := Cardinal.countable_Iio_of_lt_omega_one ho
  have : Countable (Set.Iio o) := hcnt.to_subtype
  let f : Set.Iio α → Set.Iio o := fun β ↦
    ⟨(Ordinal.ToType.mk.symm β.val).val, Ordinal.ToType.mk.symm.lt_iff_lt.mpr β.property⟩
  have hf : Function.Injective f := fun β₁ β₂ h ↦ by
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    have hval : (Ordinal.ToType.mk.symm β₁.val).val = (Ordinal.ToType.mk.symm β₂.val).val :=
      congrArg (fun x : Set.Iio o ↦ x.val) h
    exact Subtype.ext hval
  exact Function.Injective.countable hf

private abbrev StageCode (α : OmegaOne) : Type :=
  Σ F : Finset (Set.Iio α), (F → Bool)

private def InvPrev (Z : Set (OmegaOne → Bool)) (α : OmegaOne)
    (prev : ∀ β : OmegaOne, β < α → Set ℕ) : Prop :=
  ∀ (F : Finset (Set.Iio α)) (σ : F → Bool),
    (⋂ p : F, boolSide (prev p.val.val p.val.property) (σ p)).Infinite ↔
      ∃ z ∈ Z, ∀ p : F, z p.val.val = σ p

private def InvIic (Z : Set (OmegaOne → Bool)) (α : OmegaOne)
    (prev : ∀ β : OmegaOne, β < α → Set ℕ) (A : Set ℕ) : Prop :=
  ∀ (c : StageCode α) (b : Bool),
    ((⋂ p : c.1, boolSide (prev p.val.val p.val.property) (c.2 p)) ∩ boolSide A b).Infinite ↔
      ∃ z ∈ Z, (∀ p : c.1, z p.val.val = c.2 p) ∧ z α = b

private def stageCyl {α : OmegaOne} (prev : ∀ β : OmegaOne, β < α → Set ℕ)
    (c : StageCode α) : Set ℕ :=
  ⋂ p : c.1, boolSide (prev p.val.val p.val.property) (c.2 p)

private def CanTrue (Z : Set (OmegaOne → Bool)) (α : OmegaOne)
    (c : StageCode α) : Prop :=
  ∃ z ∈ Z, (∀ p : c.1, z p.val.val = c.2 p) ∧ z α = true

private def CanFalse (Z : Set (OmegaOne → Bool)) (α : OmegaOne)
    (c : StageCode α) : Prop :=
  ∃ z ∈ Z, (∀ p : c.1, z p.val.val = c.2 p) ∧ z α = false

private lemma finite_inter_stageCyl_of_inL_inR {Z : Set (OmegaOne → Bool)} {α : OmegaOne}
    {prev : ∀ β : OmegaOne, β < α → Set ℕ} (hinv : InvPrev Z α prev)
    {c₁ c₂ : StageCode α} (hc₁ : CanTrue Z α c₁ ∧ ¬ CanFalse Z α c₁)
    (hc₂ : CanFalse Z α c₂ ∧ ¬ CanTrue Z α c₂) :
    (stageCyl prev c₁ ∩ stageCyl prev c₂).Finite := by
  classical
  by_cases hcompat : ∃ (p₁ : c₁.1) (p₂ : c₂.1), p₁.val = p₂.val ∧ c₁.2 p₁ ≠ c₂.2 p₂
  · rcases hcompat with ⟨p₁, p₂, hp_eq, hne⟩
    have hemp : stageCyl prev c₁ ∩ stageCyl prev c₂ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x ⟨hx₁, hx₂⟩
      have h1 : x ∈ boolSide (prev p₁.val.val p₁.val.property) (c₁.2 p₁) := Set.mem_iInter.mp hx₁ p₁
      have h2 : x ∈ boolSide (prev p₂.val.val p₂.val.property) (c₂.2 p₂) := Set.mem_iInter.mp hx₂ p₂
      have h2' : x ∈ boolSide (prev p₁.val.val p₁.val.property) (c₂.2 p₂) := by
        simpa [hp_eq] using h2
      cases hb₁ : c₁.2 p₁ <;> cases hb₂ : c₂.2 p₂
      · exact hne (hb₁.trans hb₂.symm)
      · rw [hb₁] at h1; rw [hb₂] at h2'; exact h1 h2'
      · rw [hb₁] at h1; rw [hb₂] at h2'; exact h2' h1
      · exact hne (hb₁.trans hb₂.symm)
    rw [hemp]
    exact Set.finite_empty
  · push Not at hcompat
    let F : Finset (Set.Iio α) := c₁.1 ∪ c₂.1
    let σ : F → Bool := fun p ↦
      if h : p.val ∈ c₁.1 then c₁.2 ⟨p.val, h⟩
      else c₂.2 ⟨p.val, (Finset.mem_union.mp p.property).resolve_left h⟩
    have heq : stageCyl prev c₁ ∩ stageCyl prev c₂ =
        ⋂ p : F, boolSide (prev p.val.val p.val.property) (σ p) := by
      ext x
      simp only [stageCyl, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hx₁, hx₂⟩ p
        by_cases hq₁ : p.val ∈ c₁.1
        · simpa [σ, hq₁] using hx₁ ⟨p.val, hq₁⟩
        · have hq₂ : p.val ∈ c₂.1 := (Finset.mem_union.mp p.property).resolve_left hq₁
          simpa [σ, hq₁] using hx₂ ⟨p.val, hq₂⟩
      · intro hx
        refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
        · simpa [σ, p.property] using hx ⟨p.val, Finset.mem_union_left c₂.1 p.property⟩
        · have hqF : p.val ∈ F := Finset.mem_union_right c₁.1 p.property
          by_cases hq₁ : p.val ∈ c₁.1
          · have hσ := hcompat ⟨p.val, hq₁⟩ p rfl
            simpa [σ, hq₁, hσ] using hx ⟨p.val, hqF⟩
          · simpa [σ, hq₁] using hx ⟨p.val, hqF⟩
    rw [heq]
    by_contra hinf
    rw [← Set.Infinite, hinv F σ] at hinf
    rcases hinf with ⟨z, hzZ, hz⟩
    have hz₁ : ∀ p : c₁.1, z p.val.val = c₁.2 p := fun p ↦ by
      have hpF : p.val ∈ F := Finset.mem_union_left c₂.1 p.property
      simpa [σ, p.property] using hz ⟨p.val, hpF⟩
    have hz₂ : ∀ p : c₂.1, z p.val.val = c₂.2 p := fun p ↦ by
      have hpF : p.val ∈ F := Finset.mem_union_right c₁.1 p.property
      by_cases hq₁ : p.val ∈ c₁.1
      · have hσ := hcompat ⟨p.val, hq₁⟩ p rfl
        simpa [σ, hq₁, hσ] using hz ⟨p.val, hpF⟩
      · simpa [σ, hq₁] using hz ⟨p.val, hpF⟩
    cases hza : z α
    · exact hc₁.2 ⟨z, hzZ, hz₁, hza⟩
    · exact hc₂.2 ⟨z, hzZ, hz₂, hza⟩

private lemma infinite_diff_biUnion_of_canTrue {Z : Set (OmegaOne → Bool)} {α : OmegaOne}
    {prev : ∀ β : OmegaOne, β < α → Set ℕ} (hinv : InvPrev Z α prev)
    {c : StageCode α} (hc : CanTrue Z α c) {S_R : Finset (StageCode α)}
    (hSR : ∀ r ∈ S_R, CanFalse Z α r ∧ ¬ CanTrue Z α r) :
    (stageCyl prev c \ ⋃ r ∈ S_R, stageCyl prev r).Infinite := by
  classical
  rcases hc with ⟨z, hzZ, hzc, hza⟩
  have hdiff : ∀ r ∈ S_R, ∃ q : r.1, z q.val.val ≠ r.2 q := fun r hr ↦ by
    by_contra hall
    push Not at hall
    exact (hSR r hr).2 ⟨z, hzZ, hall, hza⟩
  choose q hq using hdiff
  let F' : Finset (Set.Iio α) := c.1 ∪ S_R.attach.image (fun r ↦ (q r.val r.property).val)
  let σ' : F' → Bool := fun p ↦ z p.val.val
  have hinf : (⋂ p : F', boolSide (prev p.val.val p.val.property) (σ' p)).Infinite :=
    (hinv F' σ').mpr ⟨z, hzZ, fun _ ↦ rfl⟩
  refine hinf.mono fun x hx ↦ ⟨Set.mem_iInter.mpr fun p ↦ ?_, ?_⟩
  · have hpF' : p.val ∈ F' := Finset.mem_union_left _ p.property
    have hmem := Set.mem_iInter.mp hx ⟨p.val, hpF'⟩
    simpa [σ', hzc p] using hmem
  · simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro r hr hxr
    let p₀ : Set.Iio α := (q r hr).val
    have hp₀F' : p₀ ∈ F' :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩)
    have hmem₁ : x ∈ boolSide (prev p₀.val p₀.property) (z p₀.val) :=
      Set.mem_iInter.mp hx ⟨p₀, hp₀F'⟩
    have hmem₂ : x ∈ boolSide (prev p₀.val p₀.property) (r.2 (q r hr)) :=
      Set.mem_iInter.mp hxr (q r hr)
    have hne := hq r hr
    cases hzp : z p₀.val <;> cases hrp : r.2 (q r hr)
    · exact hne (hzp.trans hrp.symm)
    · rw [hzp] at hmem₁; rw [hrp] at hmem₂; exact hmem₁ hmem₂
    · rw [hzp] at hmem₁; rw [hrp] at hmem₂; exact hmem₂ hmem₁
    · exact hne (hzp.trans hrp.symm)

private lemma infinite_diff_biUnion_of_canFalse {Z : Set (OmegaOne → Bool)} {α : OmegaOne}
    {prev : ∀ β : OmegaOne, β < α → Set ℕ} (hinv : InvPrev Z α prev)
    {c : StageCode α} (hc : CanFalse Z α c) {S_L : Finset (StageCode α)}
    (hSL : ∀ l ∈ S_L, CanTrue Z α l ∧ ¬ CanFalse Z α l) :
    (stageCyl prev c \ ⋃ l ∈ S_L, stageCyl prev l).Infinite := by
  classical
  rcases hc with ⟨z, hzZ, hzc, hza⟩
  have hdiff : ∀ l ∈ S_L, ∃ q : l.1, z q.val.val ≠ l.2 q := fun l hl ↦ by
    by_contra hall
    push Not at hall
    exact (hSL l hl).2 ⟨z, hzZ, hall, hza⟩
  choose q hq using hdiff
  let F' : Finset (Set.Iio α) := c.1 ∪ S_L.attach.image (fun l ↦ (q l.val l.property).val)
  let σ' : F' → Bool := fun p ↦ z p.val.val
  have hinf : (⋂ p : F', boolSide (prev p.val.val p.val.property) (σ' p)).Infinite :=
    (hinv F' σ').mpr ⟨z, hzZ, fun _ ↦ rfl⟩
  refine hinf.mono fun x hx ↦ ⟨Set.mem_iInter.mpr fun p ↦ ?_, ?_⟩
  · have hpF' : p.val ∈ F' := Finset.mem_union_left _ p.property
    have hmem := Set.mem_iInter.mp hx ⟨p.val, hpF'⟩
    simpa [σ', hzc p] using hmem
  · simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro l hl hxl
    let p₀ : Set.Iio α := (q l hl).val
    have hp₀F' : p₀ ∈ F' :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨l, hl⟩, Finset.mem_attach _ _, rfl⟩)
    have hmem₁ : x ∈ boolSide (prev p₀.val p₀.property) (z p₀.val) :=
      Set.mem_iInter.mp hx ⟨p₀, hp₀F'⟩
    have hmem₂ : x ∈ boolSide (prev p₀.val p₀.property) (l.2 (q l hl)) :=
      Set.mem_iInter.mp hxl (q l hl)
    have hne := hq l hl
    cases hzp : z p₀.val <;> cases hlp : l.2 (q l hl)
    · exact hne (hzp.trans hlp.symm)
    · rw [hzp] at hmem₁; rw [hlp] at hmem₂; exact hmem₁ hmem₂
    · rw [hzp] at hmem₁; rw [hlp] at hmem₂; exact hmem₂ hmem₁
    · exact hne (hzp.trans hlp.symm)

private lemma exists_extension_set_of_invPrev {Z : Set (OmegaOne → Bool)} {α : OmegaOne}
    {prev : ∀ β : OmegaOne, β < α → Set ℕ} (hinv : InvPrev Z α prev) :
    ∃ A : Set ℕ, InvIic Z α prev A := by
  classical
  have : Countable (Set.Iio α) := countable_Iio_omegaOne α
  have : Nonempty (StageCode α) := ⟨⟨∅, fun p ↦ False.elim (Finset.notMem_empty _ p.property)⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × StageCode α)
  let enum : ℕ → StageCode α := fun n ↦ (e n).2
  have henum_inf : ∀ c : StageCode α, {n : ℕ | enum n = c}.Infinite := fun c ↦ by
    choose g hg using fun k : ℕ ↦ he (k, c)
    refine Set.infinite_of_injective_forall_mem (f := g) (fun k₁ k₂ h ↦ ?_) fun k ↦ ?_
    · exact congrArg Prod.fst ((hg k₁).symm.trans (congrArg e h |>.trans (hg k₂)))
    · exact congrArg Prod.snd (hg k)
  let InL : StageCode α → Prop := fun c ↦ CanTrue Z α c ∧ ¬ CanFalse Z α c
  let InR : StageCode α → Prop := fun c ↦ CanFalse Z α c ∧ ¬ CanTrue Z α c
  let R_below : ℕ → Finset (StageCode α) := fun n ↦
    ((Finset.range (n + 1)).filter (fun k ↦ InR (enum k))).image enum
  let L_below : ℕ → Finset (StageCode α) := fun n ↦
    ((Finset.range (n + 1)).filter (fun k ↦ InL (enum k))).image enum
  have hRb : ∀ n r, r ∈ R_below n → InR r := fun n r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    exact (Finset.mem_filter.mp hk).2
  have hLb : ∀ n l, l ∈ L_below n → InL l := fun n l hl ↦ by
    rcases Finset.mem_image.mp hl with ⟨k, hk, rfl⟩
    exact (Finset.mem_filter.mp hk).2
  let avoidFin : ∀ n : ℕ, (∀ k < n, ℕ × ℕ) → Finset ℕ := fun n prevTF ↦
    (Finset.range n).attach.image (fun k ↦ (prevTF k.val (Finset.mem_range.mp k.property)).1) ∪
    (Finset.range n).attach.image (fun k ↦ (prevTF k.val (Finset.mem_range.mp k.property)).2)
  let pickT : ∀ n : ℕ, (∀ k < n, ℕ × ℕ) → ℕ := fun n prevTF ↦
    if h : CanTrue Z α (enum n) then
      ((infinite_diff_biUnion_of_canTrue hinv h (hRb n)).sdiff
        (avoidFin n prevTF).finite_toSet).nonempty.some
    else 0
  let pickF : ∀ n : ℕ, (∀ k < n, ℕ × ℕ) → ℕ := fun n prevTF ↦
    if h : CanFalse Z α (enum n) then
      ((infinite_diff_biUnion_of_canFalse hinv h (hLb n)).sdiff
        (insert (pickT n prevTF) (avoidFin n prevTF)).finite_toSet).nonempty.some
    else 0
  let stepRec : ∀ n : ℕ, (∀ k < n, ℕ × ℕ) → ℕ × ℕ := fun n prevTF ↦
    (pickT n prevTF, pickF n prevTF)
  let tf : ℕ → ℕ × ℕ := Nat.lt_wfRel.wf.fix stepRec
  let t : ℕ → ℕ := fun n ↦ (tf n).1
  let f : ℕ → ℕ := fun n ↦ (tf n).2
  have htf_eq : ∀ n, tf n = stepRec n (fun k _ ↦ tf k) := fun n ↦
    Nat.lt_wfRel.wf.fix_eq stepRec n
  have ht_spec : ∀ n (hn : CanTrue Z α (enum n)),
      t n ∈ stageCyl prev (enum n) \ ⋃ r ∈ R_below n, stageCyl prev r ∧
      t n ∉ avoidFin n (fun k _ ↦ tf k) := fun n hn ↦ by
    have heq : t n = pickT n (fun k _ ↦ tf k) := congrArg Prod.fst (htf_eq n)
    rw [heq]
    dsimp only [pickT]
    simp only [hn, ↓reduceDIte]
    exact ((infinite_diff_biUnion_of_canTrue hinv hn (hRb n)).sdiff
      (avoidFin n (fun k _ ↦ tf k)).finite_toSet).nonempty.some_mem
  have hf_spec : ∀ n (hn : CanFalse Z α (enum n)),
      f n ∈ stageCyl prev (enum n) \ ⋃ l ∈ L_below n, stageCyl prev l ∧
      f n ∉ insert (t n) (avoidFin n (fun k _ ↦ tf k)) := fun n hn ↦ by
    have heq : f n = pickF n (fun k _ ↦ tf k) := congrArg Prod.snd (htf_eq n)
    have hteq : pickT n (fun k _ ↦ tf k) = t n := (congrArg Prod.fst (htf_eq n)).symm
    rw [heq]
    dsimp only [pickF]
    simp only [hn, ↓reduceDIte, hteq]
    exact ((infinite_diff_biUnion_of_canFalse hinv hn (hLb n)).sdiff
      (insert (t n) (avoidFin n (fun k _ ↦ tf k))).finite_toSet).nonempty.some_mem
  have ht_mem : ∀ n, CanTrue Z α (enum n) →
      t n ∈ stageCyl prev (enum n) \ ⋃ r ∈ R_below n, stageCyl prev r :=
    fun n hn ↦ (ht_spec n hn).1
  have ht_avoid : ∀ n, CanTrue Z α (enum n) →
      ∀ k < n, t n ≠ t k ∧ t n ≠ f k := fun n hn k hkn ↦ by
    have hnot := (ht_spec n hn).2
    simp only [avoidFin, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_range, not_or, not_exists] at hnot
    exact ⟨fun h ↦ hnot.1 k hkn h.symm, fun h ↦ hnot.2 k hkn h.symm⟩
  have hf_mem : ∀ n, CanFalse Z α (enum n) →
      f n ∈ stageCyl prev (enum n) \ ⋃ l ∈ L_below n, stageCyl prev l :=
    fun n hn ↦ (hf_spec n hn).1
  have hf_avoid_t_self : ∀ n, CanFalse Z α (enum n) → f n ≠ t n := fun n hn h ↦ by
    have hnot := (hf_spec n hn).2
    rw [h] at hnot
    exact hnot (Finset.mem_insert_self _ _)
  have hf_avoid : ∀ n, CanFalse Z α (enum n) →
      ∀ k < n, f n ≠ t k ∧ f n ≠ f k := fun n hn k hkn ↦ by
    have hnot := (hf_spec n hn).2
    simp only [avoidFin, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, not_or, not_exists] at hnot
    exact ⟨fun h ↦ hnot.2.1 k hkn h.symm, fun h ↦ hnot.2.2 k hkn h.symm⟩
  let P : ℕ → Set ℕ := fun m ↦
    if InL (enum m) then
      stageCyl prev (enum m) \
        ((⋃ r ∈ Finset.range m, if InR (enum r) then stageCyl prev (enum r) else ∅) ∪
          (f '' ((Finset.range m : Set ℕ))))
    else ∅
  let A : Set ℕ :=
    {x : ℕ | (∃ n : ℕ, CanTrue Z α (enum n) ∧ x = t n) ∨ (∃ m : ℕ, x ∈ P m)}
  have h1 : ∀ c : StageCode α, InL c → (stageCyl prev c \ A).Finite := by
    intro c hc
    obtain ⟨m, hm_eq⟩ := (henum_inf c).nonempty
    have hmL : InL (enum m) := hm_eq.symm ▸ hc
    have hsub : stageCyl prev c \ A ⊆
        (⋃ r ∈ Finset.range m, if InR (enum r) then stageCyl prev c ∩ stageCyl prev (enum r)
          else ∅) ∪ (f '' (Finset.range m : Set ℕ)) := by
      intro x ⟨hxc, hxA⟩
      have hxPm : x ∉ P m := fun hxP ↦ hxA (Or.inr ⟨m, hxP⟩)
      simp only [P, hmL, ↓reduceIte, Set.mem_sdiff] at hxPm
      push Not at hxPm
      rcases hxPm (hm_eq.symm ▸ hxc) with hU | hF
      · simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hU
        rcases hU with ⟨r, hrm, hxr⟩
        refine Or.inl (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hrm, ?_⟩⟩)
        by_cases hrR : InR (enum r)
        · simp only [hrR, ↓reduceIte]; exact ⟨hxc, by simpa [hrR] using hxr⟩
        · simp [hrR] at hxr
      · exact Or.inr hF
    refine (Set.Finite.union ?_ ((Finset.range m).finite_toSet.image f)).subset hsub
    refine (Finset.range m).finite_toSet.biUnion fun r _ ↦ ?_
    by_cases hrR : InR (enum r)
    · simpa [hrR] using finite_inter_stageCyl_of_inL_inR hinv hc hrR
    · simp [hrR]
  have h2 : ∀ c : StageCode α, InR c → (stageCyl prev c ∩ A).Finite := by
    intro c hc
    obtain ⟨m₀, hm₀_eq⟩ := (henum_inf c).nonempty
    have hm₀R : InR (enum m₀) := hm₀_eq.symm ▸ hc
    have hsub : stageCyl prev c ∩ A ⊆
        (t '' (Finset.range m₀ : Set ℕ)) ∪
          ⋃ m ∈ Finset.range m₀, if InL (enum m) then stageCyl prev c ∩ stageCyl prev (enum m)
            else ∅ := by
      intro x ⟨hxc, hxA⟩
      rcases hxA with ⟨n, hnT, rfl⟩ | ⟨m, hxm⟩
      · have hlt : n < m₀ := by
          by_contra hge
          have hm₀n : m₀ ≤ n := Nat.le_of_not_lt hge
          have hm₀Rb : c ∈ R_below n := Finset.mem_image.mpr ⟨m₀, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm₀n), hm₀R⟩, hm₀_eq⟩
          exact (ht_mem n hnT).2 (Set.mem_iUnion₂.mpr ⟨c, hm₀Rb, hxc⟩)
        exact Or.inl ⟨n, Finset.mem_range.mpr hlt, rfl⟩
      · by_cases hmL : InL (enum m)
        · have hlt : m < m₀ := by
            rcases lt_trichotomy m m₀ with h | rfl | h
            · exact h
            · exact False.elim (hmL.2 (hm₀_eq ▸ hc.1))
            · exfalso
              simp only [P, hmL, ↓reduceIte, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion,
                Finset.mem_range, exists_prop, not_or, not_exists] at hxm
              exact hxm.2.1 m₀ ⟨h, by simp only [hm₀R, ↓reduceIte]; exact hm₀_eq.symm ▸ hxc⟩
          refine Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hlt, ?_⟩)
          simp only [hmL, ↓reduceIte]
          simp only [P, hmL, ↓reduceIte, Set.mem_sdiff] at hxm
          exact ⟨hxc, hxm.1⟩
        · simp [P, hmL] at hxm
    refine (Set.Finite.union ((Finset.range m₀).finite_toSet.image t) ?_).subset hsub
    refine (Finset.range m₀).finite_toSet.biUnion fun m _ ↦ ?_
    by_cases hmL : InL (enum m)
    · simp only [hmL, ↓reduceIte]
      rw [Set.inter_comm]
      exact finite_inter_stageCyl_of_inL_inR hinv hmL hc
    · simp [hmL]
  have h3 : ∀ c : StageCode α, CanTrue Z α c → (stageCyl prev c ∩ A).Infinite := by
    intro c hc
    have hsub : t '' {n : ℕ | enum n = c} ⊆ stageCyl prev c ∩ A := by
      rintro _ ⟨n, hn_eq, rfl⟩
      have hnT : CanTrue Z α (enum n) := hn_eq.symm ▸ hc
      exact ⟨hn_eq ▸ (ht_mem n hnT).1, Or.inl ⟨n, hnT, rfl⟩⟩
    refine (Set.Infinite.image (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) (henum_inf c)).mono hsub
    have hn₁T : CanTrue Z α (enum n₁) := hn₁.symm ▸ hc
    have hn₂T : CanTrue Z α (enum n₂) := hn₂.symm ▸ hc
    by_contra hne
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hlt
    · exact (ht_avoid n₂ hn₂T n₁ hlt).1 heq.symm
    · exact hne rfl
    · exact (ht_avoid n₁ hn₁T n₂ hlt).1 heq
  have h4 : ∀ c : StageCode α, CanFalse Z α c → (stageCyl prev c \ A).Infinite := by
    intro c hc
    have hsub : f '' {n : ℕ | enum n = c} ⊆ stageCyl prev c \ A := by
      rintro _ ⟨n, hn_eq, rfl⟩
      have hnF : CanFalse Z α (enum n) := hn_eq.symm ▸ hc
      refine ⟨hn_eq ▸ (hf_mem n hnF).1, ?_⟩
      rintro (⟨k, hkT, hfk⟩ | ⟨m, hfm⟩)
      · rcases lt_trichotomy k n with hlt | hkn | hlt
        · exact (hf_avoid n hnF k hlt).1 hfk
        · exact hf_avoid_t_self n hnF (hkn ▸ hfk)
        · exact (ht_avoid k hkT n hlt).2 hfk.symm
      · by_cases hmL : InL (enum m)
        · rcases le_or_gt m n with hle | hlt
          · have hmLb : enum m ∈ L_below n := Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmL⟩, rfl⟩
            simp only [P, hmL, ↓reduceIte, Set.mem_sdiff] at hfm
            exact (hf_mem n hnF).2 (Set.mem_iUnion₂.mpr ⟨enum m, hmLb, hfm.1⟩)
          · simp only [P, hmL, ↓reduceIte, Set.mem_sdiff, Set.mem_union] at hfm
            exact hfm.2 (Or.inr ⟨n, Finset.mem_range.mpr hlt, rfl⟩)
        · simp [P, hmL] at hfm
    refine (Set.Infinite.image (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) (henum_inf c)).mono hsub
    have hn₁F : CanFalse Z α (enum n₁) := hn₁.symm ▸ hc
    have hn₂F : CanFalse Z α (enum n₂) := hn₂.symm ▸ hc
    by_contra hne
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hlt
    · exact (hf_avoid n₂ hn₂F n₁ hlt).2 heq.symm
    · exact hne rfl
    · exact (hf_avoid n₁ hn₁F n₂ hlt).2 heq
  refine ⟨A, fun c b ↦ ?_⟩
  cases b
  · change (stageCyl prev c ∩ Aᶜ).Infinite ↔ CanFalse Z α c
    rw [← Set.sdiff_eq]
    refine ⟨fun hinf ↦ ?_, h4 c⟩
    by_contra hnotF
    by_cases hT : CanTrue Z α c
    · exact (h1 c ⟨hT, hnotF⟩).not_infinite hinf
    · have hfin : (stageCyl prev c).Finite := by
        by_contra hcinf
        rcases (hinv c.1 c.2).mp hcinf with ⟨z, hzZ, hzc⟩
        cases hza : z α
        · exact hnotF ⟨z, hzZ, hzc, hza⟩
        · exact hT ⟨z, hzZ, hzc, hza⟩
      exact (hfin.subset Set.sdiff_subset).not_infinite hinf
  · change (stageCyl prev c ∩ A).Infinite ↔ CanTrue Z α c
    refine ⟨fun hinf ↦ ?_, h3 c⟩
    by_contra hnotT
    by_cases hF : CanFalse Z α c
    · exact (h2 c ⟨hF, hnotT⟩).not_infinite hinf
    · have hfin : (stageCyl prev c).Finite := by
        by_contra hcinf
        rcases (hinv c.1 c.2).mp hcinf with ⟨z, hzZ, hzc⟩
        cases hza : z α
        · exact hF ⟨z, hzZ, hzc, hza⟩
        · exact hnotT ⟨z, hzZ, hzc, hza⟩
      exact (hfin.subset Set.inter_subset_left).not_infinite hinf

private noncomputable def parovichenkoFamily (Z : Set (OmegaOne → Bool)) : OmegaOne → Set ℕ :=
  by
    classical
    exact wellFounded_lt.fix fun α prev ↦
      if hinv : InvPrev Z α prev then
        (exists_extension_set_of_invPrev hinv).choose
      else ∅

private lemma inv_at_max {Z : Set (OmegaOne → Bool)} {S : OmegaOne → Set ℕ}
    {F : Finset OmegaOne} (hF : F.Nonempty) (σ : F → Bool)
    (hIic : InvIic Z (F.max' hF) (fun β _ ↦ S β) (S (F.max' hF))) :
    (⋂ i : F, boolSide (S i.val) (σ i)).Infinite ↔ ∃ z ∈ Z, ∀ i : F, z i.val = σ i := by
  classical
  let α : OmegaOne := F.max' hF
  let F₀ : Finset (Set.Iio α) :=
    (F.erase α).attach.image fun p ↦
      ⟨p.val, lt_of_le_of_ne (F.le_max' p.val (Finset.mem_of_mem_erase p.property))
        (Finset.ne_of_mem_erase p.property)⟩
  let σ₀ : F₀ → Bool := fun p ↦ σ ⟨p.val.val, by
    have hp := p.property
    simp only [F₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp
    rcases hp with ⟨q, hq_erase, hq_eq⟩
    exact hq_eq ▸ Finset.mem_of_mem_erase hq_erase⟩
  let b : Bool := σ ⟨α, Finset.max'_mem F hF⟩
  have heq_inter : (⋂ i : F, boolSide (S i.val) (σ i)) =
      (⋂ p : F₀, boolSide (S p.val.val) (σ₀ p)) ∩ boolSide (S α) b := by
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hx
      refine ⟨fun q ↦ ?_, hx ⟨α, Finset.max'_mem F hF⟩⟩
      have hqF : q.val.val ∈ F := by
        have hq := q.property
        simp only [F₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hq
        rcases hq with ⟨r, hr, hrq⟩
        exact hrq ▸ Finset.mem_of_mem_erase hr
      exact hx ⟨q.val.val, hqF⟩
    · rintro ⟨hx₀, hxα⟩ i
      by_cases hqα : i.val = α
      · have hi_eq : i = ⟨α, Finset.max'_mem F hF⟩ := Subtype.ext hqα
        rw [hi_eq]
        exact hxα
      · have hqlt : i.val < α := lt_of_le_of_ne (F.le_max' i.val i.property) hqα
        have hqF₀ : (⟨i.val, hqlt⟩ : Set.Iio α) ∈ F₀ :=
          Finset.mem_image.mpr ⟨⟨i.val, Finset.mem_erase.mpr ⟨hqα, i.property⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        exact hx₀ ⟨⟨i.val, hqlt⟩, hqF₀⟩
  have heq_exists : (∃ z ∈ Z, ∀ i : F, z i.val = σ i) ↔
      ∃ z ∈ Z, (∀ p : F₀, z p.val.val = σ₀ p) ∧ z α = b := by
    constructor
    · rintro ⟨z, hzZ, hz⟩
      refine ⟨z, hzZ, fun p ↦ ?_, hz ⟨α, Finset.max'_mem F hF⟩⟩
      have hpF : p.val.val ∈ F := by
        have hp := p.property
        simp only [F₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp
        rcases hp with ⟨r, hr, hrp⟩
        exact hrp ▸ Finset.mem_of_mem_erase hr
      exact hz ⟨p.val.val, hpF⟩
    · rintro ⟨z, hzZ, hz₀, hzα⟩
      refine ⟨z, hzZ, fun p ↦ ?_⟩
      by_cases hpα : p.val = α
      · have hp_eq : p = ⟨α, Finset.max'_mem F hF⟩ := Subtype.ext hpα
        rw [hp_eq]
        exact hzα
      · have hplt : p.val < α := lt_of_le_of_ne (F.le_max' p.val p.property) hpα
        have hpF₀ : (⟨p.val, hplt⟩ : Set.Iio α) ∈ F₀ :=
          Finset.mem_image.mpr ⟨⟨p.val, Finset.mem_erase.mpr ⟨hpα, p.property⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        exact hz₀ ⟨⟨p.val, hplt⟩, hpF₀⟩
  rw [heq_inter, heq_exists]
  exact hIic ⟨F₀, σ₀⟩ b

private lemma parovichenkoFamily_spec {Z : Set (OmegaOne → Bool)} (hZ_ne : Z.Nonempty) :
    ∀ (F : Finset OmegaOne) (σ : F → Bool),
      (⋂ i : F, boolSide (parovichenkoFamily Z i.val) (σ i)).Infinite ↔
        ∃ z ∈ Z, ∀ i : F, z i.val = σ i := by
  classical
  let S : OmegaOne → Set ℕ := parovichenkoFamily Z
  let F_rec : ∀ α : OmegaOne, (∀ β : OmegaOne, β < α → Set ℕ) → Set ℕ := fun α prev ↦
    if hinv : InvPrev Z α prev then (exists_extension_set_of_invPrev hinv).choose else ∅
  have hS_iic : ∀ α : OmegaOne, InvPrev Z α (fun β _ ↦ S β) →
      InvIic Z α (fun β _ ↦ S β) (S α) := fun α hinvα ↦ by
    have hSα_eq : S α = F_rec α (fun β _ ↦ S β) :=
      (wellFounded_lt.fix_eq F_rec α)
    rw [hSα_eq]
    dsimp only [F_rec]
    split_ifs
    exact (exists_extension_set_of_invPrev hinvα).choose_spec
  have hS_rec : ∀ γ : OmegaOne, InvPrev Z γ (fun β _ ↦ S β) := by
    intro γ
    refine wellFounded_lt.induction (C := fun γ ↦ InvPrev Z γ (fun β _ ↦ S β)) γ ?_
    intro γ ih F σ
    by_cases hF : F.Nonempty
    · let F' : Finset OmegaOne := F.image Subtype.val
      have hF' : F'.Nonempty := hF.image Subtype.val
      let α : OmegaOne := F'.max' hF'
      have hαγ : α < γ := by
        obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp (Finset.max'_mem F' hF')
        dsimp only [α]
        rw [← hm_eq]
        exact m.property
      let σ' : F' → Bool := fun p ↦ σ ⟨⟨p.val, by
        obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp p.property
        exact hm_eq ▸ m.property⟩, by
        obtain ⟨m, hmF, hm_eq⟩ := Finset.mem_image.mp p.property
        convert hmF using 1
        exact Subtype.ext hm_eq.symm⟩
      have hσ'_eq : ∀ (m : Set.Iio γ) (hmF : m ∈ F),
          σ' ⟨m.val, Finset.mem_image_of_mem Subtype.val hmF⟩ = σ ⟨m, hmF⟩ := fun _ _ ↦ rfl
      have heq_inter : (⋂ p : F, boolSide (S p.val.val) (σ p)) =
          ⋂ p : F', boolSide (S p.val) (σ' p) := by
        ext x
        simp only [Set.mem_iInter]
        constructor
        · intro hx p
          obtain ⟨m, hmF, hm_eq⟩ := Finset.mem_image.mp p.property
          have hp_eq : p = ⟨m.val, Finset.mem_image_of_mem Subtype.val hmF⟩ :=
              Subtype.ext hm_eq.symm
          rw [hp_eq, hσ'_eq m hmF]
          exact hx ⟨m, hmF⟩
        · intro hx p
          rw [← hσ'_eq p.val p.property]
          exact hx ⟨p.val.val, Finset.mem_image_of_mem Subtype.val p.property⟩
      have heq_exists : (∃ z ∈ Z, ∀ p : F, z p.val.val = σ p) ↔
          ∃ z ∈ Z, ∀ p : F', z p.val = σ' p := by
        refine ⟨fun ⟨z, hzZ, hz⟩ ↦ ⟨z, hzZ, fun p ↦ ?_⟩,
          fun ⟨z, hzZ, hz⟩ ↦ ⟨z, hzZ, fun p ↦ ?_⟩⟩
        · obtain ⟨m, hmF, hm_eq⟩ := Finset.mem_image.mp p.property
          have hp_eq : p = ⟨m.val, Finset.mem_image_of_mem Subtype.val hmF⟩ :=
              Subtype.ext hm_eq.symm
          rw [hp_eq, hσ'_eq m hmF]
          exact hz ⟨m, hmF⟩
        · rw [← hσ'_eq p.val p.property]
          exact hz ⟨p.val.val, Finset.mem_image_of_mem Subtype.val p.property⟩
      rw [heq_inter, heq_exists]
      exact inv_at_max hF' σ' (hS_iic α (ih α hαγ))
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      subst hF
      have h1 : (⋂ p : (∅ : Finset (Set.Iio γ)), boolSide (S p.val.val) (σ p)) = Set.univ := by
        ext x; simp
      have h2 : (∃ z ∈ Z, ∀ p : (∅ : Finset (Set.Iio γ)), z p.val.val = σ p) ↔ Z.Nonempty := by
        simp [Set.Nonempty]
      rw [h1, h2]
      exact iff_of_true Set.infinite_univ hZ_ne
  intro F σ
  by_cases hF : F.Nonempty
  · exact inv_at_max hF σ (hS_iic (F.max' hF) (hS_rec (F.max' hF)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    have h1 : (⋂ i : (∅ : Finset OmegaOne), boolSide (S i.val) (σ i)) = Set.univ := by ext x; simp
    have h2 : (∃ z ∈ Z, ∀ i : (∅ : Finset OmegaOne), z i.val = σ i) ↔ Z.Nonempty := by
      simp [Set.Nonempty]
    rw [h1, h2]
    exact iff_of_true Set.infinite_univ hZ_ne

private theorem exists_continuous_map_range_eq_of_isClosed_omegaOne
    {Z : Set (OmegaOne → Bool)} (hZ_closed : IsClosed Z) (hZ_ne : Z.Nonempty) :
    ∃ g : NatStoneCechRemainder → (OmegaOne → Bool), Continuous g ∧ Set.range g = Z := by
  classical
  let S : OmegaOne → Set ℕ := parovichenkoFamily Z
  have hspec := parovichenkoFamily_spec hZ_ne
  let cl : OmegaOne → Set (StoneCech ℕ) := fun i ↦
    stoneCechClopen (isClopen_discrete (S i))
  let g : NatStoneCechRemainder → (OmegaOne → Bool) := fun x i ↦
    decide (x.val ∈ cl i)
  have hg_cont : Continuous g := by
    refine continuous_pi fun i ↦ continuous_discrete_rng.mpr fun b ↦ ?_
    cases b
    · have hpre : (fun x : NatStoneCechRemainder ↦ decide (x.val ∈ cl i)) ⁻¹' {false} =
          Subtype.val ⁻¹' (cl i)ᶜ := by
        ext x; simp
      rw [hpre]
      exact (isClopen_stoneCechClopen (isClopen_discrete (S i))).compl.isOpen.preimage
        continuous_subtypeVal
    · have hpre : (fun x : NatStoneCechRemainder ↦ decide (x.val ∈ cl i)) ⁻¹' {true} =
          Subtype.val ⁻¹' cl i := by
        ext x; simp
      rw [hpre]
      exact (isClopen_stoneCechClopen (isClopen_discrete (S i))).isOpen.preimage
        continuous_subtypeVal
  have hg_mem : ∀ x : NatStoneCechRemainder, g x ∈ Z := by
    intro x
    by_contra hxZ
    obtain ⟨F, U, hU, hUsub⟩ := isOpen_pi_iff.mp hZ_closed.isOpen_compl (g x) hxZ
    let σ : F → Bool := fun i ↦ g x i.val
    have hno : ¬ ∃ z ∈ Z, ∀ i : F, z i.val = σ i := by
      rintro ⟨z, hzZ, hz⟩
      have hzin : z ∈ {y : OmegaOne → Bool | ∀ i ∈ F, y i ∈ U i} := fun i hi ↦ by
        rw [hz ⟨i, hi⟩]
        exact (hU i hi).2
      exact hUsub hzin hzZ
    have hfin : (⋂ i : F, boolSide (S i.val) (σ i)).Finite := by
      rw [← Set.not_infinite]
      exact fun hinf ↦ hno ((hspec F σ).mp hinf)
    let K : Set ℕ := ⋂ i : F, boolSide (S i.val) (σ i)
    have hstep_K : stoneCechClopen (isClopen_discrete K) =
        ⋂ i : F, stoneCechClopen (isClopen_discrete (boolSide (S i.val) (g x i.val))) :=
      (stoneCechClopen_eq_of_eq (isClopen_discrete K)
        (isClopen_discrete (⋂ i : F, boolSide (S i.val) (g x i.val))) rfl).trans
        (stoneCechClopen_iInter_finset F fun i ↦ boolSide (S i) (g x i))
    have hxK : x.val ∈ stoneCechClopen (isClopen_discrete K) := by
      rw [hstep_K]
      refine Set.mem_iInter.mpr fun i ↦ ?_
      rw [stoneCechClopen_boolSide]
      cases hσ : g x i.val
      · change x.val ∈ (cl i.val)ᶜ
        have hdec : decide (x.val ∈ cl i.val) = false := hσ
        simpa using hdec
      · change x.val ∈ cl i.val
        have hdec : decide (x.val ∈ cl i.val) = true := hσ
        simpa using hdec
    rw [stoneCechClopen_eq_closure_image,
      (hfin.isCompact.image continuous_stoneCechUnit).isClosed.closure_eq] at hxK
    rcases hxK with ⟨n, -, hn⟩
    exact x.property ⟨n, hn⟩
  have hg_surj : ∀ z ∈ Z, ∃ x : NatStoneCechRemainder, g x = z := by
    intro z hzZ
    let B : OmegaOne → Set NatStoneCechRemainder := fun i ↦
      Subtype.val ⁻¹' stoneCechClopen (isClopen_discrete (boolSide (S i) (z i)))
    have hB_closed : ∀ i : OmegaOne, IsClosed (B i) := fun i ↦
      (isClopen_stoneCechClopen (isClopen_discrete (boolSide (S i) (z i)))).isClosed.preimage
        continuous_subtypeVal
    have hB_fin : ∀ F : Finset OmegaOne, (Set.univ ∩ ⋂ i ∈ F, B i).Nonempty := by
      intro F
      let σ : F → Bool := fun i ↦ z i.val
      have hinf : (⋂ i : F, boolSide (S i.val) (σ i)).Infinite :=
        (hspec F σ).mpr ⟨z, hzZ, fun _ ↦ rfl⟩
      obtain ⟨y, hy_cl, hy_rem⟩ := nonempty_inter_closure_stoneCechUnit_remainder_of_infinite hinf
      have hy_cl' : y ∈ stoneCechClopen
          (isClopen_discrete (⋂ i : F, boolSide (S i.val) (z i.val))) := by
        simpa [stoneCechClopen_eq_closure_image] using hy_cl
      have hstep_z : stoneCechClopen (isClopen_discrete (⋂ i : F, boolSide (S i.val) (z i.val))) =
          ⋂ i : F, stoneCechClopen (isClopen_discrete (boolSide (S i.val) (z i.val))) :=
        stoneCechClopen_iInter_finset F fun i ↦ boolSide (S i) (z i)
      rw [hstep_z] at hy_cl'
      refine ⟨⟨y, hy_rem⟩, Set.mem_univ _, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
      exact Set.mem_iInter.mp hy_cl' ⟨i, hi⟩
    obtain ⟨x, -, hx_inter⟩ := isCompact_univ.inter_iInter_nonempty B hB_closed hB_fin
    refine ⟨x, funext fun i ↦ ?_⟩
    have hxi : x.val ∈ stoneCechClopen (isClopen_discrete (boolSide (S i) (z i))) :=
      Set.mem_iInter.mp hx_inter i
    rw [stoneCechClopen_boolSide] at hxi
    cases hzi : z i
    · rw [hzi] at hxi
      change decide (x.val ∈ cl i) = false
      simpa using hxi
    · rw [hzi] at hxi
      change decide (x.val ∈ cl i) = true
      simpa using hxi
  exact ⟨g, hg_cont, Set.ext fun z ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ hg_mem x, hg_surj z⟩⟩

public section

/-- **Hausdorff--Parovichenko surjection onto closed subsets of Cantor cubes** (range form): for
any index type `I` of cardinality at most `ℵ₁` and every nonempty closed subset
`Z ⊆ (I → Bool)`, there exists a continuous map `NatStoneCechRemainder → (I → Bool)` whose
range equals `Z`. -/
theorem exists_continuous_map_range_eq_of_isClosed_pi_bool {I : Type u}
    (hI : #I ≤ (Cardinal.aleph.{u} 1)) {Z : Set (I → Bool)} (hZ_closed : IsClosed Z)
    (hZ_ne : Z.Nonempty) :
    ∃ g : ↥(compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)) → (I → Bool),
      Continuous g ∧ Set.range g = Z := by
  classical
  have hI_lift : Cardinal.lift.{0, u} #I ≤ Cardinal.lift.{u, 0} #OmegaOne := by
    rw [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.lift_aleph, Cardinal.lift_id']
    simpa using hI
  obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hI_lift
  let emb : (I → Bool) → (OmegaOne → Bool) := fun z α ↦
    if h : ∃ i : I, ι i = α then z h.choose else false
  let proj : (OmegaOne → Bool) → (I → Bool) := fun w i ↦ w (ι i)
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun α ↦ ?_
    by_cases h : ∃ i : I, ι i = α
    · simpa [emb, h] using continuous_apply h.choose
    · simpa [emb, h] using continuous_const
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_apply (ι i)
  have hproj_emb : ∀ z : I → Bool, proj (emb z) = z := fun z ↦ by
    ext i
    have hex : ∃ j : I, ι j = ι i := ⟨i, rfl⟩
    simp only [proj, emb, hex, ↓reduceDIte]
    exact congrArg z (ι.injective hex.choose_spec)
  let Z' : Set (OmegaOne → Bool) := emb '' Z
  have hZ'_closed : IsClosed Z' := (hZ_closed.isCompact.image hemb_cont).isClosed
  have hZ'_ne : Z'.Nonempty := hZ_ne.image emb
  obtain ⟨g', hg'_cont, hg'_range⟩ := exists_continuous_map_range_eq_of_isClosed_omegaOne
    hZ'_closed hZ'_ne
  refine ⟨proj ∘ g', hproj_cont.comp hg'_cont, ?_⟩
  rw [Set.range_comp, hg'_range, ← Set.image_comp]
  ext z
  simp [hproj_emb]

/-- **Hausdorff--Parovichenko surjection onto closed subsets of Cantor cubes** (subtype form): for
any index type `I` of cardinality at most `ℵ₁` and every nonempty closed subset
`Z ⊆ (I → Bool)`, there exists a continuous surjection `NatStoneCechRemainder → Z`. -/
theorem exists_continuous_surjective_natStoneCechRemainder_of_isClosed_pi_bool {I : Type u}
    (hI : #I ≤ (Cardinal.aleph.{u} 1)) {Z : Set (I → Bool)} (hZ_closed : IsClosed Z)
    (hZ_ne : Z.Nonempty) :
    ∃ g : ↥(compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)) → Z,
      Continuous g ∧ Function.Surjective g := by
  obtain ⟨g, hg_cont, hg_range⟩ :=
    exists_continuous_map_range_eq_of_isClosed_pi_bool hI hZ_closed hZ_ne
  refine ⟨fun x ↦ ⟨g x, hg_range ▸ Set.mem_range_self x⟩, hg_cont.subtype_mk _, fun ⟨z, hz⟩ ↦ ?_⟩
  rw [← hg_range] at hz
  rcases hz with ⟨x, rfl⟩
  exact ⟨x, rfl⟩

end

end CantorCubeSurjection

end TopologicalSpace

/-! ### 3. Parovichenko's surjection and remainder theorem -/

public section

namespace TopologicalSpace

open Cardinal Filter Function Set Topology

universe u

section ParovichenkoTheorem

/-- **Parovichenko's Surjection Theorem**: every nonempty compact Hausdorff space `X` of
topological weight at most `ℵ₁` is a continuous image of `βℕ \ ℕ`. -/
theorem exists_continuous_surjective_natStoneCechRemainder (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X]
    (hw : topologicalWeight X ≤ (Cardinal.aleph.{u} 1)) :
    ∃ f : ↥(compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)) → X,
      Continuous f ∧ Function.Surjective f := by
  let I : Type u := (Cardinal.aleph.{u} 1).ord.ToType
  have hI_card : #I = Cardinal.aleph.{u} 1 := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hI_inf : Cardinal.aleph0.{u} ≤ #I := hI_card ▸ Cardinal.aleph0_le_aleph 1
  have hI_wt : topologicalWeight X ≤ #I := hI_card ▸ hw
  obtain ⟨ι, hι⟩ := exists_isClosedEmbedding_pi_unitInterval_of_le X I hI_inf hI_wt
  let K : Set (I → unitInterval) := Set.range ι
  have hK_closed : IsClosed K := hι.isClosed_range
  let eX : K ≃ₜ X := hι.isEmbedding.toHomeomorph.symm
  let q : ((I × ℕ) → Bool) → (I → unitInterval) := fun φ i ↦
    Descriptive.binaryUnitIntervalMap (Homeomorph.piCurry φ i)
  have hq_cont : Continuous q := continuous_pi fun i ↦
    Descriptive.continuous_binaryUnitIntervalMap.comp
      ((continuous_apply i).comp Homeomorph.piCurry.continuous)
  have hq_surj : Function.Surjective q := fun y ↦ by
    choose β hβ using fun i ↦ Descriptive.surjective_binaryUnitIntervalMap (y i)
    refine ⟨Homeomorph.piCurry.symm β, funext fun i ↦ ?_⟩
    simp [q, hβ i]
  let Z : Set ((I × ℕ) → Bool) := q ⁻¹' K
  have hZ_closed : IsClosed Z := hK_closed.preimage hq_cont
  have hZ_ne : Z.Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨φ₀, hφ₀⟩ := hq_surj (ι x₀)
    exact ⟨φ₀, by change q φ₀ ∈ K; rw [hφ₀]; exact Set.mem_range_self x₀⟩
  have hIN_card : #(I × ℕ) ≤ Cardinal.aleph.{u} 1 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id', hI_card, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact (Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1)
      Cardinal.aleph0_ne_zero).le
  obtain ⟨g, hg_cont, hg_surj⟩ :=
    exists_continuous_surjective_natStoneCechRemainder_of_isClosed_pi_bool hIN_card hZ_closed hZ_ne
  let qZ : Z → K := fun z ↦ ⟨q z.val, z.property⟩
  have hqZ_cont : Continuous qZ := (hq_cont.comp continuous_subtypeVal).subtype_mk _
  have hqZ_surj : Function.Surjective qZ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨φ, rfl⟩ := hq_surj y
    exact ⟨⟨φ, hy⟩, rfl⟩
  refine ⟨eX ∘ qZ ∘ g, eX.continuous.comp (hqZ_cont.comp hg_cont),
    eX.surjective.comp (hqZ_surj.comp hg_surj)⟩

private lemma sum_coinduced_compactification {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X]
    (f : ↥(compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)) → X)
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    ∃ (tY : TopologicalSpace (ℕ ⊕ X)),
      @IsHausdorffCompactification ℕ (ℕ ⊕ X) _ tY Sum.inl ∧
      @SeparableSpace (ℕ ⊕ X) tY ∧
      @Nonempty (@compactificationRemainder ℕ (ℕ ⊕ X) Sum.inl ≃ₜ X) := by
  classical
  let rem := compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)
  let π : StoneCech ℕ → ℕ ⊕ X := fun a ↦
    if h : a ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) then Sum.inl h.choose
    else Sum.inr (f ⟨a, h⟩)
  have hπ_unit : ∀ n : ℕ, π (stoneCechUnit n) = Sum.inl n := fun n ↦ by
    have hex : stoneCechUnit n ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) := Set.mem_range_self n
    simp only [π, hex, ↓reduceDIte]
    exact congrArg Sum.inl (isEmbedding_stoneCechUnit.injective hex.choose_spec)
  have hπ_rem : ∀ a : NatStoneCechRemainder, π a.val = Sum.inr (f a) := fun a ↦ by
    have hnot : ¬ (a.val ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) := a.property
    simp only [π, hnot, ↓reduceDIte]
  have hπ_surj : Function.Surjective π := by
    rintro (n | x)
    · exact ⟨stoneCechUnit n, hπ_unit n⟩
    · obtain ⟨a, rfl⟩ := hf_surj x
      exact ⟨a.val, hπ_rem a⟩
  let tY : TopologicalSpace (ℕ ⊕ X) := TopologicalSpace.coinduced π inferInstance
  let _ : TopologicalSpace (ℕ ⊕ X) := tY
  have hπ_cont : Continuous π := continuous_coinduced_rng
  have hY_compact : CompactSpace (ℕ ⊕ X) := by
    rw [← isCompact_univ_iff, ← Set.range_eq_univ.mpr hπ_surj]
    exact isCompact_range hπ_cont
  have hπ_closed : IsClosedMap π := by
    intro C hC
    rw [isClosed_coinduced]
    let A : Set NatStoneCechRemainder := Subtype.val ⁻¹' C
    have hA_compact : IsCompact A := (hC.preimage continuous_subtypeVal).isCompact
    have hfA_closed : IsClosed (f '' A) := (hA_compact.image hf_cont).isClosed
    have hD_closed : IsClosed (Subtype.val '' (f ⁻¹' (f '' A))) :=
      isClosed_compactificationRemainder_stoneCechUnit_nat.isClosedEmbedding_subtypeVal.isClosedMap
        _ (hfA_closed.preimage hf_cont)
    have hpre_eq : π ⁻¹' (π '' C) = C ∪ (Subtype.val '' (f ⁻¹' (f '' A))) := by
      ext a
      constructor
      · rintro ⟨c, hcC, hca⟩
        by_cases hc : c ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)
        · rcases hc with ⟨n, rfl⟩
          rw [hπ_unit n] at hca
          have ha_eq : a = stoneCechUnit n := by
            by_cases ha : a ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)
            · rcases ha with ⟨m, rfl⟩
              rw [hπ_unit m] at hca
              exact congrArg stoneCechUnit (Sum.inl.inj hca.symm)
            · have ha_rem : a ∈ rem := ha
              rw [hπ_rem ⟨a, ha_rem⟩] at hca
              exact False.elim (Sum.inl_ne_inr hca)
          exact Or.inl (ha_eq ▸ hcC)
        · have hc_rem : c ∈ rem := hc
          have ha_not : a ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) := by
            intro ⟨m, hm⟩
            rw [← hm, hπ_unit m, hπ_rem ⟨c, hc_rem⟩] at hca
            exact Sum.inr_ne_inl hca
          have ha_rem : a ∈ rem := ha_not
          have hfeq : f ⟨c, hc_rem⟩ = f ⟨a, ha_rem⟩ := by
            rw [hπ_rem ⟨c, hc_rem⟩, hπ_rem ⟨a, ha_rem⟩] at hca
            exact Sum.inr.inj hca
          refine Or.inr ⟨⟨a, ha_rem⟩, ?_, rfl⟩
          exact ⟨⟨c, hc_rem⟩, hcC, hfeq⟩
      · rintro (haC | ⟨⟨a', ha'⟩, ha'pre, rfl⟩)
        · exact ⟨a, haC, rfl⟩
        · rcases ha'pre with ⟨c, hcC, hfc⟩
          exact ⟨c.val, hcC, (hπ_rem c).trans (congrArg Sum.inr hfc |>.trans
              (hπ_rem ⟨a', ha'⟩).symm)⟩
    rw [hpre_eq]
    exact hC.union hD_closed
  have hpre_inl_singleton : ∀ n : ℕ, π ⁻¹' ({Sum.inl n} : Set (ℕ ⊕ X)) = {stoneCechUnit n} := by
    intro n
    ext a
    constructor
    · intro ha
      by_cases h : a ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)
      · rcases h with ⟨m, rfl⟩
        rw [Set.mem_preimage, hπ_unit m, Set.mem_singleton_iff] at ha
        exact congrArg stoneCechUnit (Sum.inl.inj ha)
      · have ha_rem : a ∈ rem := h
        change π a = Sum.inl n at ha
        rw [hπ_rem ⟨a, ha_rem⟩] at ha
        exact False.elim (Sum.inr_ne_inl ha)
    · rintro rfl
      exact hπ_unit n
  have hpre_singleton_closed : ∀ y : ℕ ⊕ X, IsClosed (π ⁻¹' {y}) := by
    rintro (n | x)
    · rw [hpre_inl_singleton n]
      exact isClosed_singleton
    · have hpre : π ⁻¹' ({Sum.inr x} : Set (ℕ ⊕ X)) = Subtype.val '' (f ⁻¹' {x}) := by
        ext a
        constructor
        · intro ha
          have ha_not : a ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) := by
            rintro ⟨n, rfl⟩
            change π (stoneCechUnit n) = Sum.inr x at ha
            rw [hπ_unit n] at ha
            exact Sum.inl_ne_inr ha
          refine ⟨⟨a, ha_not⟩, ?_, rfl⟩
          change π a = Sum.inr x at ha
          rw [hπ_rem ⟨a, ha_not⟩] at ha
          exact Sum.inr.inj ha
        · rintro ⟨a', ha', rfl⟩
          change π a'.val = Sum.inr x
          rw [hπ_rem a']
          exact congrArg Sum.inr ha'
      rw [hpre]
      have hemb_rem :=
        isClosed_compactificationRemainder_stoneCechUnit_nat.isClosedEmbedding_subtypeVal
      exact hemb_rem.isClosedMap _ (isClosed_singleton.preimage hf_cont)
  have hY_t2 : T2Space (ℕ ⊕ X) := by
    refine ⟨fun y₁ y₂ hne ↦ ?_⟩
    have hdisj : Disjoint (π ⁻¹' {y₁}) (π ⁻¹' {y₂}) :=
      Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne (ha₁.symm.trans ha₂)
    obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hsub₁, hsub₂, hWdisj⟩ :=
      normal_separation (hpre_singleton_closed y₁) (hpre_singleton_closed y₂) hdisj
    refine ⟨(π '' W₁ᶜ)ᶜ, (π '' W₂ᶜ)ᶜ,
      (hπ_closed _ hW₁_open.isClosed_compl).isOpen_compl,
      (hπ_closed _ hW₂_open.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨a, haW₁, rfl⟩
      exact haW₁ (hsub₁ rfl)
    · rintro ⟨a, haW₂, rfl⟩
      exact haW₂ (hsub₂ rfl)
    · rw [Set.disjoint_compl_left_iff_subset]
      intro y hy
      obtain ⟨a, rfl⟩ := hπ_surj y
      by_cases ha₁ : a ∈ W₁
      · exact False.elim (hy ⟨a, fun ha₂ ↦ Set.disjoint_left.mp hWdisj ha₁ ha₂, rfl⟩)
      · exact ⟨a, ha₁, rfl⟩
  have h_open_inl_singleton : ∀ n : ℕ, IsOpen ({Sum.inl n} : Set (ℕ ⊕ X)) := by
    intro n
    rw [isOpen_coinduced, hpre_inl_singleton n]
    exact (isClopen_singleton_stoneCechUnit_nat n).isOpen
  have hinl_dense : DenseRange (Sum.inl : ℕ → ℕ ⊕ X) := by
    have hcomp : (Sum.inl : ℕ → ℕ ⊕ X) = π ∘ stoneCechUnit := funext fun n ↦ (hπ_unit n).symm
    rw [hcomp]
    exact hπ_surj.denseRange.comp denseRange_stoneCechUnit hπ_cont
  have hinl_emb : IsEmbedding (Sum.inl : ℕ → ℕ ⊕ X) := by
    refine ⟨⟨TopologicalSpace.ext_iff.mpr fun S ↦ ?_⟩, Sum.inl_injective⟩
    simp only [isOpen_induced_iff, isOpen_discrete, true_iff]
    refine ⟨Sum.inl '' S, ?_, Set.preimage_image_eq S Sum.inl_injective⟩
    rw [← Set.biUnion_of_singleton S, Set.image_iUnion₂]
    exact isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ by
      simpa using h_open_inl_singleton n
  have hY_compactification : IsHausdorffCompactification (Sum.inl : ℕ → ℕ ⊕ X) :=
    ⟨hY_compact, hY_t2, ⟨⟨hinl_emb.isInducing, hinl_dense⟩, hinl_emb.injective⟩⟩
  have hY_sep : SeparableSpace (ℕ ⊕ X) := SeparableSpace.of_denseRange Sum.inl hinl_dense
  have hinr_cont : Continuous (Sum.inr : X → ℕ ⊕ X) := by
    have hquot : Topology.IsQuotientMap f := .of_surjective_continuous hf_surj hf_cont
    rw [hquot.continuous_iff]
    have hcomp : (Sum.inr : X → ℕ ⊕ X) ∘ f = π ∘ Subtype.val := funext fun a ↦ (hπ_rem a).symm
    rw [hcomp]
    exact hπ_cont.comp continuous_subtypeVal
  let toRem : X → compactificationRemainder (Sum.inl : ℕ → ℕ ⊕ X) := fun x ↦
    ⟨Sum.inr x, by simp⟩
  have htoRem_bij : Function.Bijective toRem := by
    refine ⟨fun x₁ x₂ h ↦ Sum.inr.inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ ?_⟩
    rcases y with n | x
    · exact False.elim (hy (Set.mem_range_self n))
    · exact ⟨x, rfl⟩
  let e : X ≃ₜ compactificationRemainder (Sum.inl : ℕ → ℕ ⊕ X) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toRem htoRem_bij)
      (hinr_cont.subtype_mk _)
  exact ⟨tY, hY_compactification, hY_sep, ⟨e.symm⟩⟩

/-- **Chandrasekhara Rao / Aull--Thron Quotient Compactification**: every compact Hausdorff space
`X` that is a continuous image of `βℕ \ ℕ` is homeomorphic to the remainder of a separable
Hausdorff compactification of `ℕ`. -/
theorem exists_nat_compactification_remainder_homeomorph {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X]
    (f : ↥(compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ)) → X)
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (ι : ℕ → Y),
      IsHausdorffCompactification ι ∧ SeparableSpace Y ∧
        Nonempty (compactificationRemainder ι ≃ₜ X) := by
  obtain ⟨tY, hι, hsep, he⟩ := sum_coinduced_compactification f hf_cont hf_surj
  exact ⟨ℕ ⊕ X, tY, Sum.inl, hι, hsep, he⟩

/-- **Parovichenko's Remainder Theorem**: every nonempty compact Hausdorff space `X` of
topological weight at most `ℵ₁` is homeomorphic to the remainder of a Hausdorff compactification
of the discrete natural numbers `ℕ`. -/
theorem parovichenko_remainder_nat (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X]
    (hw : topologicalWeight X ≤ (Cardinal.aleph.{u} 1)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (ι : ℕ → Y),
      IsHausdorffCompactification ι ∧ Nonempty (compactificationRemainder ι ≃ₜ X) := by
  obtain ⟨f, hf_cont, hf_surj⟩ := exists_continuous_surjective_natStoneCechRemainder X hw
  obtain ⟨Y, tY, ι, hι, -, he⟩ :=
    exists_nat_compactification_remainder_homeomorph f hf_cont hf_surj
  exact ⟨Y, tY, ι, hι, he⟩

/-- Every infinite compact Hausdorff space `X` of topological weight at most `ℵ₁` yields a
separable, compact, Hausdorff, Tychonoff, infinite space `Y` of the same cardinality `#Y = #X`. -/
theorem exists_separable_compact_t2_cardinalMk_eq_of_weight_le_aleph1 (X : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    (hw : topologicalWeight X ≤ (Cardinal.aleph.{u} 1)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : T35Space Y) (_ : SeparableSpace Y) (_ : Infinite Y), #Y = #X := by
  obtain ⟨f, hf_cont, hf_surj⟩ := exists_continuous_surjective_natStoneCechRemainder X hw
  obtain ⟨tY, hι, hsep, -⟩ := sum_coinduced_compactification f hf_cont hf_surj
  let _ : TopologicalSpace (ℕ ⊕ X) := tY
  have hcomp : CompactSpace (ℕ ⊕ X) := hι.compactSpace
  have ht2 : T2Space (ℕ ⊕ X) := hι.t2Space
  have ht35 : T35Space (ℕ ⊕ X) := inferInstance
  have hinf : Infinite (ℕ ⊕ X) := Infinite.of_injective Sum.inr Sum.inr_injective
  have hcard : #(ℕ ⊕ X) = #X := by
    rw [Cardinal.mk_sum, Cardinal.lift_id', Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.add_eq_right (Cardinal.aleph0_le_mk X) (Cardinal.aleph0_le_mk X)
  exact ⟨ℕ ⊕ X, tY, hcomp, ht2, ht35, hsep, hinf, hcard⟩

end ParovichenkoTheorem

/-! ### 4. Positive witnesses and cardinal sharpness counterexamples -/

section WitnessesAndSharpness

/-- Positive metrizable witness: the closed unit interval `[0, 1]` (`unitInterval`) is
homeomorphic to the remainder of a Hausdorff compactification of `ℕ`. -/
theorem parovichenko_remainder_nat_unitInterval :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (ι : ℕ → Y),
      IsHausdorffCompactification ι ∧
        Nonempty (compactificationRemainder ι ≃ₜ unitInterval) := by
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis unitInterval
  have hw : topologicalWeight unitInterval ≤ Cardinal.aleph.{0} 1 :=
    (topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
      ((Cardinal.le_aleph0_iff_set_countable.mpr hBcnt).trans (Cardinal.aleph0_le_aleph 1))
  exact parovichenko_remainder_nat unitInterval hw

/-- Positive zero-dimensional witness: the Cantor space `ℕ → Bool` is homeomorphic to the
remainder of a Hausdorff compactification of `ℕ`. -/
theorem parovichenko_remainder_nat_cantorSpace :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (ι : ℕ → Y),
      IsHausdorffCompactification ι ∧
        Nonempty (compactificationRemainder ι ≃ₜ (ℕ → Bool)) := by
  have hw : topologicalWeight (ℕ → Bool) ≤ Cardinal.aleph.{0} 1 :=
    (topologicalWeight_pi_bool_le_of_infinite ℕ).trans (by simp)
  exact parovichenko_remainder_nat (ℕ → Bool) hw

/-- Positive uncountable witness: the weight-`ℵ₁` Cantor cube
`(Cardinal.aleph 1).ord.ToType → Bool` is homeomorphic to the remainder of a Hausdorff
compactification of `ℕ`. -/
theorem parovichenko_remainder_nat_cantorCube :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (ι : ℕ → Y),
      IsHausdorffCompactification ι ∧
        Nonempty (compactificationRemainder ι ≃ₜ ((Cardinal.aleph.{0} 1).ord.ToType → Bool)) := by
  let I := (Cardinal.aleph.{0} 1).ord.ToType
  have hI_card : #I = Cardinal.aleph.{0} 1 := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have : Infinite I := Cardinal.infinite_iff.mpr (hI_card ▸ Cardinal.aleph0_le_aleph 1)
  have hw : topologicalWeight (I → Bool) ≤ Cardinal.aleph.{0} 1 :=
    (topologicalWeight_pi_bool_le_of_infinite I).trans_eq hI_card
  exact parovichenko_remainder_nat (I → Bool) hw

/-- Cardinal bound on continuous (or arbitrary) images of `NatStoneCechRemainder`: every
surjective image `X` of `NatStoneCechRemainder` satisfies `#X ≤ 2 ^ 𝔠`. -/
theorem cardinalMk_le_two_power_continuum_of_surjective_natStoneCechRemainder {X : Type u}
    (f : NatStoneCechRemainder → X) (hf : Function.Surjective f) :
    #X ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) := by
  have hlift : Cardinal.lift.{0, u} #X ≤ Cardinal.lift.{u, 0} #NatStoneCechRemainder :=
    Cardinal.lift_mk_le_lift_mk_of_surjective hf
  have hle : Cardinal.lift.{0, u} #X ≤
      Cardinal.lift.{u, 0} ((2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0})) :=
    hlift.trans (Cardinal.lift_le.mpr cardinalMk_natStoneCechRemainder_le)
  simpa [Cardinal.lift_two_power, Cardinal.lift_continuum] using hle

/-- Cardinal bound on remainders of Hausdorff compactifications of `ℕ`: for every Hausdorff
compactification `(Y, ι)` of `ℕ`, `#(compactificationRemainder ι) ≤ 2 ^ 𝔠`. -/
theorem cardinalMk_remainder_nat_le {Y : Type u} [TopologicalSpace Y] {ι : ℕ → Y}
    (hι : IsHausdorffCompactification ι) :
    #(compactificationRemainder ι) ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) := by
  have h1 : Cardinal.lift.{0, u} #(compactificationRemainder ι) ≤ Cardinal.lift.{0, u} #Y :=
    Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective Subtype.val_injective)
  have h2 := hι.lift_cardinalMk_le
  have h3 : Cardinal.lift.{0, u} #(compactificationRemainder ι) ≤
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ Cardinal.lift.{u, 0} #ℕ) := h1.trans h2
  simpa [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0] using h3

private lemma mk_set_cantor_bool :
    #(Set (ℕ → Bool) → Bool) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0})) := by
  have hcantor : #(ℕ → Bool) = (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_set, hcantor,
    Cardinal.lift_id', Cardinal.lift_id]

/-- Sharpness witness: the compact Hausdorff Cantor cube `Set (ℕ → Bool) → Bool` has cardinality
`2 ^ (2 ^ 𝔠) > 2 ^ 𝔠` and therefore admits no surjection from `βℕ \ ℕ`. -/
theorem not_exists_surjective_natStoneCechRemainder_set_cantor :
    ¬ ∃ f : NatStoneCechRemainder → (Set (ℕ → Bool) → Bool), Function.Surjective f := by
  rintro ⟨f, hf⟩
  have hle := cardinalMk_le_two_power_continuum_of_surjective_natStoneCechRemainder f hf
  rw [mk_set_cantor_bool] at hle
  exact not_le_of_gt (Cardinal.cantor ((2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}))) hle

/-- Sharpness witness: the compact Hausdorff Cantor cube `Set (ℕ → Bool) → Bool` is not
homeomorphic to the remainder of any Hausdorff compactification of `ℕ`. -/
theorem not_exists_nat_compactification_remainder_set_cantor :
    ¬ ∃ (Y : Type) (_ : TopologicalSpace Y) (ι : ℕ → Y),
      IsHausdorffCompactification ι ∧
        Nonempty (compactificationRemainder ι ≃ₜ (Set (ℕ → Bool) → Bool)) := by
  rintro ⟨Y, _, ι, hι, ⟨e⟩⟩
  have hle := (Cardinal.mk_congr e.toEquiv).symm.trans_le (cardinalMk_remainder_nat_le hι)
  rw [mk_set_cantor_bool] at hle
  exact not_le_of_gt (Cardinal.cantor ((2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}))) hle

/-- Sharpness of the weight bound `w(X) ≤ ℵ₁`: in ZFC, `Set (ℕ → Bool) → Bool` satisfies
`ℵ₁ < topologicalWeight (Set (ℕ → Bool) → Bool)`. -/
theorem aleph_one_lt_topologicalWeight_set_cantor :
    Cardinal.aleph.{0} 1 < topologicalWeight (Set (ℕ → Bool) → Bool) := by
  by_contra hle
  rw [not_lt] at hle
  have hcont : Cardinal.aleph.{0} 1 ≤ (𝔠 : Cardinal.{0}) :=
    Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_continuum
  have hpow : (2 : Cardinal.{0}) ^ topologicalWeight (Set (ℕ → Bool) → Bool) ≤
      (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) :=
    Cardinal.power_le_power_left (by norm_num) (hle.trans hcont)
  have hcard := (cardinalMk_le_two_power_topologicalWeight (Set (ℕ → Bool) → Bool)).trans hpow
  rw [mk_set_cantor_bool] at hcard
  exact not_le_of_gt (Cardinal.cantor ((2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}))) hcard

/-- Sharpness witness on `Set (Set (ℕ → Bool)) → Bool`: this compact Hausdorff Cantor cube is
likewise not homeomorphic to the remainder of any Hausdorff compactification of `ℕ`. -/
theorem not_exists_nat_compactification_remainder_powerset_cantor :
    ¬ ∃ (Y : Type) (_ : TopologicalSpace Y) (ι : ℕ → Y),
      IsHausdorffCompactification ι ∧
        Nonempty (compactificationRemainder ι ≃ₜ (Set (Set (ℕ → Bool)) → Bool)) := by
  rintro ⟨Y, _, ι, hι, ⟨e⟩⟩
  have hle := (Cardinal.mk_congr e.toEquiv).symm.trans_le (cardinalMk_remainder_nat_le hι)
  have hgt : (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) < #(Set (Set (ℕ → Bool)) → Bool) := by
    have hcantor : #(ℕ → Bool) = (𝔠 : Cardinal.{0}) := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
        Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_set, Cardinal.mk_set, hcantor,
      Cardinal.lift_id', Cardinal.lift_id]
    exact (Cardinal.cantor ((2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}))).trans
      (Cardinal.cantor ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}))))
  exact not_le_of_gt hgt hle

end WitnessesAndSharpness

end TopologicalSpace
