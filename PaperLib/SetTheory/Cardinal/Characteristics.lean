module

public import PaperLib.Order.Filter.Character.Uniform
public import PaperLib.SetTheory.Cardinal.IndependentFamily
public import PaperLib.SetTheory.Cardinal.WeakPower
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Cardinal Characteristics of the Continuum: $\mathfrak{p}$ and $\mathfrak{h}$

This module develops, under standard Lean axioms, the classical theory of the pseudointersection
number $\mathfrak{p}$ (`PaperLib.Cardinal.pseudointersectionNumber`, imported from
`PaperLib.Order.Filter.Character.Uniform`) and the distributivity number $\mathfrak{h}$
(`Cardinal.distributivityNumber`):

1. **SFIP and pseudointersections**: monotonicity, range characterizations, countable infinite
   pseudointersection existence (`Set.exists_isPseudointersection_of_countable`), and ultrafilter
   obstructions (`Set.hasStrongFiniteIntersection_hyperfilter_nat`,
   `Set.not_exists_isPseudointersection_hyperfilter_nat`) on
   `PaperLib.Set.HasStrongFiniteIntersection` and `PaperLib.Set.IsPseudointersection`.
2. **Almost dense open families on $[M]^\omega$**: `Set.IsAlmostDense`,
   `Set.IsAlmostDownwardClosed`, `Set.IsAlmostDenseOpen`, positive and negative witnesses, and
   relativized $([M]^\omega, \subseteq^*)$ intersection for $< \mathfrak{h}$ dense open families
   (`Set.IsAlmostDenseOpen.nonempty_iInter_of_lt_distributivityNumber`).
3. **Bounds and continuum exponentiation**: attainment and `< 𝔭` pseudointersection principles for
   $\mathfrak{p}$ (`Cardinal.exists_eq_pseudointersectionNumber`,
   `Cardinal.forall_exists_isPseudointersection_of_lt_pseudointersectionNumber`), well-definedness
   and attainment for $\mathfrak{h}$, $\aleph_1 \le \mathfrak{p} \le \mathfrak{h} \le \mathfrak{c}$,
   $2^\nu \le \mathfrak{c}$ ($\nu < \mathfrak{p}$) via Hausdorff's independent family theorem,
   $\mathfrak{c}^\nu = \mathfrak{c}$ ($0 < \nu < \mathfrak{p}$),
   $\mathfrak{c}^{<\mathfrak{p}} = \mathfrak{c}$, and $\mathfrak{p} \le \mathrm{cf}(\mathfrak{c})$.

## Main declarations

- `Set.HasStrongFiniteIntersection.mono`, `Set.HasStrongFiniteIntersection.infinite_of_mem`,
  `Set.hasStrongFiniteIntersection_range_iff`, `Set.IsPseudointersection.finite_sdiff`,
  `Set.IsPseudointersection.mono`, `Set.IsPseudointersection.hasStrongFiniteIntersection`,
  `Set.exists_isPseudointersection_of_countable`,
  `Set.hasStrongFiniteIntersection_hyperfilter_nat`,
  `Set.not_exists_isPseudointersection_hyperfilter_nat`
- `Cardinal.exists_eq_pseudointersectionNumber`,
  `Cardinal.pseudointersectionNumber_le_of_hasStrongFiniteIntersection`,
  `Cardinal.forall_exists_isPseudointersection_of_lt_pseudointersectionNumber`,
  `Cardinal.exists_isPseudointersection_range_of_lt_pseudointersectionNumber`,
  `Cardinal.aleph0_lt_pseudointersectionNumber`
- `Set.IsAlmostDense`, `Set.IsAlmostDownwardClosed`, `Set.IsAlmostDenseOpen`,
  `Cardinal.distributivityNumber`, `Cardinal.exists_eq_distributivityNumber`,
  `Cardinal.distributivityNumber_le_continuum`,
  `Set.IsAlmostDenseOpen.exists_subset_infinite_forall_mem_of_lt_distributivityNumber`,
  `Set.IsAlmostDenseOpen.nonempty_iInter_of_lt_distributivityNumber`
- `Cardinal.pseudointersectionNumber_le_distributivityNumber`,
  `Cardinal.aleph_one_le_distributivityNumber`, `Cardinal.aleph0_lt_distributivityNumber`,
  `Cardinal.two_pow_le_continuum_of_lt_pseudointersectionNumber`,
  `Cardinal.continuum_power_le_of_lt_pseudointersectionNumber`,
  `Cardinal.continuum_power_eq_of_lt_pseudointersectionNumber`,
  `Cardinal.continuum_powerlt_pseudointersectionNumber`,
  `Cardinal.power_le_continuum_of_le_continuum_of_lt_pseudointersectionNumber`,
  `Cardinal.power_le_continuum_of_lt_continuum_of_lt_pseudointersectionNumber`,
  `Cardinal.powerlt_le_continuum_of_le_continuum_of_le_pseudointersectionNumber`,
  `Cardinal.powerlt_pseudointersectionNumber_le_continuum_of_lt_continuum`,
  `Cardinal.pseudointersectionNumber_le_cof_continuum`

## References

* Vinicius de Oliveira Rodrigues, Paul Jan Szeptycki, Artur Hideyuki Tomita, *Countable
  compactness in powers of topological groups and Ramsey theoretic variations of compactness*,
  arXiv:2608.08943 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set Filter
open scoped Cardinal

universe u

section Helpers

private lemma infinite_biInter_finset_of_finite_sdiff {P : Set ℕ} (hP : P.Infinite)
    {G : Finset (Set ℕ)} (hfin : ∀ A ∈ G, (P \ A).Finite) : (⋂ A ∈ G, A).Infinite := by
  have hsub : P \ (⋂ A ∈ G, A) ⊆ ⋃ A ∈ G, (P \ A) := by
    intro x ⟨hxP, hxI⟩
    simp only [mem_iInter, not_forall] at hxI
    obtain ⟨A, hAG, hxA⟩ := hxI
    exact mem_biUnion hAG ⟨hxP, hxA⟩
  have hdiff : (P \ (⋂ A ∈ G, A)).Finite :=
    (G.finite_toSet.biUnion fun A hA ↦ hfin A hA).subset hsub
  exact (hP.inter_of_finite_sdiff hdiff).mono inter_subset_right

private lemma infinite_mod_two_eq (r : ℕ) (hr : r < 2) :
    ({k : ℕ | k % 2 = r} : Set ℕ).Infinite := by
  let g : ℕ → ℕ := fun n ↦ 2 * n + r
  have hg : Injective g := fun m n h ↦ by dsimp [g] at h; omega
  exact (infinite_range_of_injective hg).mono
    (by rintro _ ⟨n, rfl⟩; simp [g, Nat.mod_eq_of_lt hr])

private lemma exists_infinite_disjoint_union_eq {S : Set ℕ} (hS : S.Infinite) :
    ∃ S₀ S₁ : Set ℕ, S₀ ⊆ S ∧ S₁ ⊆ S ∧ Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = S ∧
      S₀.Infinite ∧ S₁.Infinite := by
  have hcard : #S = #ℕ := le_antisymm (Cardinal.mk_set_le S)
    (by rw [Cardinal.mk_nat]; exact Cardinal.infinite_iff.mp hS.to_subtype)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let f : ℕ → ℕ := fun k ↦ (e.symm k).val
  have hf_inj : Injective f := fun a b hab ↦ e.symm.injective (Subtype.ext hab)
  refine ⟨f '' {k : ℕ | k % 2 = 0}, f '' {k : ℕ | k % 2 = 1},
    fun _ ⟨k, _, hk⟩ ↦ hk ▸ (e.symm k).property, fun _ ⟨k, _, hk⟩ ↦ hk ▸
        (e.symm k).property, ?_, ?_,
    (infinite_mod_two_eq 0 (by decide)).image hf_inj.injOn,
    (infinite_mod_two_eq 1 (by decide)).image hf_inj.injOn⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩
    have hkeq : k₁ = k₂ := hf_inj heq.symm
    subst hkeq
    simp only [mem_ofPred_eq] at hk₁ hk₂
    omega
  · ext n
    refine ⟨fun h ↦ by rcases h with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> exact
        (e.symm k).property, fun hn ↦ ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (e ⟨n, hn⟩) with hmod | hmod
    · exact Or.inl ⟨e ⟨n, hn⟩, hmod, by simp [f]⟩
    · exact Or.inr ⟨e ⟨n, hn⟩, hmod, by simp [f]⟩

end Helpers

/-! ### Strong Finite Intersection Property and Pseudointersections -/

namespace Set

section Pseudointersections

/-- The strong finite intersection property is downward closed under inclusion of families. -/
theorem HasStrongFiniteIntersection.mono {ℱ₁ ℱ₂ : Set (Set ℕ)}
    (hℱ₂ : PaperLib.Set.HasStrongFiniteIntersection ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) :
    PaperLib.Set.HasStrongFiniteIntersection ℱ₁ :=
  fun G hG ↦ hℱ₂ G (hG.trans hsub)

/-- Every member of a family with the strong finite intersection property is infinite. -/
theorem HasStrongFiniteIntersection.infinite_of_mem {ℱ : Set (Set ℕ)}
    (hℱ : PaperLib.Set.HasStrongFiniteIntersection ℱ) {A : Set ℕ} (hA : A ∈ ℱ) :
    A.Infinite := by
  simpa using hℱ {A} (by simpa using hA)

/-- The empty family of subsets of $\mathbb{N}$ vacuously has
`PaperLib.Set.HasStrongFiniteIntersection`. -/
theorem hasStrongFiniteIntersection_empty :
    PaperLib.Set.HasStrongFiniteIntersection (∅ : Set (Set ℕ)) := by
  intro G hG
  obtain rfl : G = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hG)
  simpa using infinite_univ

/-- Characterization of `PaperLib.Set.HasStrongFiniteIntersection` for `Set.range A` in terms of
finite index subsets. -/
theorem hasStrongFiniteIntersection_range_iff {ι : Type*} (A : ι → Set ℕ) :
    PaperLib.Set.HasStrongFiniteIntersection (range A) ↔
      ∀ I : Finset ι, (⋂ i ∈ I, A i).Infinite := by
  classical
  refine ⟨fun h I ↦ ?_, fun h G hG ↦ ?_⟩
  · have hsub : ((I.image A : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ range A := fun B hB ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨i, -, rfl⟩
      exact mem_range_self i
    have heq : (⋂ i ∈ I, A i) = ⋂ B ∈ I.image A, B := by
      ext x
      simp only [mem_iInter, Finset.mem_image]
      exact ⟨fun hx B ⟨i, hi, hBi⟩ ↦ hBi ▸ hx i hi, fun hx i hi ↦ hx (A i) ⟨i, hi, rfl⟩⟩
    exact heq ▸ h (I.image A) hsub
  · choose idx hidx using fun B : G ↦ hG B.property
    let I : Finset ι := G.attach.image idx
    have heq : (⋂ B ∈ G, B) = ⋂ i ∈ I, A i := by
      ext x
      simp only [mem_iInter]
      refine ⟨fun hx i hi ↦ ?_, fun hx B hBG ↦ ?_⟩
      · rcases Finset.mem_image.mp hi with ⟨⟨B, hBG⟩, -, rfl⟩
        exact (hidx ⟨B, hBG⟩).symm ▸ hx B hBG
      · have hB_eq : A (idx ⟨B, hBG⟩) = B := hidx ⟨B, hBG⟩
        exact hB_eq ▸
          hx (idx ⟨B, hBG⟩) (Finset.mem_image_of_mem idx (Finset.mem_attach G ⟨B, hBG⟩))
    exact heq ▸ h I

/-- If $P$ is a pseudointersection of $\mathcal{F}$ and $A \in \mathcal{F}$, then $P \setminus A$
is finite. -/
theorem IsPseudointersection.finite_sdiff {P : Set ℕ} {ℱ : Set (Set ℕ)}
    (h : PaperLib.Set.IsPseudointersection P ℱ) {A : Set ℕ} (hA : A ∈ ℱ) : (P \ A).Finite :=
  h A hA

/-- Pseudointersections are downward closed under inclusion of families. -/
theorem IsPseudointersection.mono {P : Set ℕ} {ℱ₁ ℱ₂ : Set (Set ℕ)}
    (h : PaperLib.Set.IsPseudointersection P ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) :
    PaperLib.Set.IsPseudointersection P ℱ₁ :=
  fun A hA ↦ h A (hsub hA)

/-- Range characterization of `PaperLib.Set.IsPseudointersection`. -/
@[grind =]
theorem isPseudointersection_range_iff {ι : Type*} {P : Set ℕ} {A : ι → Set ℕ} :
    PaperLib.Set.IsPseudointersection P (range A) ↔ ∀ i, (P \ A i).Finite := by
  simp only [PaperLib.Set.isPseudointersection_iff, mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Every family admitting an infinite pseudointersection satisfies
`PaperLib.Set.HasStrongFiniteIntersection`. -/
theorem IsPseudointersection.hasStrongFiniteIntersection {P : Set ℕ} {ℱ : Set (Set ℕ)}
    (hP : P.Infinite) (h : PaperLib.Set.IsPseudointersection P ℱ) :
    PaperLib.Set.HasStrongFiniteIntersection ℱ :=
  fun _ hG ↦ infinite_biInter_finset_of_finite_sdiff hP fun A hA ↦ h A (hG hA)

/-- Positive witness: `Set.univ` is a pseudointersection of `∅`. -/
theorem isPseudointersection_univ_empty :
    PaperLib.Set.IsPseudointersection Set.univ (∅ : Set (Set ℕ)) :=
  fun _ hA ↦ (notMem_empty _ hA).elim

/-- Positive witness: every countable family $\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ with
`PaperLib.Set.HasStrongFiniteIntersection` admits an infinite pseudointersection. -/
theorem exists_isPseudointersection_of_countable {ℱ : Set (Set ℕ)}
    (hℱ : PaperLib.Set.HasStrongFiniteIntersection ℱ) (hcnt : ℱ.Countable) :
    ∃ P : Set ℕ, P.Infinite ∧ PaperLib.Set.IsPseudointersection P ℱ := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Set.univ, infinite_univ, isPseudointersection_univ_empty⟩
  · have : Nonempty ℱ := hne.to_subtype
    have : Countable ℱ := hcnt.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_nat ℱ
    let f : ℕ → Set ℕ := fun n ↦ (g n).val
    have hS_inf : ∀ n : ℕ, (⋂ k ∈ Finset.range (n + 1), f k).Infinite := fun n ↦ by
      have hsub : (((Finset.range (n + 1)).image f : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ ℱ := by
        intro A hA
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨k, -, rfl⟩
        exact (g k).property
      have heq : (⋂ k ∈ Finset.range (n + 1), f k) =
          ⋂ A ∈ (Finset.range (n + 1)).image f, A := by
        ext x
        simp only [mem_iInter, Finset.mem_image]
        exact ⟨fun hx A ⟨k, hk, hAk⟩ ↦ hAk ▸ hx k hk, fun hx k hk ↦ hx (f k) ⟨k, hk, rfl⟩⟩
      exact heq ▸ hℱ _ hsub
    have hex : ∀ n b : ℕ, ∃ m ∈ ⋂ k ∈ Finset.range (n + 1), f k, b < m := fun n b ↦
      let ⟨m, hm, hm_not⟩ := (hS_inf n).exists_notMem_finite (finite_le_nat b)
      ⟨m, hm, Nat.lt_of_not_ge hm_not⟩
    let p : ℕ → ℕ := Nat.rec (hS_inf 0).nonempty.some fun n prev ↦ (hex (n + 1) prev).choose
    have hp_mem : ∀ n : ℕ, p n ∈ ⋂ k ∈ Finset.range (n + 1), f k := fun n ↦ by
      cases n with
      | zero => exact (hS_inf 0).nonempty.some_mem
      | succ m => exact (hex (m + 1) (p m)).choose_spec.1
    refine ⟨range p, infinite_range_of_injective
      (strictMono_nat_of_lt_succ fun n ↦ (hex (n + 1) (p n)).choose_spec.2).injective,
      fun A hA ↦ ?_⟩
    obtain ⟨k, hk⟩ := hg ⟨A, hA⟩
    have hAk : f k = A := congrArg Subtype.val hk
    refine ((Finset.range k).finite_toSet.image p).subset ?_
    rintro x ⟨⟨n, rfl⟩, hxA⟩
    refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    by_contra! hkn
    exact hxA (hAk ▸ mem_iInter₂.mp (hp_mem n) k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))

/-- Negative witness: `{∅}` does not satisfy `PaperLib.Set.HasStrongFiniteIntersection`. -/
theorem not_hasStrongFiniteIntersection_singleton_empty :
    ¬ PaperLib.Set.HasStrongFiniteIntersection ({∅} : Set (Set ℕ)) :=
  fun h ↦ (HasStrongFiniteIntersection.infinite_of_mem h (mem_singleton ∅)) finite_empty

/-- Negative witness: no singleton `{F}` of a finite set $F \subseteq \mathbb{N}$ satisfies
`PaperLib.Set.HasStrongFiniteIntersection`. -/
theorem not_hasStrongFiniteIntersection_singleton_finite {F : Set ℕ} (hF : F.Finite) :
    ¬ PaperLib.Set.HasStrongFiniteIntersection ({F} : Set (Set ℕ)) :=
  fun h ↦ (HasStrongFiniteIntersection.infinite_of_mem h (mem_singleton F)) hF

/-- Every free ultrafilter on $\mathbb{N}$ satisfies
`PaperLib.Set.HasStrongFiniteIntersection`. -/
theorem hasStrongFiniteIntersection_ultrafilter_of_le_cofinite {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    PaperLib.Set.HasStrongFiniteIntersection ({s : Set ℕ | s ∈ U} : Set (Set ℕ)) := by
  intro G hG hfin
  have hmem : (⋂ A ∈ G, A) ∈ U := (Filter.biInter_finset_mem G).mpr fun A hA ↦ hG hA
  exact Ultrafilter.compl_notMem_iff.mpr hmem (hU hfin.compl_mem_cofinite)

/-- No ultrafilter on $\mathbb{N}$ admits an infinite pseudointersection. -/
theorem not_exists_isPseudointersection_ultrafilter (U : Ultrafilter ℕ) :
    ¬ ∃ P : Set ℕ, P.Infinite ∧
      PaperLib.Set.IsPseudointersection P {s : Set ℕ | s ∈ U} := by
  rintro ⟨P, hP_inf, hP_diff⟩
  obtain ⟨P₀, P₁, hP₀_sub, hP₁_sub, hdisj, -, hP₀_inf, hP₁_inf⟩ :=
    exists_infinite_disjoint_union_eq hP_inf
  rcases Ultrafilter.mem_or_compl_mem U P₀ with h0 | h0c
  · exact hP₁_inf
      ((hP_diff P₀ h0).subset fun x hx ↦ ⟨hP₁_sub hx, fun hx0 ↦ hdisj.le_bot ⟨hx0, hx⟩⟩)
  · exact hP₀_inf ((hP_diff P₀ᶜ h0c).subset fun x hx ↦ ⟨hP₀_sub hx, fun hxc ↦ hxc hx⟩)

/-- `Filter.hyperfilter ℕ` satisfies the strong finite intersection property. -/
theorem hasStrongFiniteIntersection_hyperfilter_nat :
    PaperLib.Set.HasStrongFiniteIntersection
      ({s : Set ℕ | s ∈ Filter.hyperfilter ℕ} : Set (Set ℕ)) :=
  hasStrongFiniteIntersection_ultrafilter_of_le_cofinite Filter.hyperfilter_le_cofinite

/-- Negative witness: `Filter.hyperfilter ℕ` admits no infinite pseudointersection. -/
theorem not_exists_isPseudointersection_hyperfilter_nat :
    ¬ ∃ P : Set ℕ, P.Infinite ∧
      PaperLib.Set.IsPseudointersection P {s : Set ℕ | s ∈ Filter.hyperfilter ℕ} :=
  not_exists_isPseudointersection_ultrafilter (Filter.hyperfilter ℕ)

end Pseudointersections

/-! ### Almost Dense Open Families on `[M]^ω` -/

section AlmostDenseOpen

/-- Almost density in $[M]^\omega$. -/
def IsAlmostDense (M : Set ℕ) (𝒟 : Set (Set ℕ)) : Prop :=
  (∀ A ∈ 𝒟, A ⊆ M ∧ A.Infinite) ∧ ∀ A ⊆ M, A.Infinite → ∃ B ∈ 𝒟, (B \ A).Finite

/-- Definitional unfolding of `Set.IsAlmostDense`. -/
theorem isAlmostDense_def (M : Set ℕ) (𝒟 : Set (Set ℕ)) :
    IsAlmostDense M 𝒟 =
      ((∀ A ∈ 𝒟, A ⊆ M ∧ A.Infinite) ∧ ∀ A ⊆ M, A.Infinite → ∃ B ∈ 𝒟, (B \ A).Finite) := rfl

@[simp, grind =]
theorem isAlmostDense_iff {M : Set ℕ} {𝒟 : Set (Set ℕ)} :
    IsAlmostDense M 𝒟 ↔
      (∀ A ∈ 𝒟, A ⊆ M ∧ A.Infinite) ∧ ∀ A ⊆ M, A.Infinite → ∃ B ∈ 𝒟, (B \ A).Finite := Iff.rfl

/-- Every member of an almost dense family in $[M]^\omega$ is a subset of $M$. -/
theorem IsAlmostDense.subset {M : Set ℕ} {𝒟 : Set (Set ℕ)} (h𝒟 : IsAlmostDense M 𝒟)
    {A : Set ℕ} (hA : A ∈ 𝒟) : A ⊆ M := (h𝒟.1 A hA).1

/-- Every member of an almost dense family in $[M]^\omega$ is infinite. -/
theorem IsAlmostDense.infinite {M : Set ℕ} {𝒟 : Set (Set ℕ)} (h𝒟 : IsAlmostDense M 𝒟)
    {A : Set ℕ} (hA : A ∈ 𝒟) : A.Infinite := (h𝒟.1 A hA).2

/-- Almost density witness extraction in $[M]^\omega$. -/
theorem IsAlmostDense.exists_almost_subset {M : Set ℕ} {𝒟 : Set (Set ℕ)}
    (h𝒟 : IsAlmostDense M 𝒟) {A : Set ℕ} (hAM : A ⊆ M) (hA : A.Infinite) :
    ∃ B ∈ 𝒟, (B \ A).Finite := h𝒟.2 A hAM hA

/-- Almost downward closure in $[M]^\omega$. -/
def IsAlmostDownwardClosed (M : Set ℕ) (𝒟 : Set (Set ℕ)) : Prop :=
  ∀ A ∈ 𝒟, ∀ B ⊆ M, B.Infinite → (B \ A).Finite → B ∈ 𝒟

/-- Definitional unfolding of `Set.IsAlmostDownwardClosed`. -/
theorem isAlmostDownwardClosed_def (M : Set ℕ) (𝒟 : Set (Set ℕ)) :
    IsAlmostDownwardClosed M 𝒟 =
      (∀ A ∈ 𝒟, ∀ B ⊆ M, B.Infinite → (B \ A).Finite → B ∈ 𝒟) := rfl

@[simp, grind =]
theorem isAlmostDownwardClosed_iff {M : Set ℕ} {𝒟 : Set (Set ℕ)} :
    IsAlmostDownwardClosed M 𝒟 ↔
      ∀ A ∈ 𝒟, ∀ B ⊆ M, B.Infinite → (B \ A).Finite → B ∈ 𝒟 := Iff.rfl

/-- Membership transport along almost inclusion for almost downward closed families. -/
theorem IsAlmostDownwardClosed.mem_of_finite_sdiff {M : Set ℕ} {𝒟 : Set (Set ℕ)}
    (h𝒟 : IsAlmostDownwardClosed M 𝒟) {A B : Set ℕ} (hA : A ∈ 𝒟) (hBM : B ⊆ M)
    (hB : B.Infinite) (hdiff : (B \ A).Finite) : B ∈ 𝒟 := h𝒟 A hA B hBM hB hdiff

/-- Almost dense openness in $[M]^\omega$: almost dense and almost downward closed. -/
def IsAlmostDenseOpen (M : Set ℕ) (𝒟 : Set (Set ℕ)) : Prop :=
  IsAlmostDense M 𝒟 ∧ IsAlmostDownwardClosed M 𝒟

/-- Definitional unfolding of `Set.IsAlmostDenseOpen`. -/
theorem isAlmostDenseOpen_def (M : Set ℕ) (𝒟 : Set (Set ℕ)) :
    IsAlmostDenseOpen M 𝒟 = (IsAlmostDense M 𝒟 ∧ IsAlmostDownwardClosed M 𝒟) := rfl

@[simp, grind =]
theorem isAlmostDenseOpen_iff {M : Set ℕ} {𝒟 : Set (Set ℕ)} :
    IsAlmostDenseOpen M 𝒟 ↔ IsAlmostDense M 𝒟 ∧ IsAlmostDownwardClosed M 𝒟 := Iff.rfl

/-- Projection from `Set.IsAlmostDenseOpen` to `Set.IsAlmostDense`. -/
theorem IsAlmostDenseOpen.isAlmostDense {M : Set ℕ} {𝒟 : Set (Set ℕ)}
    (h𝒟 : IsAlmostDenseOpen M 𝒟) : IsAlmostDense M 𝒟 := h𝒟.1

/-- Projection from `Set.IsAlmostDenseOpen` to `Set.IsAlmostDownwardClosed`. -/
theorem IsAlmostDenseOpen.isAlmostDownwardClosed {M : Set ℕ} {𝒟 : Set (Set ℕ)}
    (h𝒟 : IsAlmostDenseOpen M 𝒟) : IsAlmostDownwardClosed M 𝒟 := h𝒟.2

/-- Every member of an almost dense open family in $[M]^\omega$ is a subset of $M$. -/
theorem IsAlmostDenseOpen.subset {M : Set ℕ} {𝒟 : Set (Set ℕ)}
    (h𝒟 : IsAlmostDenseOpen M 𝒟) {A : Set ℕ} (hA : A ∈ 𝒟) : A ⊆ M := h𝒟.1.subset hA

/-- Every member of an almost dense open family in $[M]^\omega$ is infinite. -/
theorem IsAlmostDenseOpen.infinite {M : Set ℕ} {𝒟 : Set (Set ℕ)}
    (h𝒟 : IsAlmostDenseOpen M 𝒟) {A : Set ℕ} (hA : A ∈ 𝒟) : A.Infinite := h𝒟.1.infinite hA

/-- Almost density witness extraction for `Set.IsAlmostDenseOpen`. -/
theorem IsAlmostDenseOpen.exists_almost_subset {M : Set ℕ} {𝒟 : Set (Set ℕ)}
    (h𝒟 : IsAlmostDenseOpen M 𝒟) {A : Set ℕ} (hAM : A ⊆ M) (hA : A.Infinite) :
    ∃ B ∈ 𝒟, (B \ A).Finite := h𝒟.1.exists_almost_subset hAM hA

/-- Almost downward closure for `Set.IsAlmostDenseOpen`. -/
theorem IsAlmostDenseOpen.mem_of_finite_sdiff {M : Set ℕ} {𝒟 : Set (Set ℕ)}
    (h𝒟 : IsAlmostDenseOpen M 𝒟) {A B : Set ℕ} (hA : A ∈ 𝒟) (hBM : B ⊆ M)
    (hB : B.Infinite) (hdiff : (B \ A).Finite) : B ∈ 𝒟 :=
  h𝒟.2.mem_of_finite_sdiff hA hBM hB hdiff

/-- Positive witness: $[M]^\omega$ is almost dense open in $[M]^\omega$. -/
theorem isAlmostDenseOpen_setOf_subset_infinite (M : Set ℕ) :
    IsAlmostDenseOpen M {B : Set ℕ | B ⊆ M ∧ B.Infinite} :=
  ⟨⟨fun _ h ↦ h, fun A hAM hA ↦ ⟨A, ⟨hAM, hA⟩, by simp⟩⟩, fun _ _ _ hBM hB _ ↦ ⟨hBM, hB⟩⟩

/-- Positive witness on `Set.univ`: for any infinite $X \subseteq \mathbb{N}$,
$\{B \in [\mathbb{N}]^\omega \mid (X \setminus B).\mathrm{Infinite}\}$ is almost dense open. -/
theorem isAlmostDenseOpen_avoid {X : Set ℕ} (hX : X.Infinite) :
    IsAlmostDenseOpen Set.univ {B : Set ℕ | B.Infinite ∧ ¬ (X \ B).Finite} := by
  refine ⟨⟨fun B hB ↦ ⟨subset_univ B, hB.1⟩, fun A _ hA ↦ ?_⟩, ?_⟩
  · by_cases hXA : (X \ A).Finite
    · obtain ⟨B, C, hBX, hCX, hdisj, -, hB_inf, hC_inf⟩ :=
        exists_infinite_disjoint_union_eq (hX.inter_of_finite_sdiff hXA)
      refine ⟨B, ⟨hB_inf, fun hfin ↦ hC_inf (hfin.subset fun x hx ↦
        ⟨(hCX hx).1, fun hxB ↦ hdisj.le_bot ⟨hxB, hx⟩⟩)⟩, ?_⟩
      have hBA : B \ A = ∅ := by
        ext x
        simp only [mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hxB ↦ (hBX hxB).2
      exact hBA ▸ finite_empty
    · exact ⟨A, ⟨hA, hXA⟩, by simp⟩
  · intro A hA B _ hB hBA
    refine ⟨hB, fun hXB ↦ hA.2 ((hXB.union hBA).subset fun x ⟨hxX, hxA⟩ ↦ ?_)⟩
    by_cases hxB : x ∈ B <;> [exact Or.inr ⟨hxB, hxA⟩; exact Or.inl ⟨hxX, hxB⟩]

/-- Negative witness: `∅` is not almost dense open on `Set.univ`. -/
theorem not_isAlmostDenseOpen_univ_empty : ¬ IsAlmostDenseOpen Set.univ ∅ := fun h ↦
  let ⟨_, hmem, _⟩ := h.exists_almost_subset (subset_refl Set.univ) infinite_univ
  notMem_empty _ hmem

/-- Negative witness: `{Set.univ}` is not almost dense open on `Set.univ`. -/
theorem not_isAlmostDenseOpen_singleton_univ : ¬ IsAlmostDenseOpen Set.univ {Set.univ} := by
  intro h
  have hE : ({n : ℕ | n % 2 = 0} : Set ℕ).Infinite := infinite_mod_two_eq 0 (by decide)
  have hmem := h.mem_of_finite_sdiff (mem_singleton Set.univ) (subset_univ _) hE (by simp)
  have h01 : 1 ∈ ({n : ℕ | n % 2 = 0} : Set ℕ) := by
    rw [mem_singleton_iff.mp hmem]; exact mem_univ 1
  simp at h01

end AlmostDenseOpen

end Set

/-! ### Pseudointersection Number $\mathfrak{p}$ and Distributivity Number $\mathfrak{h}$ -/

namespace Cardinal

section Definitions

/-- Attainment of `PaperLib.Cardinal.pseudointersectionNumber`: some family of cardinality
$\mathfrak{p}$ with the strong finite intersection property admits no infinite
pseudointersection. -/
theorem exists_eq_pseudointersectionNumber :
    ∃ ℱ : Set (Set ℕ), PaperLib.Set.HasStrongFiniteIntersection ℱ ∧
      (¬ ∃ P : Set ℕ, P.Infinite ∧ PaperLib.Set.IsPseudointersection P ℱ) ∧
      #ℱ = PaperLib.Cardinal.pseudointersectionNumber := by
  obtain ⟨ℱ, ⟨hℱ, hno⟩, hcard⟩ :=
    csInf_mem PaperLib.Cardinal.nonempty_pseudointersectionNumber_set
  exact ⟨ℱ, hℱ, hno, hcard⟩

/-- Lower-bound principle for $\mathfrak{p}$. -/
theorem pseudointersectionNumber_le_of_hasStrongFiniteIntersection {ℱ : Set (Set ℕ)}
    (hℱ : PaperLib.Set.HasStrongFiniteIntersection ℱ)
    (hno : ¬ ∃ P : Set ℕ, P.Infinite ∧ PaperLib.Set.IsPseudointersection P ℱ) :
    PaperLib.Cardinal.pseudointersectionNumber ≤ #ℱ :=
  csInf_le PaperLib.Cardinal.bddBelow_pseudointersectionNumber_set ⟨ℱ, ⟨hℱ, hno⟩, rfl⟩

/-- Every family $\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ with
`PaperLib.Set.HasStrongFiniteIntersection` and cardinality $< \mathfrak{p}$ admits an infinite
pseudointersection. -/
theorem forall_exists_isPseudointersection_of_lt_pseudointersectionNumber {ℱ : Set (Set ℕ)}
    (hℱ : PaperLib.Set.HasStrongFiniteIntersection ℱ)
    (hlt : #ℱ < PaperLib.Cardinal.pseudointersectionNumber) :
    ∃ P : Set ℕ, P.Infinite ∧ PaperLib.Set.IsPseudointersection P ℱ := by
  by_contra hno
  exact hlt.not_ge (pseudointersectionNumber_le_of_hasStrongFiniteIntersection hℱ hno)

/-- Indexed-family infinite pseudointersection principle for `A : ι → Set ℕ` with
`#ι < lift 𝔭`. -/
theorem exists_isPseudointersection_range_of_lt_pseudointersectionNumber {ι : Type u}
    {A : ι → Set ℕ} (hA : ∀ I : Finset ι, (⋂ i ∈ I, A i).Infinite)
    (hlt : #ι < Cardinal.lift.{u, 0} PaperLib.Cardinal.pseudointersectionNumber) :
    ∃ P : Set ℕ, P.Infinite ∧ PaperLib.Set.IsPseudointersection P (Set.range A) := by
  have hrange_lt : #(Set.range A) < PaperLib.Cardinal.pseudointersectionNumber :=
    Cardinal.lift_lt.mp
      ((Cardinal.mk_range_le_lift.trans_eq (Cardinal.lift_uzero #ι)).trans_lt hlt)
  exact forall_exists_isPseudointersection_of_lt_pseudointersectionNumber
    ((Set.hasStrongFiniteIntersection_range_iff A).mpr hA) hrange_lt

/-- Strict countability bound $\aleph_0 < \mathfrak{p}$ under standard Lean axioms. -/
theorem aleph0_lt_pseudointersectionNumber : ℵ₀ < PaperLib.Cardinal.pseudointersectionNumber :=
  aleph0_lt_aleph_one.trans_le PaperLib.Cardinal.aleph_one_le_pseudointersectionNumber

/-- The *distributivity number* $\mathfrak{h}$ is the least cardinality of a collection of almost
dense open families in $[\mathbb{N}]^\omega$ whose intersection is empty. -/
noncomputable def distributivityNumber : Cardinal.{0} :=
  sInf {#𝔇 | (𝔇 : Set (Set (Set ℕ))) (_ : ∀ 𝒟 ∈ 𝔇, Set.IsAlmostDenseOpen Set.univ 𝒟)
    (_ : ⋂₀ 𝔇 = ∅)}

/-- Definitional unfolding of `Cardinal.distributivityNumber`. -/
theorem distributivityNumber_def :
    distributivityNumber =
      sInf {#𝔇 | (𝔇 : Set (Set (Set ℕ))) (_ : ∀ 𝒟 ∈ 𝔇, Set.IsAlmostDenseOpen Set.univ 𝒟)
        (_ : ⋂₀ 𝔇 = ∅)} := rfl

/-- The defining set for `Cardinal.distributivityNumber` is bounded below. -/
theorem bddBelow_distributivityNumberSet :
    BddBelow {#𝔇 | (𝔇 : Set (Set (Set ℕ))) (_ : ∀ 𝒟 ∈ 𝔇, Set.IsAlmostDenseOpen Set.univ 𝒟)
      (_ : ⋂₀ 𝔇 = ∅)} := OrderBot.bddBelow _

private def avoidFamily (X : Set ℕ) : Set (Set ℕ) :=
  {B : Set ℕ | B.Infinite ∧ ¬ (X \ B).Finite}

private noncomputable def continuumWitnessDistributivity : Set (Set (Set ℕ)) :=
  {avoidFamily X | (X : Set ℕ) (_ : X.Infinite)}

private lemma continuumWitnessDistributivity_dense_open :
    ∀ 𝒟 ∈ continuumWitnessDistributivity, Set.IsAlmostDenseOpen Set.univ 𝒟 := by
  rintro _ ⟨X, hX, rfl⟩; exact Set.isAlmostDenseOpen_avoid hX

private lemma continuumWitnessDistributivity_sInter :
    ⋂₀ continuumWitnessDistributivity = ∅ := by
  ext B
  simp only [mem_sInter, mem_empty_iff_false, iff_false, not_forall]
  by_cases hB : B.Infinite
  · exact ⟨avoidFamily B, ⟨B, hB, rfl⟩, fun hmem ↦ hmem.2 (by simp)⟩
  · exact ⟨avoidFamily Set.univ, ⟨Set.univ, infinite_univ, rfl⟩, fun hmem ↦ hB hmem.1⟩

/-- The defining set for `Cardinal.distributivityNumber` is nonempty. -/
theorem nonempty_distributivityNumberSet :
    ({#𝔇 | (𝔇 : Set (Set (Set ℕ))) (_ : ∀ 𝒟 ∈ 𝔇, Set.IsAlmostDenseOpen Set.univ 𝒟)
      (_ : ⋂₀ 𝔇 = ∅)}).Nonempty :=
  ⟨#continuumWitnessDistributivity, continuumWitnessDistributivity,
    continuumWitnessDistributivity_dense_open, continuumWitnessDistributivity_sInter, rfl⟩

/-- Attainment of `Cardinal.distributivityNumber`: some collection of almost dense open families in
$[\mathbb{N}]^\omega$ of cardinality $\mathfrak{h}$ has empty intersection. -/
theorem exists_eq_distributivityNumber :
    ∃ 𝔇 : Set (Set (Set ℕ)), (∀ 𝒟 ∈ 𝔇, Set.IsAlmostDenseOpen Set.univ 𝒟) ∧ ⋂₀ 𝔇 = ∅ ∧
      #𝔇 = distributivityNumber := by
  let ⟨𝔇, h𝔇, hempty, hcard⟩ := csInf_mem nonempty_distributivityNumberSet
  exact ⟨𝔇, h𝔇, hempty, hcard⟩

/-- Lower-bound principle for $\mathfrak{h}$. -/
theorem distributivityNumber_le_of_sInter_eq_empty {𝔇 : Set (Set (Set ℕ))}
    (h𝔇 : ∀ 𝒟 ∈ 𝔇, Set.IsAlmostDenseOpen Set.univ 𝒟) (hempty : ⋂₀ 𝔇 = ∅) :
    distributivityNumber ≤ #𝔇 :=
  csInf_le bddBelow_distributivityNumberSet ⟨𝔇, h𝔇, hempty, rfl⟩

/-- Upper bound $\mathfrak{h} \le \mathfrak{c}$ under standard Lean axioms. -/
theorem distributivityNumber_le_continuum : distributivityNumber ≤ 𝔠 := by
  refine (distributivityNumber_le_of_sInter_eq_empty
    continuumWitnessDistributivity_dense_open continuumWitnessDistributivity_sInter).trans ?_
  have hsub : continuumWitnessDistributivity ⊆ Set.range avoidFamily := by
    rintro _ ⟨X, -, rfl⟩; exact Set.mem_range_self X
  exact (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans_eq Cardinal.mk_set_nat)

end Definitions

end Cardinal

/-! ### Dense-Open Intersection Property on `([M]^ω, ⊆*)` -/

namespace Set

section DenseOpenIntersection

private lemma exists_subset_infinite_mem_sInter_univ_of_lt_distributivityNumber
    {𝔇 : Set (Set (Set ℕ))} (h𝔇 : ∀ 𝒟 ∈ 𝔇, IsAlmostDenseOpen Set.univ 𝒟)
    (hlt : #𝔇 < Cardinal.distributivityNumber) : ∃ B : Set ℕ, B.Infinite ∧ B ∈ ⋂₀ 𝔇 := by
  rcases 𝔇.eq_empty_or_nonempty with rfl | ⟨𝒟₀, h𝒟₀⟩
  · exact ⟨Set.univ, infinite_univ, by simp⟩
  · have hne : (⋂₀ 𝔇).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      exact hlt.not_ge (Cardinal.distributivityNumber_le_of_sInter_eq_empty h𝔇 hempty)
    obtain ⟨B, hB⟩ := hne
    exact ⟨B, (h𝔇 𝒟₀ h𝒟₀).infinite (hB 𝒟₀ h𝒟₀), hB⟩

/-- For any infinite $M \subseteq \mathbb{N}$ and collection $\mathfrak{D}$ of fewer than
$\mathfrak{h}$ almost dense open families in $[M]^\omega$, there exists an infinite
$B \subseteq M$ lying in $\bigcap \mathfrak{D}$. -/
theorem IsAlmostDenseOpen.exists_subset_infinite_mem_sInter_of_lt_distributivityNumber
    {M : Set ℕ} (hM : M.Infinite) {𝔇 : Set (Set (Set ℕ))}
    (h𝔇 : ∀ 𝒟 ∈ 𝔇, IsAlmostDenseOpen M 𝒟) (hlt : #𝔇 < Cardinal.distributivityNumber) :
    ∃ B ⊆ M, B.Infinite ∧ B ∈ ⋂₀ 𝔇 := by
  have hcard : #ℕ = #M := le_antisymm
    (by rw [Cardinal.mk_nat]; exact Cardinal.infinite_iff.mp hM.to_subtype) (Cardinal.mk_set_le M)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let f : ℕ → ℕ := fun n ↦ (e n).val
  have hf_inj : Injective f := fun a b hab ↦ e.injective (Subtype.ext hab)
  have hf_range : range f = M := by
    ext m; exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e n).property, fun hm ↦ ⟨e.symm ⟨m, hm⟩, by simp [f]⟩⟩
  let pull : Set (Set ℕ) → Set (Set ℕ) := fun 𝒟 ↦ {A : Set ℕ | f '' A ∈ 𝒟}
  have hpull_do : ∀ 𝒟, IsAlmostDenseOpen M 𝒟 → IsAlmostDenseOpen Set.univ (pull 𝒟) := by
    intro 𝒟 h𝒟
    refine ⟨⟨fun A hA ↦ ⟨subset_univ A, (h𝒟.infinite hA).of_image f⟩, fun A _ hA ↦ ?_⟩, ?_⟩
    · obtain ⟨B, hB, hBA⟩ :=
        h𝒟.exists_almost_subset (hf_range ▸ image_subset_range f A) (hA.image hf_inj.injOn)
      have himg : f '' (f ⁻¹' B) = B := image_preimage_eq_iff.mpr (hf_range ▸ h𝒟.subset hB)
      refine ⟨f ⁻¹' B, by simpa only [pull, mem_ofPred_eq, himg] using hB, ?_⟩
      have hdiff_img : f '' ((f ⁻¹' B) \ A) = B \ (f '' A) := by rw [Set.image_sdiff hf_inj, himg]
      exact (hdiff_img ▸ hBA).of_finite_image hf_inj.injOn
    · intro A hA B _ hB hBA
      have hdiff : (f '' B \ f '' A).Finite := by rw [← Set.image_sdiff hf_inj]; exact hBA.image f
      exact h𝒟.mem_of_finite_sdiff hA (hf_range ▸ image_subset_range f B) (hB.image hf_inj.injOn)
        hdiff
  obtain ⟨A, hA_inf, hA_mem⟩ := exists_subset_infinite_mem_sInter_univ_of_lt_distributivityNumber
    (by rintro _ ⟨𝒟, h𝒟, rfl⟩; exact hpull_do 𝒟 (h𝔇 𝒟 h𝒟)) ((Cardinal.mk_image_le).trans_lt hlt)
  exact ⟨f '' A, hf_range ▸ image_subset_range f A, hA_inf.image hf_inj.injOn,
    fun 𝒟 h𝒟 ↦ hA_mem (pull 𝒟) ⟨𝒟, h𝒟, rfl⟩⟩

/-- Every collection of strictly fewer than $\mathfrak{h}$ almost dense open families in
$[M]^\omega$ ($M \subseteq \mathbb{N}$ infinite) has nonempty intersection. -/
theorem IsAlmostDenseOpen.nonempty_sInter_of_lt_distributivityNumber {M : Set ℕ}
    (hM : M.Infinite) {𝔇 : Set (Set (Set ℕ))} (h𝔇 : ∀ 𝒟 ∈ 𝔇, IsAlmostDenseOpen M 𝒟)
    (hlt : #𝔇 < Cardinal.distributivityNumber) : (⋂₀ 𝔇).Nonempty :=
  let ⟨B, _, _, hB⟩ :=
    IsAlmostDenseOpen.exists_subset_infinite_mem_sInter_of_lt_distributivityNumber hM h𝔇 hlt
  ⟨B, hB⟩

/-- Indexed dense-open intersection property on $([M]^\omega, \subseteq^*)$ producing an infinite
subset $B \subseteq M$ lying in every `D i`. -/
theorem IsAlmostDenseOpen.exists_subset_infinite_forall_mem_of_lt_distributivityNumber
    {ι : Type u} {M : Set ℕ} (hM : M.Infinite) {D : ι → Set (Set ℕ)}
    (hD : ∀ i, IsAlmostDenseOpen M (D i))
    (hlt : #ι < Cardinal.lift.{u, 0} Cardinal.distributivityNumber) :
    ∃ B ⊆ M, B.Infinite ∧ ∀ i, B ∈ D i := by
  have hrange_lt : #(range D) < Cardinal.distributivityNumber :=
    Cardinal.lift_lt.mp ((Cardinal.mk_range_le_lift.trans_eq (Cardinal.lift_uzero #ι)).trans_lt hlt)
  obtain ⟨B, hBM, hB_inf, hB_mem⟩ :=
    IsAlmostDenseOpen.exists_subset_infinite_mem_sInter_of_lt_distributivityNumber
      hM (by rintro _ ⟨i, rfl⟩; exact hD i) hrange_lt
  exact ⟨B, hBM, hB_inf, fun i ↦ hB_mem (D i) (mem_range_self i)⟩

/-- Indexed dense-open intersection property on $([M]^\omega, \subseteq^*)$ for arbitrary infinite
$M \subseteq \mathbb{N}$ and fewer than $\mathfrak{h}$ dense open families. -/
theorem IsAlmostDenseOpen.nonempty_iInter_of_lt_distributivityNumber {ι : Type u} {M : Set ℕ}
    (hM : M.Infinite) {D : ι → Set (Set ℕ)} (hD : ∀ i, IsAlmostDenseOpen M (D i))
    (hlt : #ι < Cardinal.lift.{u, 0} Cardinal.distributivityNumber) :
    (⋂ i, D i).Nonempty :=
  let ⟨B, _, _, hB⟩ :=
    IsAlmostDenseOpen.exists_subset_infinite_forall_mem_of_lt_distributivityNumber hM hD hlt
  ⟨B, mem_iInter.mpr hB⟩

end DenseOpenIntersection

end Set

/-! ### Inequalities Among $\aleph_1, \mathfrak{p}, \mathfrak{h}, \mathfrak{c}$ -/

namespace Cardinal

section Inequalities

private lemma hasStrongFiniteIntersection_range_of_almost_decreasing {ι : Type*} [LinearOrder ι]
    (f : ι → Set ℕ) (hinf : ∀ i, (f i).Infinite)
    (hdec : ∀ ⦃i j⦄, j < i → (f i \ f j).Finite) :
    PaperLib.Set.HasStrongFiniteIntersection (Set.range f) := by
  classical
  intro G hG
  rcases G.eq_empty_or_nonempty with rfl | hG_ne
  · simpa using Set.infinite_univ
  · choose idx hidx using fun A : G ↦ hG A.property
    let J : Finset ι := G.attach.image idx
    let i₀ : ι := J.max' ((Finset.attach_nonempty_iff.mpr hG_ne).image idx)
    refine infinite_biInter_finset_of_finite_sdiff (hinf i₀) fun A hAG ↦ ?_
    let j : ι := idx ⟨A, hAG⟩
    have hj_le : j ≤ i₀ := Finset.le_max' J j (Finset.mem_image_of_mem idx (Finset.mem_attach G _))
    have hA_eq : f j = A := hidx ⟨A, hAG⟩
    rw [← hA_eq]
    rcases eq_or_lt_of_le hj_le with heq | hlt
    · rw [heq]; simp
    · exact hdec hlt

/-- **Fundamental inequality $\mathfrak{p} \le \mathfrak{h}$**: established under standard Lean
axioms by well-founded transfinite recursion on `Set.Iio κ.ord`. -/
theorem pseudointersectionNumber_le_distributivityNumber :
    PaperLib.Cardinal.pseudointersectionNumber ≤ distributivityNumber := by
  classical
  refine le_csInf nonempty_distributivityNumberSet ?_
  rintro _ ⟨𝔇, h𝔇, hempty, rfl⟩
  by_contra! hlt
  let κ : Cardinal.{0} := #𝔇
  have hcard_eq : #(Set.Iio κ.ord) = #(ULift.{1, 0} 𝔇) := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.mk_uLift]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard_eq
  let D : Set.Iio κ.ord → Set (Set ℕ) := fun ξ ↦ (e ξ).down.val
  have hD_do : ∀ ξ, Set.IsAlmostDenseOpen Set.univ (D ξ) := fun ξ ↦ h𝔇 _ (e ξ).down.property
  have hD_surj : ∀ 𝒟 ∈ 𝔇, ∃ ξ, D ξ = 𝒟 := fun 𝒟 h𝒟 ↦ ⟨e.symm ⟨⟨𝒟, h𝒟⟩⟩, by simp [D]⟩
  let step : ∀ ξ : Set.Iio κ.ord, (∀ η : Set.Iio κ.ord, η < ξ → Set ℕ) → Set ℕ :=
    fun ξ prev ↦
      let ℱ : Set (Set ℕ) := Set.range fun η : {η : Set.Iio κ.ord // η < ξ} ↦ prev η.val η.property
      if h : PaperLib.Set.HasStrongFiniteIntersection ℱ ∧
          #ℱ < PaperLib.Cardinal.pseudointersectionNumber then
        let exP := forall_exists_isPseudointersection_of_lt_pseudointersectionNumber h.1 h.2
        ((hD_do ξ).exists_almost_subset (Set.subset_univ _) exP.choose_spec.1).choose
      else Set.univ
  let A : Set.Iio κ.ord → Set ℕ := WellFoundedLT.fix step
  have hA_spec : ∀ ξ : Set.Iio κ.ord,
      A ξ ∈ D ξ ∧ (A ξ).Infinite ∧ ∀ ⦃η : Set.Iio κ.ord⦄, η < ξ → (A ξ \ A η).Finite := by
    intro ξ
    induction ξ using WellFoundedLT.induction with | ind ξ IH =>
    let ℱ : Set (Set ℕ) := Set.range fun η : {η : Set.Iio κ.ord // η < ξ} ↦ A η.val
    have hℱ_card : #ℱ < PaperLib.Cardinal.pseudointersectionNumber := by
      let g : Set.Iio ξ.val → Set ℕ :=
        fun α ↦ A ⟨α.val, (Set.mem_Iio.mp α.property).trans (Set.mem_Iio.mp ξ.property)⟩
      have hrange : ℱ = Set.range g := by
        ext S
        simp only [ℱ, g, Set.mem_range, Subtype.exists]
        exact ⟨fun ⟨η, _, hηξ, hS⟩ ↦ ⟨η, hηξ, hS⟩,
          fun ⟨α, hαξ, hS⟩ ↦ ⟨α, (Set.mem_Iio.mp hαξ).trans (Set.mem_Iio.mp ξ.property), hαξ, hS⟩⟩
      have hle_lift : Cardinal.lift.{1, 0} #ℱ ≤ Cardinal.lift.{1, 0} ξ.val.card := by
        rw [hrange, ← Ordinal.cardinalMk_Iio ξ.val]
        exact Cardinal.mk_range_le_lift.trans_eq (Cardinal.lift_uzero _)
      exact ((Cardinal.lift_le.mp hle_lift).trans_lt (Cardinal.lt_ord.mp ξ.property)).trans hlt
    have hℱ_sfip : PaperLib.Set.HasStrongFiniteIntersection ℱ :=
      hasStrongFiniteIntersection_range_of_almost_decreasing
        (fun η : {η : Set.Iio κ.ord // η < ξ} ↦ A η.val)
        (fun η ↦ (IH η.val η.property).2.1) (fun η₁ η₂ h₁₂ ↦ (IH η₁.val η₁.property).2.2 h₁₂)
    have hcond : PaperLib.Set.HasStrongFiniteIntersection ℱ ∧
        #ℱ < PaperLib.Cardinal.pseudointersectionNumber :=
      ⟨hℱ_sfip, hℱ_card⟩
    have hfix : A ξ = step ξ (fun η _ ↦ A η) := WellFoundedLT.fix_eq step ξ
    dsimp only [step] at hfix
    split_ifs at hfix with hcond'
    swap
    · exact (hcond' hcond).elim
    set exP := forall_exists_isPseudointersection_of_lt_pseudointersectionNumber hcond'.1 hcond'.2
    set P : Set ℕ := exP.choose
    set exB := (hD_do ξ).exists_almost_subset (Set.subset_univ P) exP.choose_spec.1
    set B : Set ℕ := exB.choose
    have hB : B ∈ D ξ ∧ (B \ P).Finite := exB.choose_spec
    refine ⟨hfix ▸ hB.1, (hD_do ξ).infinite (hfix ▸ hB.1), fun η hη ↦ ?_⟩
    rw [hfix]
    have hPA : (P \ A η).Finite := exP.choose_spec.2 (A η) ⟨⟨η, hη⟩, rfl⟩
    refine (hB.2.union hPA).subset fun x ⟨hxB, hxA⟩ ↦ ?_
    by_cases hxP : x ∈ P
    · exact Or.inr ⟨hxP, hxA⟩
    · exact Or.inl ⟨hxB, hxP⟩
  have hA_all_card : #(Set.range A) < PaperLib.Cardinal.pseudointersectionNumber := by
    have hle_lift : Cardinal.lift.{1, 0} #(Set.range A) ≤ Cardinal.lift.{1, 0} κ :=
      Cardinal.mk_range_le_lift.trans_eq
        (by rw [Cardinal.lift_uzero, Ordinal.cardinalMk_Iio, Cardinal.card_ord])
    exact (Cardinal.lift_le.mp hle_lift).trans_lt hlt
  have hA_all_sfip : PaperLib.Set.HasStrongFiniteIntersection (Set.range A) :=
    hasStrongFiniteIntersection_range_of_almost_decreasing A (fun ξ ↦ (hA_spec ξ).2.1)
      (fun ξ η hη ↦ (hA_spec ξ).2.2 hη)
  obtain ⟨P, hP_inf, hP_diff⟩ :=
    forall_exists_isPseudointersection_of_lt_pseudointersectionNumber hA_all_sfip hA_all_card
  have hP_inter : P ∈ ⋂₀ 𝔇 := by
    intro 𝒟 h𝒟
    obtain ⟨ξ, rfl⟩ := hD_surj 𝒟 h𝒟
    exact (hD_do ξ).mem_of_finite_sdiff (hA_spec ξ).1 (Set.subset_univ P) hP_inf
      (hP_diff (A ξ) (Set.mem_range_self ξ))
  exact Set.notMem_empty P (hempty ▸ hP_inter)

/-- Lower bound $\aleph_1 \le \mathfrak{h}$ under standard Lean axioms. -/
theorem aleph_one_le_distributivityNumber : ℵ₁ ≤ distributivityNumber :=
  PaperLib.Cardinal.aleph_one_le_pseudointersectionNumber.trans
    pseudointersectionNumber_le_distributivityNumber

/-- Strict countability bound $\aleph_0 < \mathfrak{h}$ under standard Lean axioms. -/
theorem aleph0_lt_distributivityNumber : ℵ₀ < distributivityNumber :=
  aleph0_lt_aleph_one.trans_le aleph_one_le_distributivityNumber

/-- **Exponential bound below $\mathfrak{p}$**: for every cardinal $\nu < \mathfrak{p}$,
$2^\nu \le \mathfrak{c}$, proved via Hausdorff's independent family theorem on $\mathbb{N}$. -/
theorem two_pow_le_continuum_of_lt_pseudointersectionNumber {ν : Cardinal.{0}}
    (hν : ν < PaperLib.Cardinal.pseudointersectionNumber) : (2 : Cardinal.{0}) ^ ν ≤ 𝔠 := by
  classical
  obtain ⟨𝒢, h𝒢_indep, h𝒢_card⟩ := Set.exists_isIndependentFamily_card_two_pow ℕ
  have hν_lt_𝒢 : #(ν.out) < #𝒢 := by
    rw [Cardinal.mk_out, h𝒢_card, Cardinal.mk_nat, Cardinal.two_power_aleph0]
    exact hν.trans_le PaperLib.Cardinal.pseudointersectionNumber_le_continuum
  obtain ⟨e⟩ := (Cardinal.le_def ν.out 𝒢).mp hν_lt_𝒢.le
  let A : ν.out → Set ℕ := fun a ↦ (e a).val
  have hA_inj : Injective A := fun a b hab ↦ e.injective (Subtype.ext hab)
  let familyOf : Set ν.out → Set (Set ℕ) :=
    fun X ↦ Set.range fun a : ν.out ↦ if a ∈ X then A a else (A a)ᶜ
  have hfamily_sfip :
      ∀ X : Set ν.out, PaperLib.Set.HasStrongFiniteIntersection (familyOf X) := by
    intro X G hG
    choose idx hidx using fun B : G ↦ hG B.property
    let S : Finset ν.out := G.attach.image idx
    let AI : Finset (Set ℕ) := (S.filter (· ∈ X)).map ⟨A, hA_inj⟩
    let BJ : Finset (Set ℕ) := (S.filter (· ∉ X)).map ⟨A, hA_inj⟩
    have hAI : (AI : Set (Set ℕ)) ⊆ 𝒢 := fun _ hS ↦ by
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hS) with ⟨a, -, rfl⟩; exact (e a).property
    have hBJ : (BJ : Set (Set ℕ)) ⊆ 𝒢 := fun _ hS ↦ by
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hS) with ⟨a, -, rfl⟩; exact (e a).property
    have hIJ : Disjoint (S.filter (· ∈ X)) (S.filter (· ∉ X)) := by
      rw [Finset.disjoint_left]
      intro a haI haJ
      exact (Finset.mem_filter.mp haJ).2 (Finset.mem_filter.mp haI).2
    have hsub : (⋂ X ∈ AI, X) ∩ (⋂ Y ∈ BJ, Yᶜ) ⊆ ⋂ B ∈ G, B := by
      rintro n ⟨hnI, hnJ⟩
      simp only [Set.mem_iInter] at hnI hnJ ⊢
      intro B hBG
      let a : ν.out := idx ⟨B, hBG⟩
      have haS : a ∈ S := Finset.mem_image_of_mem idx (Finset.mem_attach G _)
      have hB_eq : (if a ∈ X then A a else (A a)ᶜ) = B := hidx ⟨B, hBG⟩
      rw [← hB_eq]
      by_cases haX : a ∈ X
      · simp only [haX, ↓reduceIte]
        exact hnI (A a) (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, haX⟩, rfl⟩)
      · simp only [haX, ↓reduceIte]
        exact hnJ (A a) (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, haX⟩, rfl⟩)
    exact (h𝒢_indep.infinite_inter_compl hAI hBJ
      ((Finset.disjoint_map ⟨A, hA_inj⟩).mpr hIJ)).mono hsub
  choose P hP using fun X : Set ν.out ↦
    forall_exists_isPseudointersection_of_lt_pseudointersectionNumber
      (hfamily_sfip X) ((Cardinal.mk_range_le.trans_eq (Cardinal.mk_out ν)).trans_lt hν)
  have hP_inj : Injective P := by
    have hsub : ∀ U V : Set ν.out, P U = P V → U ⊆ V := fun U V hPUV a haU ↦ by
      by_contra haV
      have h1 : (P U \ A a).Finite := (hP U).2 (A a) ⟨a, by simp [haU]⟩
      have h2 : (P U \ (A a)ᶜ).Finite := hPUV ▸ (hP V).2 (A a)ᶜ ⟨a, by simp [haV]⟩
      exact (hP U).1 ((h1.union h2).subset fun n hn ↦ by
        by_cases hnA : n ∈ A a <;> [exact Or.inr ⟨hn, fun hc ↦ hc hnA⟩; exact Or.inl ⟨hn, hnA⟩])
    exact fun U V hXY ↦ Set.Subset.antisymm (hsub U V hXY) (hsub V U hXY.symm)
  calc (2 : Cardinal.{0}) ^ ν = #(Set ν.out) := by rw [Cardinal.mk_set, Cardinal.mk_out]
    _ ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hP_inj
    _ = 𝔠 := Cardinal.mk_set_nat

/-- Continuum power upper bound: for $\nu < \mathfrak{p}$, $\mathfrak{c}^\nu \le \mathfrak{c}$. -/
theorem continuum_power_le_of_lt_pseudointersectionNumber {ν : Cardinal.{0}}
    (hν : ν < PaperLib.Cardinal.pseudointersectionNumber) : 𝔠 ^ ν ≤ 𝔠 := by
  let μ : Cardinal.{0} := max ℵ₀ ν
  have hμ_inf : ℵ₀ ≤ μ := le_max_left ℵ₀ ν
  have hprod_le : ℵ₀ * ν ≤ μ :=
    (mul_le_mul' hμ_inf (le_max_right ℵ₀ ν)).trans_eq (Cardinal.mul_eq_self hμ_inf)
  calc 𝔠 ^ ν = ((2 : Cardinal.{0}) ^ ℵ₀) ^ ν := by rw [Cardinal.two_power_aleph0]
    _ = (2 : Cardinal.{0}) ^ (ℵ₀ * ν) := (Cardinal.power_mul).symm
    _ ≤ (2 : Cardinal.{0}) ^ μ := Cardinal.power_le_power_left two_ne_zero hprod_le
    _ ≤ 𝔠 := two_pow_le_continuum_of_lt_pseudointersectionNumber
        (max_lt aleph0_lt_pseudointersectionNumber hν)

/-- **Continuum power invariance below $\mathfrak{p}$**: for $0 < \nu < \mathfrak{p}$,
$\mathfrak{c}^\nu = \mathfrak{c}$. -/
theorem continuum_power_eq_of_lt_pseudointersectionNumber {ν : Cardinal.{0}} (hν₀ : 0 < ν)
    (hν : ν < PaperLib.Cardinal.pseudointersectionNumber) : 𝔠 ^ ν = 𝔠 := by
  refine le_antisymm (continuum_power_le_of_lt_pseudointersectionNumber hν) ?_
  calc 𝔠 = 𝔠 ^ (1 : Cardinal.{0}) := (Cardinal.power_one 𝔠).symm
    _ ≤ 𝔠 ^ ν := Cardinal.power_le_power_left Cardinal.continuum_ne_zero
        (Cardinal.one_le_iff_pos.mpr hν₀)

/-- Weak-power identity at $\mathfrak{p}$: $\mathfrak{c}^{<\mathfrak{p}} = \mathfrak{c}$. -/
theorem continuum_powerlt_pseudointersectionNumber :
    𝔠 ^< PaperLib.Cardinal.pseudointersectionNumber = 𝔠 :=
  le_antisymm
    (Cardinal.powerlt_le.mpr fun _ hν ↦ continuum_power_le_of_lt_pseudointersectionNumber hν)
    (self_le_powerlt (one_lt_aleph0.trans aleph0_lt_pseudointersectionNumber))

/-- Bounded cardinal exponentiation: $\theta \le \mathfrak{c} \to \nu < \mathfrak{p} \to
\theta^\nu \le \mathfrak{c}$. -/
theorem power_le_continuum_of_le_continuum_of_lt_pseudointersectionNumber {θ ν : Cardinal.{0}}
    (hθ : θ ≤ 𝔠) (hν : ν < PaperLib.Cardinal.pseudointersectionNumber) : θ ^ ν ≤ 𝔠 :=
  (Cardinal.power_le_power_right hθ).trans (continuum_power_le_of_lt_pseudointersectionNumber hν)

/-- Bounded cardinal exponentiation: $\theta < \mathfrak{c} \to \nu < \mathfrak{p} \to
\theta^\nu \le \mathfrak{c}$. -/
theorem power_le_continuum_of_lt_continuum_of_lt_pseudointersectionNumber {θ ν : Cardinal.{0}}
    (hθ : θ < 𝔠) (hν : ν < PaperLib.Cardinal.pseudointersectionNumber) : θ ^ ν ≤ 𝔠 :=
  power_le_continuum_of_le_continuum_of_lt_pseudointersectionNumber hθ.le hν

/-- Weak-power bound below $\mathfrak{c}$ and $\mathfrak{p}$: for $\theta \le \mathfrak{c}$ and
$\nu \le \mathfrak{p}$, $\theta^{<\nu} \le \mathfrak{c}$. -/
theorem powerlt_le_continuum_of_le_continuum_of_le_pseudointersectionNumber {θ ν : Cardinal.{0}}
    (hθ : θ ≤ 𝔠) (hν : ν ≤ PaperLib.Cardinal.pseudointersectionNumber) : θ ^< ν ≤ 𝔠 :=
  Cardinal.powerlt_le.mpr fun _ hμ ↦
    power_le_continuum_of_le_continuum_of_lt_pseudointersectionNumber hθ (hμ.trans_le hν)

/-- Weak-power bound at $\mathfrak{p}$: for $\theta < \mathfrak{c}$,
$\theta^{<\mathfrak{p}} \le \mathfrak{c}$. -/
theorem powerlt_pseudointersectionNumber_le_continuum_of_lt_continuum {θ : Cardinal.{0}}
    (hθ : θ < 𝔠) : θ ^< PaperLib.Cardinal.pseudointersectionNumber ≤ 𝔠 :=
  powerlt_le_continuum_of_le_continuum_of_le_pseudointersectionNumber hθ.le le_rfl

/-- **Cofinality upper bound $\mathfrak{p} \le \mathrm{cf}(\mathfrak{c})$**: via
$\mathfrak{c}^\nu \le \mathfrak{c}$ ($\nu < \mathfrak{p}$) and `Cardinal.lt_power_cof_ord`. -/
theorem pseudointersectionNumber_le_cof_continuum :
    PaperLib.Cardinal.pseudointersectionNumber ≤ continuum.ord.cof := by
  by_contra! hlt
  exact (Cardinal.lt_power_cof_ord Cardinal.aleph0_le_continuum).not_ge
    (continuum_power_le_of_lt_pseudointersectionNumber hlt)

end Inequalities

end Cardinal
