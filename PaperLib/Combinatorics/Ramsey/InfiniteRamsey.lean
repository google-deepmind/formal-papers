module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

/-!
# Infinite and Iterated Ramsey Theorems

This module develops infinite uniform hypergraph Ramsey theory, finite-cover formulations on
$k$-element subset families, iterated and doubly iterated infinite Ramsey refinements across all
arities $k \in \mathbb{N}$ and across finite families of finite covers, and hypothesis-sharpness
counterexamples:

1. **Product-intersection Boolean distributivity (`Set`)**: Unconditional Skolem distributivity of
   indexed intersections over indexed unions (`Set.iInter_iUnion_eq_iUnion_pi_iInter`), subset
   inclusion into product-indexed intersections (`Set.subset_iUnion_pi_iInter`), and ambient-cover
   equality (`Set.iUnion_pi_iInter_eq_univ`), holding even when the index or ambient types are
   empty.
2. **Finite $k$-element subset families (`Finset.kSubsets`)**: The family `[Y]^k` of `k`-element
   `Finset V` subsets of `Y : Set V`, with arity-`0` and arity-`1` evaluations, monotonicity,
   nonemptiness on infinite sets, and infinitude on infinite sets for `1 ≤ k`.
3. **Infinite Ramsey's theorem (`Finset.exists_infinite_isUniformMono`,
   `Finset.exists_infinite_kSubsets_subset`)**: Proved by induction on the arity `k` via greedy
   vertex-link extraction and `Finite.exists_infinite_fiber`, both in coloring form (bridged to
   `Finset.IsUniformMono` without `DecidableEq V`) and in finite-cover form (without requiring
   `[Nonempty κ]` a priori).
4. **Iterated and doubly iterated infinite Ramsey theorems
   (`Finset.exists_antitone_infinite_kSubsets_subset`,
   `Finset.exists_antitone_infinite_kSubsets_subset_family`)**: Canonical recursive construction of
   antitone chains `X ⊇ X₀ ⊇ X₁ ⊇ ⋯` of infinite subsets that stabilize finite covers (and finite
   families of finite covers) simultaneously at every arity `k : ℕ`.
5. **Sharpness witnesses**: Counterexamples showing failure for countable palettes at `1 ≤ k` via
   `min'` (`Finset.not_exists_infinite_isUniformMono_minNat`) and membership covers
   (`Finset.not_exists_infinite_kSubsets_subset_memNat`), contrasted with arity `0`
   (`Finset.exists_infinite_isUniformMono_zero`), together with failure on finite ground sets
   (`Finset.not_exists_infinite_subset_of_finite`).

## Main declarations

- `Set.iInter_iUnion_eq_iUnion_pi_iInter`, `Set.subset_iUnion_pi_iInter`,
  `Set.iUnion_pi_iInter_eq_univ`: unconditional product-intersection Boolean distributivity laws.
- `Finset.kSubsets`, `Finset.kSubsets_def`, `Finset.mem_kSubsets`, `Finset.kSubsets_zero`,
  `Finset.kSubsets_one`, `Finset.kSubsets_mono`, `Finset.nonempty_kSubsets`,
  `Finset.infinite_kSubsets`: $k$-element subset families `[Y]^k` and their cardinality and
  infinitude properties.
- `Finset.forall_subset_isUniformMono_iff`, `Finset.exists_infinite_isUniformMono`,
  `Finset.exists_infinite_isUniformMono_univ`, `Finset.exists_infinite_kSubsets_subset`,
  `Finset.exists_infinite_kSubsets_subset_univ`: infinite Ramsey's theorem in coloring and
  finite-cover forms.
- `Finset.exists_antitone_infinite_kSubsets_subset`, `Finset.kSubsets_antitone_subset`,
  `Finset.exists_antitone_infinite_kSubsets_subset_family`,
  `Finset.kSubsets_antitone_subset_family`: iterated and doubly iterated infinite Ramsey theorems
  across all arities `k : ℕ`.
- `Finset.not_exists_infinite_isUniformMono_minNat`,
  `Finset.not_exists_infinite_kSubsets_subset_memNat`,
  `Finset.exists_infinite_isUniformMono_zero`,
  `Finset.not_exists_infinite_subset_of_finite`: palette-finiteness and ground-set-infinitude
  sharpness witnesses.

## References

* Melvyn B. Nathanson, *Multiplicative representations of integers and Ramsey's theorem*,
  arXiv:2011.13513 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Set

section PiCoverDistributivity

/-- Unconditional Boolean distributivity of an indexed intersection of indexed unions into an
indexed union over the dependent product `∀ i, J i` of indexed intersections. Holds even when `I`,
`J i`, or `α` is empty. -/
theorem iInter_iUnion_eq_iUnion_pi_iInter {α I : Type*} {J : I → Type*}
    (C : ∀ i, J i → Set α) :
    (⋂ i, ⋃ j, C i j) = ⋃ f : (∀ i, J i), ⋂ i, C i (f i) := by
  ext x
  simp only [mem_iInter, mem_iUnion]
  exact ⟨fun hx ↦ by choose f hf using hx; exact ⟨f, hf⟩, fun ⟨f, hf⟩ i ↦ ⟨f i, hf i⟩⟩

/-- If a set `S` is covered by `⋃ j, C i j` for each index `i : I`, then `S` is contained in the
union over all choice functions `f : ∀ i, J i` of `⋂ i, C i (f i)`. -/
theorem subset_iUnion_pi_iInter {α I : Type*} {J : I → Type*} {S : Set α}
    (C : ∀ i, J i → Set α) (hC : ∀ i, S ⊆ ⋃ j, C i j) :
    S ⊆ ⋃ f : (∀ i, J i), ⋂ i, C i (f i) := by
  rw [← iInter_iUnion_eq_iUnion_pi_iInter]
  exact subset_iInter hC

/-- If `(⋃ j, C i j) = Set.univ` for every `i : I`, then the union over all choice functions
`f : ∀ i, J i` of `⋂ i, C i (f i)` equals `Set.univ`. Holds unconditionally even when `I` or `Y`
is empty. -/
theorem iUnion_pi_iInter_eq_univ {Y I : Type*} {J : I → Type*}
    (C : ∀ i, J i → Set Y) (hC : ∀ i, (⋃ j, C i j) = Set.univ) :
    (⋃ f : (∀ i, J i), ⋂ i, C i (f i)) = Set.univ :=
  univ_subset_iff.mp (subset_iUnion_pi_iInter C fun i ↦ (hC i).ge)

end PiCoverDistributivity

end Set

namespace Finset

/-! ### 1. Finite `k`-Element Subset Families -/

section KSubsets

/-- The family `[Y]^k` of `k`-element finite subsets of `V` whose underlying set is contained in
`Y : Set V`. -/
def kSubsets {V : Type*} (Y : Set V) (k : ℕ) : Set (Finset V) :=
  {e : Finset V | (e : Set V) ⊆ Y ∧ e.card = k}

/-- Definitional equality for `Finset.kSubsets`. -/
lemma kSubsets_def {V : Type*} (Y : Set V) (k : ℕ) :
    kSubsets Y k = {e : Finset V | (e : Set V) ⊆ Y ∧ e.card = k} := by rfl

/-- Membership characterization for `Finset.kSubsets`. -/
@[simp, grind =]
lemma mem_kSubsets {V : Type*} {Y : Set V} {k : ℕ} {e : Finset V} :
    e ∈ kSubsets Y k ↔ (e : Set V) ⊆ Y ∧ e.card = k := by rfl

/-- At arity `0`, `kSubsets Y 0` consists solely of the empty `Finset`. -/
@[simp]
theorem kSubsets_zero {V : Type*} (Y : Set V) : kSubsets Y 0 = {∅} := by
  ext e
  simp only [mem_kSubsets, card_eq_zero, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩

/-- At arity `1`, `kSubsets Y 1` is the image of `Y` under the singleton map `y ↦ {y}`. -/
theorem kSubsets_one {V : Type*} (Y : Set V) :
    kSubsets Y 1 = (fun y : V ↦ ({y} : Finset V)) '' Y := by
  ext e
  rw [mem_kSubsets, Set.mem_image]
  refine ⟨fun ⟨heY, he1⟩ ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := card_eq_one.mp he1
    exact ⟨y, heY (mem_singleton_self y), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa using hy, card_singleton y⟩

/-- Membership of a singleton `{y}` in `kSubsets Y 1`. -/
lemma singleton_mem_kSubsets_one_iff {V : Type*} {Y : Set V} {y : V} :
    ({y} : Finset V) ∈ kSubsets Y 1 ↔ y ∈ Y := by
  simp

/-- For positive arity `1 ≤ k`, the empty set has no `k`-element subsets. -/
theorem kSubsets_empty_of_pos {V : Type*} {k : ℕ} (hk : 1 ≤ k) :
    kSubsets (∅ : Set V) k = ∅ := by
  ext e
  simp only [mem_kSubsets, Set.subset_empty_iff, coe_eq_empty, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro rfl
  rw [card_empty]
  omega

/-- Monotonicity of `Finset.kSubsets` in the ground set `Y`. -/
theorem kSubsets_mono {V : Type*} {Y Z : Set V} {k : ℕ} (hYZ : Y ⊆ Z) :
    kSubsets Y k ⊆ kSubsets Z k :=
  fun _ ⟨heY, hek⟩ ↦ ⟨heY.trans hYZ, hek⟩

/-- Every infinite subset `Y : Set V` contains at least one `k`-element `Finset` for each
`k : ℕ`. -/
theorem nonempty_kSubsets {V : Type*} {Y : Set V} (hY : Y.Infinite) (k : ℕ) :
    (kSubsets Y k).Nonempty :=
  hY.exists_subset_card_eq k

/-- For `1 ≤ k`, the family `kSubsets Y k` of `k`-element subsets of an infinite set `Y : Set V`
is infinite. -/
theorem infinite_kSubsets {V : Type*} {Y : Set V} (hY : Y.Infinite) {k : ℕ} (hk : 1 ≤ k) :
    (kSubsets Y k).Infinite := by
  classical
  obtain ⟨T, hTY, hTcard⟩ := nonempty_kSubsets hY (k - 1)
  have hdiff : (Y \ (T : Set V)).Infinite := hY.sdiff T.finite_toSet
  have hinj : Set.InjOn (fun y : V ↦ insert y T) (Y \ (T : Set V)) := by
    rintro y₁ ⟨-, hy₁T⟩ y₂ ⟨-, hy₂T⟩ heq
    dsimp only at heq
    have hmem : y₁ ∈ insert y₂ T := heq ▸ mem_insert_self y₁ T
    rcases mem_insert.mp hmem with rfl | hy₁T'
    · rfl
    · exact (hy₁T hy₁T').elim
  refine (hdiff.image hinj).mono ?_
  rintro _ ⟨y, ⟨hyY, hyT⟩, rfl⟩
  rw [mem_kSubsets, coe_insert]
  refine ⟨Set.insert_subset hyY hTY, ?_⟩
  have hyT' : y ∉ T := hyT
  rw [card_insert_of_notMem hyT', hTcard]
  omega

end KSubsets

/-! ### 2. Infinite Ramsey's Theorem in Coloring and Finite-Cover Forms -/

section InfiniteRamsey

/-- Equivalence between `k`-uniform monochromaticity of all finite subsets `S ⊆ Y` and pointwise
constancy of `c` on `kSubsets Y k`. -/
theorem forall_subset_isUniformMono_iff {V κ : Type*} {k : ℕ}
    {c : {e : Finset V // e.card = k} → κ} {i : κ} {Y : Set V} :
    (∀ S : Finset V, (S : Set V) ⊆ Y → IsUniformMono k c i S) ↔
      ∀ (e : Finset V) (he : e.card = k), e ∈ kSubsets Y k → c ⟨e, he⟩ = i := by
  refine ⟨fun h e he heY ↦ isUniformMono_iff.mp (h e heY.1) e he Subset.rfl,
    fun h S hSY ↦ isUniformMono_iff.mpr fun e he heS ↦ ?_⟩
  exact h e he ⟨(coe_subset.mpr heS).trans hSY, he⟩

/-- Infinite Ramsey's theorem (coloring form): for every arity `k : ℕ`, infinite subset
`X : Set V`, nonempty finite palette `κ`, and `k`-uniform coloring
`c : {e : Finset V // e.card = k} → κ`, there exist an infinite subset `Y ⊆ X` and a color
`i : κ` such that every finite subset `S ⊆ Y` satisfies `Finset.IsUniformMono k c i S`. -/
theorem exists_infinite_isUniformMono {V κ : Type*} [Finite κ] [Nonempty κ] (k : ℕ)
    {X : Set V} (hX : X.Infinite) (c : {e : Finset V // e.card = k} → κ) :
    ∃ (Y : Set V) (i : κ), Y ⊆ X ∧ Y.Infinite ∧
      ∀ S : Finset V, (S : Set V) ⊆ Y → IsUniformMono k c i S := by
  induction k generalizing X with
  | zero =>
    refine ⟨X, c ⟨∅, card_empty⟩, Set.Subset.rfl, hX, fun S _ ↦ isUniformMono_iff.mpr ?_⟩
    intro e he _
    obtain rfl : e = ∅ := card_eq_zero.mp he
    rfl
  | succ k ih =>
    classical
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    let vOf : {Z : Set V // Z ⊆ X ∧ Z.Infinite} → V := fun U ↦ U.property.2.nonempty.some
    have hvOf_mem : ∀ U : {Z : Set V // Z ⊆ X ∧ Z.Infinite}, vOf U ∈ U.val :=
      fun U ↦ U.property.2.nonempty.some_mem
    let cOf : ∀ U : {Z : Set V // Z ⊆ X ∧ Z.Infinite}, {d : Finset V // d.card = k} → κ :=
      fun U d ↦
        if hd : vOf U ∈ d.val then i₀
        else c ⟨insert (vOf U) d.val, by rw [card_insert_of_notMem hd, d.property]⟩
    have hStep : ∀ U : {Z : Set V // Z ⊆ X ∧ Z.Infinite},
        ∃ (W : Set V) (j : κ), W ⊆ U.val \ {vOf U} ∧ W.Infinite ∧
          ∀ S : Finset V, (S : Set V) ⊆ W → IsUniformMono k (cOf U) j S :=
      fun U ↦ ih (U.property.2.sdiff (Set.finite_singleton (vOf U))) (cOf U)
    let nextU : {Z : Set V // Z ⊆ X ∧ Z.Infinite} → {Z : Set V // Z ⊆ X ∧ Z.Infinite} :=
      fun U ↦ ⟨(hStep U).choose,
        ((hStep U).choose_spec.choose_spec.1.trans Set.sdiff_subset).trans U.property.1,
        (hStep U).choose_spec.choose_spec.2.1⟩
    let seq : ℕ → {Z : Set V // Z ⊆ X ∧ Z.Infinite} :=
      Nat.rec ⟨X, Set.Subset.rfl, hX⟩ (fun _ U ↦ nextU U)
    let x : ℕ → V := fun m ↦ vOf (seq m)
    let col : ℕ → κ := fun m ↦ (hStep (seq m)).choose_spec.choose
    have hseq_succ_sub : ∀ m : ℕ, (seq (m + 1)).val ⊆ (seq m).val \ {x m} :=
      fun m ↦ (hStep (seq m)).choose_spec.choose_spec.1
    have hseq_anti : Antitone (fun m ↦ (seq m).val) :=
      antitone_nat_of_succ_le fun m ↦ (hseq_succ_sub m).trans Set.sdiff_subset
    have hx_mem_succ : ∀ {m n : ℕ}, m < n → x n ∈ (seq (m + 1)).val :=
      fun hmn ↦ hseq_anti (Nat.succ_le_of_lt hmn) (hvOf_mem (seq _))
    have hx_ne : ∀ {m n : ℕ}, m < n → x m ≠ x n := by
      intro m n hmn h_eq
      have hmem := hseq_succ_sub m (hx_mem_succ hmn)
      exact hmem.2 (Set.mem_singleton_iff.mpr h_eq.symm)
    have hx_inj : Function.Injective x := by
      intro m n h_eq
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact (hx_ne hlt h_eq).elim
      · rfl
      · exact (hx_ne hgt h_eq.symm).elim
    have hcol_insert : ∀ (m : ℕ) (d : Finset V) (hd : d.card = k),
        (d : Set V) ⊆ (seq (m + 1)).val → (hxm : x m ∉ d) →
        c ⟨insert (x m) d, by rw [card_insert_of_notMem hxm, hd]⟩ = col m := by
      intro m d hd hd_sub hxm
      have hmono :=
        isUniformMono_iff.mp ((hStep (seq m)).choose_spec.choose_spec.2.2 d hd_sub) d hd Subset.rfl
      simpa only [cOf, x, hxm, ↓reduceDIte] using hmono
    obtain ⟨i_star, hi_inf⟩ := Finite.exists_infinite_fiber col
    have hM_inf : (col ⁻¹' {i_star}).Infinite := Set.infinite_coe_iff.mp hi_inf
    refine ⟨x '' (col ⁻¹' {i_star}), i_star, ?_, hM_inf.image hx_inj.injOn, ?_⟩
    · rintro _ ⟨m, -, rfl⟩
      exact (seq m).property.1 (hvOf_mem (seq m))
    · rw [forall_subset_isUniformMono_iff]
      intro e he heY
      have hex_idx : ∀ v : e, ∃ m ∈ col ⁻¹' {i_star}, x m = v.val := fun v ↦ heY.1 v.property
      choose g hgM hgx using hex_idx
      let F : Finset ℕ := univ.image g
      have hF_img : F.image x = e := by
        ext u
        simp only [F, mem_image, mem_univ, true_and, Subtype.exists]
        refine ⟨?_, fun hu ↦ ⟨g ⟨u, hu⟩, ⟨u, hu, rfl⟩, hgx ⟨u, hu⟩⟩⟩
        rintro ⟨m, ⟨v, hv, rfl⟩, rfl⟩
        exact (hgx ⟨v, hv⟩).symm ▸ hv
      have hF_card : F.card = k + 1 := by
        rw [← card_image_of_injective F hx_inj, hF_img, he]
      have hF_sub : (F : Set ℕ) ⊆ col ⁻¹' {i_star} := by
        intro m hm
        obtain ⟨v, -, rfl⟩ := mem_image.mp hm
        exact hgM v
      have hF_ne : F.Nonempty := card_pos.mp (by omega)
      let m₀ : ℕ := F.min' hF_ne
      have hm₀_mem : m₀ ∈ F := min'_mem F hF_ne
      have hm₀_col : col m₀ = i_star := Set.mem_singleton_iff.mp (hF_sub hm₀_mem)
      let F' : Finset ℕ := F.erase m₀
      let d : Finset V := F'.image x
      have hF'_card : F'.card = k := by
        dsimp only [F']
        have h1 := card_erase_add_one hm₀_mem
        omega
      have hd_card : d.card = k := (card_image_of_injective F' hx_inj).trans hF'_card
      have hd_sub : (d : Set V) ⊆ (seq (m₀ + 1)).val := by
        intro u hu
        obtain ⟨n, hnF', rfl⟩ := mem_image.mp hu
        obtain ⟨hne, hnF⟩ := mem_erase.mp hnF'
        have hlt : m₀ < n := lt_of_le_of_ne (min'_le F n hnF) hne.symm
        exact hx_mem_succ hlt
      have hxm₀_notMem : x m₀ ∉ d := by
        intro hmem
        exact (hseq_succ_sub m₀ (hd_sub hmem)).2 rfl
      have hins : insert (x m₀) d = e := by
        dsimp only [d, F']
        rw [← image_insert, insert_erase hm₀_mem, hF_img]
      have hc_eq := hcol_insert m₀ d hd_card hd_sub hxm₀_notMem
      exact (congrArg c (Subtype.ext hins.symm)).trans (hc_eq.trans hm₀_col)

/-- Infinite Ramsey's theorem on the whole infinite vertex type `V`: every `k`-uniform coloring
into a nonempty finite palette `κ` admits an infinite monochromatic subset `Y : Set V`. -/
theorem exists_infinite_isUniformMono_univ {V κ : Type*} [Infinite V] [Finite κ] [Nonempty κ]
    (k : ℕ) (c : {e : Finset V // e.card = k} → κ) :
    ∃ (Y : Set V) (i : κ), Y.Infinite ∧
      ∀ S : Finset V, (S : Set V) ⊆ Y → IsUniformMono k c i S := by
  obtain ⟨Y, i, -, hYinf, hmono⟩ := exists_infinite_isUniformMono k Set.infinite_univ c
  exact ⟨Y, i, hYinf, hmono⟩

/-- Infinite Ramsey's theorem (finite-cover form): if `X : Set V` is infinite, `κ` is finite, and
`kSubsets X k ⊆ ⋃ j, C j`, then there exist an infinite subset `Y ⊆ X` and an index `j : κ` with
`kSubsets Y k ⊆ C j`. Note that `[Nonempty κ]` is not assumed because `kSubsets X k` is nonempty. -/
theorem exists_infinite_kSubsets_subset {V κ : Type*} [Finite κ] {X : Set V}
    (hX : X.Infinite) {k : ℕ} (C : κ → Set (Finset V))
    (hC : kSubsets X k ⊆ ⋃ j, C j) :
    ∃ Y : Set V, Y ⊆ X ∧ Y.Infinite ∧ ∃ j : κ, kSubsets Y k ⊆ C j := by
  classical
  obtain ⟨e₀, he₀⟩ := nonempty_kSubsets hX k
  obtain ⟨j₀, -⟩ := Set.mem_iUnion.mp (hC he₀)
  let c : {e : Finset V // e.card = k} → κ := fun e ↦
    if he : e.val ∈ kSubsets X k then (Set.mem_iUnion.mp (hC he)).choose else j₀
  obtain ⟨Y, j, hYX, hYinf, hmono⟩ := @exists_infinite_isUniformMono V κ ‹_› ⟨j₀⟩ k X hX c
  refine ⟨Y, hYX, hYinf, j, fun e heY ↦ ?_⟩
  have heX : e ∈ kSubsets X k := kSubsets_mono hYX heY
  have hcj : c ⟨e, heY.2⟩ = j := forall_subset_isUniformMono_iff.mp hmono e heY.2 heY
  have hmem : e ∈ C ((Set.mem_iUnion.mp (hC heX)).choose) :=
    (Set.mem_iUnion.mp (hC heX)).choose_spec
  have hdef : c ⟨e, heY.2⟩ = (Set.mem_iUnion.mp (hC heX)).choose := by
    simp only [c, heX, ↓reduceDIte]
  exact (hdef.symm.trans hcj) ▸ hmem

/-- Ambient finite-cover specialization of infinite Ramsey's theorem on `[Infinite V]`. -/
theorem exists_infinite_kSubsets_subset_univ {V κ : Type*} [Infinite V] [Finite κ] {k : ℕ}
    (C : κ → Set (Finset V)) (hC : kSubsets Set.univ k ⊆ ⋃ j, C j) :
    ∃ Y : Set V, Y.Infinite ∧ ∃ j : κ, kSubsets Y k ⊆ C j := by
  obtain ⟨Y, -, hYinf, hYC⟩ := exists_infinite_kSubsets_subset Set.infinite_univ C hC
  exact ⟨Y, hYinf, hYC⟩

end InfiniteRamsey

/-! ### 3. Iterated and Doubly Iterated Infinite Ramsey Theorems -/

section IteratedInfiniteRamsey

/-- Iterated infinite Ramsey's theorem across all arities `k : ℕ`: given finite index types
`κ k` and covers `kSubsets X k ⊆ ⋃ j, C k j` on an infinite set `X : Set V`, there exist an
antitone chain `X ⊇ Xseq 0 ⊇ Xseq 1 ⊇ ⋯` of infinite subsets and indices `ε k : κ k` such that
`kSubsets (Xseq k) k ⊆ C k (ε k)` for every `k : ℕ`. -/
theorem exists_antitone_infinite_kSubsets_subset {V : Type*} {κ : ℕ → Type*}
    [∀ k, Finite (κ k)] {X : Set V} (hX : X.Infinite)
    (C : ∀ k, κ k → Set (Finset V)) (hC : ∀ k, kSubsets X k ⊆ ⋃ j, C k j) :
    ∃ (Xseq : ℕ → Set V) (ε : ∀ k, κ k),
      Xseq 0 ⊆ X ∧ Antitone Xseq ∧ (∀ k, (Xseq k).Infinite) ∧
        ∀ k, kSubsets (Xseq k) k ⊆ C k (ε k) := by
  let State : ℕ → Type _ := fun k ↦
    {Y : Set V // Y ⊆ X ∧ Y.Infinite ∧ ∃ j : κ k, kSubsets Y k ⊆ C k j}
  have h0 := exists_infinite_kSubsets_subset hX (C 0) (hC 0)
  let st0 : State 0 := ⟨h0.choose, h0.choose_spec⟩
  have hStep : ∀ (k : ℕ) (st : State k),
      ∃ Y : Set V, Y ⊆ st.val ∧ Y.Infinite ∧ ∃ j : κ (k + 1), kSubsets Y (k + 1) ⊆ C (k + 1) j :=
    fun k st ↦ exists_infinite_kSubsets_subset st.property.2.1 (C (k + 1))
      ((kSubsets_mono st.property.1).trans (hC (k + 1)))
  let nextSt : ∀ (k : ℕ), State k → State (k + 1) := fun k st ↦
    ⟨(hStep k st).choose, (hStep k st).choose_spec.1.trans st.property.1,
        (hStep k st).choose_spec.2⟩
  let stSeq : ∀ k : ℕ, State k := Nat.rec st0 nextSt
  refine ⟨fun k ↦ (stSeq k).val, fun k ↦ (stSeq k).property.2.2.choose, (stSeq 0).property.1, ?_,
    fun k ↦ (stSeq k).property.2.1, fun k ↦ (stSeq k).property.2.2.choose_spec⟩
  exact antitone_nat_of_succ_le fun k ↦ (hStep k (stSeq k)).choose_spec.1

/-- Persistence of `kSubsets (Xseq n) k ⊆ C k` along an antitone sequence `Xseq` for `k ≤ n`. -/
theorem kSubsets_antitone_subset {V : Type*} {Xseq : ℕ → Set V} (hanti : Antitone Xseq)
    {C : ℕ → Set (Finset V)} (hC : ∀ k, kSubsets (Xseq k) k ⊆ C k) {k n : ℕ} (hkn : k ≤ n) :
    kSubsets (Xseq n) k ⊆ C k :=
  (kSubsets_mono (hanti hkn)).trans (hC k)

/-- Doubly iterated infinite Ramsey's theorem across finite families of finite covers: given
finite index types `I k` and `J k i` and covers `kSubsets X k ⊆ ⋃ j, C k i j` on an infinite set
`X : Set V`, there exist an antitone chain `X ⊇ Xseq 0 ⊇ Xseq 1 ⊇ ⋯` of infinite subsets and
indices `ε k i : J k i` with `kSubsets (Xseq k) k ⊆ C k i (ε k i)` for all `k` and `i : I k`.
Holds unconditionally even when `I k` is empty. -/
theorem exists_antitone_infinite_kSubsets_subset_family {V : Type*} {I : ℕ → Type*}
    {J : ∀ k, I k → Type*} [∀ k, Finite (I k)] [∀ k i, Finite (J k i)] {X : Set V}
    (hX : X.Infinite) (C : ∀ k (i : I k), J k i → Set (Finset V))
    (hC : ∀ k i, kSubsets X k ⊆ ⋃ j, C k i j) :
    ∃ (Xseq : ℕ → Set V) (ε : ∀ k (i : I k), J k i),
      Xseq 0 ⊆ X ∧ Antitone Xseq ∧ (∀ k, (Xseq k).Infinite) ∧
        ∀ k i, kSubsets (Xseq k) k ⊆ C k i (ε k i) := by
  let D : ∀ k, (∀ i : I k, J k i) → Set (Finset V) := fun k f ↦ ⋂ i, C k i (f i)
  have hD : ∀ k, kSubsets X k ⊆ ⋃ f, D k f :=
    fun k ↦ Set.subset_iUnion_pi_iInter (C k) (hC k)
  obtain ⟨Xseq, ε, hX0, hanti, hinf, hsub⟩ :=
    exists_antitone_infinite_kSubsets_subset hX D hD
  exact ⟨Xseq, ε, hX0, hanti, hinf, fun k i ↦ (hsub k).trans (Set.iInter_subset _ i)⟩

/-- Persistence of `kSubsets (Xseq n) k ⊆ C k i` along an antitone sequence `Xseq` for `k ≤ n`
and `i : I k`. -/
theorem kSubsets_antitone_subset_family {V : Type*} {I : ℕ → Type*} {Xseq : ℕ → Set V}
    (hanti : Antitone Xseq) {C : ∀ k, I k → Set (Finset V)}
    (hC : ∀ k i, kSubsets (Xseq k) k ⊆ C k i) {k n : ℕ} (hkn : k ≤ n) (i : I k) :
    kSubsets (Xseq n) k ⊆ C k i :=
  (kSubsets_mono (hanti hkn)).trans (hC k i)

end IteratedInfiniteRamsey

/-! ### 4. Sharpness of Palette Finiteness and Ground-Set Infinitude -/

section Sharpness

/-- Sharpness of palette finiteness in `Finset.exists_infinite_isUniformMono`: for `1 ≤ k`,
coloring every `k`-element subset `e` of `ℕ` by its minimum `e.min'` into the countable palette
`ℕ` admits no infinite monochromatic subset `Y : Set ℕ`. -/
theorem not_exists_infinite_isUniformMono_minNat {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ (Y : Set ℕ) (i : ℕ), Y.Infinite ∧
      ∀ S : Finset ℕ, (S : Set ℕ) ⊆ Y →
        IsUniformMono k (fun e ↦ e.val.min' (Finset.card_pos.mp (by omega))) i S := by
  rintro ⟨Y, i, hYinf, hmono⟩
  have hdiff : (Y \ (range (i + 1) : Set ℕ)).Infinite := hYinf.sdiff (finite_toSet _)
  obtain ⟨S, hSdiff, hScard⟩ := nonempty_kSubsets hdiff k
  have hSY : (S : Set ℕ) ⊆ Y := hSdiff.trans Set.sdiff_subset
  have hmin_eq : S.min' (card_pos.mp (by omega)) = i :=
    isUniformMono_iff.mp (hmono S hSY) S hScard Subset.rfl
  have hmin_mem : S.min' (card_pos.mp (by omega)) ∈ S := min'_mem S (card_pos.mp (by omega))
  have hnot_range : S.min' (card_pos.mp (by omega)) ∉ (range (i + 1) : Set ℕ) :=
    (hSdiff hmin_mem).2
  rw [coe_range, Set.mem_Iio] at hnot_range
  omega

/-- Sharpness of index finiteness in `Finset.exists_infinite_kSubsets_subset`: for `1 ≤ k`, the
countable cover `C i = {e : Finset ℕ | i ∈ e}` covers `kSubsets Set.univ k`, yet no infinite
`Y : Set ℕ` satisfies `kSubsets Y k ⊆ C i` for any single `i : ℕ`. -/
theorem not_exists_infinite_kSubsets_subset_memNat {k : ℕ} (hk : 1 ≤ k) :
    (kSubsets (Set.univ : Set ℕ) k ⊆ ⋃ i : ℕ, {e : Finset ℕ | i ∈ e}) ∧
      ¬ ∃ (Y : Set ℕ) (i : ℕ), Y.Infinite ∧ kSubsets Y k ⊆ {e : Finset ℕ | i ∈ e} := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := card_pos.mp (he.2 ▸ hk)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · rintro ⟨Y, i, hYinf, hsub⟩
    obtain ⟨e, hediff, hecard⟩ := nonempty_kSubsets (hYinf.sdiff (Set.finite_singleton i)) k
    have hi_mem : i ∈ e := hsub ⟨hediff.trans Set.sdiff_subset, hecard⟩
    exact (hediff hi_mem).2 rfl

/-- Contrast at arity `0`: for any nonempty palette `κ` (even infinite), every `0`-uniform
coloring on an infinite set `X : Set V` makes `X` itself monochromatic in color `c ⟨∅, _⟩`. -/
theorem exists_infinite_isUniformMono_zero {V κ : Type*} {X : Set V} (hX : X.Infinite)
    (c : {e : Finset V // e.card = 0} → κ) :
    ∃ (Y : Set V) (i : κ), Y ⊆ X ∧ Y.Infinite ∧
      ∀ S : Finset V, (S : Set V) ⊆ Y → IsUniformMono 0 c i S := by
  refine ⟨X, c ⟨∅, card_empty⟩, Set.Subset.rfl, hX, fun _ _ ↦ isUniformMono_iff.mpr ?_⟩
  intro e he _
  obtain rfl : e = ∅ := card_eq_zero.mp he
  rfl

/-- Sharpness of ground-set infinitude: a finite set `X : Set V` contains no infinite subset
`Y ⊆ X`. -/
theorem not_exists_infinite_subset_of_finite {V : Type*} {X : Set V} (hX : X.Finite) :
    ¬ ∃ Y : Set V, Y ⊆ X ∧ Y.Infinite := by
  rintro ⟨Y, hYX, hYinf⟩
  exact hYinf (hX.subset hYX)

end Sharpness

end Finset
