module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Stone--Čech Filter Closures and Coideal Extension

This module develops the Stone--Čech filter-closure correspondence and coideal ultrafilter
extension machinery on `Ultrafilter S` (the Stone--Čech compactification $\beta S$ of a discrete
type `S`):

1. **Filter closures (`Ultrafilter.filterClosed`)**: for `K : Filter S`, the closed compact subset
   $\overline{K} = \{ p \in \beta S : p \le K \}$ (in Mathlib's reverse-inclusion order on filters,
   i.e. $\{ p \in \beta S : K \subseteq p \}$ as set collections), with intersection
   characterizations, closedness, compactness, nonemptiness iff `K.NeBot`, monotonicity, and values
   at `⊥`, `⊤`, `𝓟 s`, `pure a`, `⊓`, `⊔`, `⨅`, and `sInf`.
2. **Coideals (`Ultrafilter.coideal`)**: the dual family $\mathcal{L}(K) = \{ A \subseteq S :
   A^c \notin K \}$ of `K`-frequently-hit sets, equivalences with `(K ⊓ 𝓟 A).NeBot` and
   intersecting every member of `K`, upward closure, partition regularity, and specialization to
   `⊥`, `⊤`, `𝓟 s`, and single ultrafilters.
3. **Coideal ultrafilter extension**: the characterization of `filterClosed K` as the ultrafilters
   contained in `coideal K`, and the extension theorem producing `p ∈ filterClosed K` extending any
   intersection-closed family `ℬ ⊆ coideal K` when `K.NeBot`.
4. **Inverse map and closed/compact bijections**: `Ultrafilter.ofClosed C = ⨆ p ∈ C, (p : Filter S)`
   (set-theoretic intersection of ultrafilters in `C`), `filterClosed (ofClosed C) = closure C`,
   `ofClosed (filterClosed K) = K`, and the equivalences `Ultrafilter.filterClosedClosedEquiv`
   and `Ultrafilter.filterClosedCompactEquiv`.
5. **Concrete witnesses on `ℕ`**: `Filter.cofinite` witnesses nonemptiness via
   `Filter.hyperfilter ℕ`, exclusion of `pure 0`, membership of `{ n : ℕ | Even n }` in
   `coideal Filter.cofinite`, exclusion of `{0}`, and sharpness of binary-intersection closure.

## Main declarations

- `Ultrafilter.filterClosed`, `Ultrafilter.filterClosed_def`, `Ultrafilter.mem_filterClosed_iff`,
  `Ultrafilter.filterClosed_eq_iInter`, `Ultrafilter.isClosed_filterClosed`,
  `Ultrafilter.isCompact_filterClosed`, `Ultrafilter.nonempty_filterClosed_iff`,
  `Ultrafilter.filterClosed_mono`, `Ultrafilter.filterClosed_bot`, `Ultrafilter.filterClosed_top`,
  `Ultrafilter.filterClosed_principal`, `Ultrafilter.filterClosed_principal_eq_closure`.
- `Ultrafilter.coideal`, `Ultrafilter.coideal_def`, `Ultrafilter.mem_coideal_iff`,
  `Ultrafilter.mem_coideal_iff_forall_inter_nonempty`, `Ultrafilter.univ_mem_coideal`,
  `Ultrafilter.empty_notMem_coideal`, `Ultrafilter.coideal_mono`.
- `Ultrafilter.filterClosed_eq_subset_coideal`,
  `Ultrafilter.mem_filterClosed_iff_subset_coideal`,
  `Ultrafilter.exists_mem_filterClosed_of_inter_closed`.
- `Ultrafilter.ofClosed`, `Ultrafilter.ofClosed_def`, `Ultrafilter.mem_ofClosed_iff`,
  `Ultrafilter.ofClosed_mono`, `Ultrafilter.ofClosed_filterClosed`,
  `Ultrafilter.filterClosed_ofClosed`, `Ultrafilter.filterClosed_ofClosed_of_isClosed`,
  `Ultrafilter.neBot_ofClosed_iff`, `Ultrafilter.filterClosedClosedEquiv`,
  `Ultrafilter.filterClosedCompactEquiv`.
- `Ultrafilter.hyperfilter_mem_filterClosed_cofinite`,
  `Ultrafilter.nonempty_filterClosed_cofinite`,
  `Ultrafilter.pure_zero_notMem_filterClosed_cofinite`,
  `Ultrafilter.even_mem_coideal_cofinite`, `Ultrafilter.odd_mem_coideal_cofinite`,
  `Ultrafilter.singleton_zero_notMem_coideal_cofinite`.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

namespace Ultrafilter

open Filter Set Topology

universe u

/-! ### 1. Filter closures in `Ultrafilter S` -/

section FilterClosed

variable {S : Type u}

/-- The closed subset of `Ultrafilter S` consisting of all ultrafilters extending a filter
`K : Filter S`, i.e. satisfying `(p : Filter S) ≤ K` (equivalently `∀ A ∈ K, A ∈ p`). -/
def filterClosed (K : Filter S) : Set (Ultrafilter S) := { p : Ultrafilter S | (p : Filter S) ≤ K }

/-- Definitional unfolding of `Ultrafilter.filterClosed`. -/
theorem filterClosed_def (K : Filter S) :
    filterClosed K = { p : Ultrafilter S | (p : Filter S) ≤ K } := by rfl

@[simp, grind =]
theorem mem_filterClosed_iff {K : Filter S} {p : Ultrafilter S} :
    p ∈ filterClosed K ↔ (p : Filter S) ≤ K := by rfl

/-- `filterClosed K` is the intersection of the basic clopen sets `{ p | A ∈ p }` over `A ∈ K`. -/
theorem filterClosed_eq_iInter (K : Filter S) :
    filterClosed K = ⋂ A ∈ K, { p : Ultrafilter S | A ∈ p } := by
  ext p
  simp [Filter.le_def]

/-- Every filter closure `filterClosed K` is closed in `Ultrafilter S`. -/
theorem isClosed_filterClosed (K : Filter S) : IsClosed (filterClosed K) := by
  rw [filterClosed_eq_iInter]
  exact isClosed_biInter fun A _ ↦ ultrafilter_isClosed_basic A

/-- Every filter closure `filterClosed K` is compact in `Ultrafilter S`. -/
theorem isCompact_filterClosed (K : Filter S) : IsCompact (filterClosed K) :=
  (isClosed_filterClosed K).isCompact

/-- `filterClosed K` is nonempty if and only if `K` is a proper filter (`K.NeBot`). -/
theorem nonempty_filterClosed_iff {K : Filter S} : (filterClosed K).Nonempty ↔ K.NeBot :=
  Filter.exists_ultrafilter_iff

/-- `Ultrafilter.filterClosed` is monotone with respect to Mathlib's filter ordering. -/
@[mono, gcongr]
theorem filterClosed_mono : Monotone (filterClosed : Filter S → Set (Ultrafilter S)) :=
  fun _ _ h _ hp ↦ hp.trans h

/-- The filter closure of the improper filter `⊥` is empty. -/
@[simp]
theorem filterClosed_bot : filterClosed (⊥ : Filter S) = ∅ := by ext p; simp [p.neBot.ne]

/-- The filter closure of the indiscrete filter `⊤` is the whole space `Ultrafilter S`. -/
@[simp]
theorem filterClosed_top : filterClosed (⊤ : Filter S) = Set.univ := by ext p; simp

/-- The filter closure of a principal filter `𝓟 s` is the basic clopen set `{ p | s ∈ p }`. -/
@[simp]
theorem filterClosed_principal (s : Set S) :
    filterClosed (𝓟 s) = { p : Ultrafilter S | s ∈ p } := by ext p; simp

/-- The filter closure of `𝓟 s` equals the topological closure of `pure '' s` in
`Ultrafilter S`. -/
theorem filterClosed_principal_eq_closure (s : Set S) :
    filterClosed (𝓟 s) = closure (pure '' s) := by
  ext p
  rw [filterClosed_principal, mem_ofPred_eq, ultrafilterBasis_is_basis.mem_closure_iff]
  constructor
  · rintro hs _ ⟨A, rfl⟩ hpA
    obtain ⟨x, hxA, hxs⟩ := p.nonempty_of_mem (inter_mem hpA hs)
    exact ⟨pure x, hxA, mem_image_of_mem pure hxs⟩
  · intro h
    by_contra hs
    have hsc : sᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hs
    obtain ⟨q, hqsc, ⟨x, hxs, rfl⟩⟩ := h _ ⟨sᶜ, rfl⟩ hsc
    exact hqsc hxs

@[simp]
theorem filterClosed_pure (a : S) : filterClosed (pure a : Filter S) = {pure a} := by
  ext p
  rw [mem_filterClosed_iff, mem_singleton_iff, ← Ultrafilter.coe_pure, Ultrafilter.coe_le_coe]

@[simp]
theorem filterClosed_inf (K₁ K₂ : Filter S) :
    filterClosed (K₁ ⊓ K₂) = filterClosed K₁ ∩ filterClosed K₂ := by ext p; simp

@[simp]
theorem filterClosed_sup (K₁ K₂ : Filter S) :
    filterClosed (K₁ ⊔ K₂) = filterClosed K₁ ∪ filterClosed K₂ := by ext p; simp

/-- `filterClosed` sends indexed filter infima to indexed set intersections. -/
theorem filterClosed_iInf {ι : Sort*} (K : ι → Filter S) :
    filterClosed (⨅ i, K i) = ⋂ i, filterClosed (K i) := by ext p; simp

/-- `filterClosed` sends `sInf` of filters to the intersection of their filter closures. -/
theorem filterClosed_sInf (𝒦 : Set (Filter S)) :
    filterClosed (sInf 𝒦) = ⋂ K ∈ 𝒦, filterClosed K := by ext p; simp

@[simp]
theorem filterClosed_eq_empty_iff {K : Filter S} : filterClosed K = ∅ ↔ K = ⊥ := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_filterClosed_iff, Filter.not_neBot]

end FilterClosed

/-! ### 2. Coideals -/

section Coideal

variable {S : Type u}

/-- The *coideal* of a filter `K : Filter S`, consisting of all subsets `A ⊆ S` whose complement
`Aᶜ` does not belong to `K` (equivalently, sets meeting every member of `K`). -/
def coideal (K : Filter S) : Set (Set S) := { A : Set S | Aᶜ ∉ K }

/-- Definitional unfolding of `Ultrafilter.coideal`. -/
theorem coideal_def (K : Filter S) : coideal K = { A : Set S | Aᶜ ∉ K } := by rfl

@[simp, grind =]
theorem mem_coideal_iff {K : Filter S} {A : Set S} : A ∈ coideal K ↔ Aᶜ ∉ K := by rfl

/-- Membership in `coideal K` is equivalent to `Frequently (· ∈ A) K`. -/
theorem mem_coideal_iff_frequently {K : Filter S} {A : Set S} :
    A ∈ coideal K ↔ ∃ᶠ x in K, x ∈ A := by rfl

/-- A set `A` lies in `coideal K` if and only if `K ⊓ 𝓟 A` is nontrivial (`NeBot`). -/
theorem mem_coideal_iff_inf_principal_neBot {K : Filter S} {A : Set S} :
    A ∈ coideal K ↔ (K ⊓ 𝓟 A).NeBot := by
  rw [mem_coideal_iff, ← Filter.inf_principal_eq_bot, Filter.neBot_iff]

/-- A set `A` lies in `coideal K` if and only if `A` intersects every set `B ∈ K`. -/
theorem mem_coideal_iff_forall_inter_nonempty {K : Filter S} {A : Set S} :
    A ∈ coideal K ↔ ∀ B ∈ K, (A ∩ B).Nonempty := by
  constructor
  · intro hA B hB
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : B ⊆ Aᶜ := Set.subset_compl_iff_disjoint_left.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hne)
    exact hA (mem_of_superset hB hsub)
  · intro h hAc
    obtain ⟨x, hxA, hxAc⟩ := h Aᶜ hAc
    exact hxAc hxA

/-- `Set.univ` belongs to `coideal K` if and only if `K.NeBot`. -/
theorem univ_mem_coideal_iff {K : Filter S} : Set.univ ∈ coideal K ↔ K.NeBot := by
  rw [mem_coideal_iff, compl_univ, Filter.empty_mem_iff_bot]
  exact Filter.neBot_iff.symm

/-- For a nontrivial filter `K`, the whole space `Set.univ` belongs to `coideal K`. -/
theorem univ_mem_coideal (K : Filter S) [K.NeBot] : Set.univ ∈ coideal K :=
  univ_mem_coideal_iff.mpr inferInstance

/-- The empty set never belongs to `coideal K`. -/
theorem empty_notMem_coideal (K : Filter S) : ∅ ∉ coideal K := by
  rw [mem_coideal_iff, compl_empty, not_not]
  exact Filter.univ_mem

/-- `Ultrafilter.coideal` is monotone with respect to Mathlib's filter ordering. -/
@[mono, gcongr]
theorem coideal_mono : Monotone (coideal : Filter S → Set (Set S)) :=
  fun _ _ h _ hA hAc ↦ hA (h hAc)

/-- Every coideal is closed under taking supersets. -/
theorem mem_coideal_of_superset {K : Filter S} {A B : Set S}
    (hA : A ∈ coideal K) (hAB : A ⊆ B) : B ∈ coideal K :=
  fun hBc ↦ hA (mem_of_superset hBc (compl_subset_compl.mpr hAB))

/-- Partition regularity: `A ∪ B ∈ coideal K` iff `A ∈ coideal K` or `B ∈ coideal K`. -/
theorem union_mem_coideal_iff {K : Filter S} {A B : Set S} :
    A ∪ B ∈ coideal K ↔ A ∈ coideal K ∨ B ∈ coideal K := by
  simp only [mem_coideal_iff, compl_union, Filter.inter_mem_iff, not_and_or]

/-- Finite partition regularity: a finite union lies in `coideal K` iff some member does. -/
theorem finite_sUnion_mem_coideal_iff {K : Filter S} {𝒜 : Set (Set S)} (h𝒜 : 𝒜.Finite) :
    ⋃₀ 𝒜 ∈ coideal K ↔ ∃ A ∈ 𝒜, A ∈ coideal K := by
  induction 𝒜, h𝒜 using Set.Finite.induction_on with
  | empty => simp
  | insert A _ his =>
    rw [Set.sUnion_insert, union_mem_coideal_iff, his]
    simp

@[simp]
theorem coideal_bot : coideal (⊥ : Filter S) = ∅ := by ext A; simp

@[simp]
theorem coideal_top : coideal (⊤ : Filter S) = { A : Set S | A.Nonempty } := by
  ext A
  simp [← Set.ne_empty_iff_nonempty, eq_empty_iff_forall_notMem, eq_univ_iff_forall]

@[simp]
theorem coideal_principal (s : Set S) :
    coideal (𝓟 s) = { A : Set S | (A ∩ s).Nonempty } := by
  ext A
  simp only [mem_coideal_iff, mem_principal, mem_ofPred_eq]
  rw [Set.subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter, Set.inter_comm]

@[simp]
theorem coideal_ultrafilter (p : Ultrafilter S) : coideal (p : Filter S) = p.sets := by ext A; simp

/-- A set `A` lies in `coideal K` iff `A` belongs to some ultrafilter in `filterClosed K`. -/
theorem mem_coideal_iff_exists_mem_filterClosed {K : Filter S} {A : Set S} :
    A ∈ coideal K ↔ ∃ p ∈ filterClosed K, A ∈ p := by
  rw [mem_coideal_iff_inf_principal_neBot, ← Filter.exists_ultrafilter_iff]
  simp only [le_inf_iff, mem_filterClosed_iff, Filter.le_principal_iff, Ultrafilter.mem_coe]

/-- `coideal K` is nonempty if and only if `K.NeBot`. -/
theorem nonempty_coideal_iff {K : Filter S} : (coideal K).Nonempty ↔ K.NeBot :=
  ⟨fun ⟨_, hA⟩ ↦ univ_mem_coideal_iff.mp (mem_coideal_of_superset hA (subset_univ _)),
    fun h ↦ ⟨Set.univ, @univ_mem_coideal _ K h⟩⟩

end Coideal

/-! ### 3. Extension theorems -/

section Extension

variable {S : Type u}

/-- An ultrafilter `p` lies in `filterClosed K` iff every member of `p` belongs to `coideal K`. -/
theorem mem_filterClosed_iff_subset_coideal {K : Filter S} {p : Ultrafilter S} :
    p ∈ filterClosed K ↔ ∀ A ∈ p, A ∈ coideal K := by
  constructor
  · intro hp A hAp
    exact mem_coideal_iff.mpr fun hAc ↦ Filter.compl_notMem hAp (hp hAc)
  · intro hp B hBK
    by_contra hBp
    have hBc : Bᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hBp
    have hBco : Bᶜ ∈ coideal K := hp Bᶜ hBc
    rw [mem_coideal_iff, compl_compl] at hBco
    exact hBco hBK

/-- `filterClosed K` equals `{ p : Ultrafilter S | ∀ A ∈ p, A ∈ coideal K }`. -/
theorem filterClosed_eq_subset_coideal (K : Filter S) :
    filterClosed K = { p : Ultrafilter S | ∀ A ∈ p, A ∈ coideal K } :=
  Set.ext fun _ ↦ mem_filterClosed_iff_subset_coideal

private lemma exists_univ_or_mem_subset_of_generate {ℬ : Set (Set S)}
    (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) {A : Set S} (hA : A ∈ Filter.generate ℬ) :
    ∃ B, (B = Set.univ ∨ B ∈ ℬ) ∧ B ⊆ A := by
  change Filter.GenerateSets ℬ A at hA
  induction hA with
  | basic h => exact ⟨_, Or.inr h, Subset.rfl⟩
  | univ => exact ⟨Set.univ, Or.inl rfl, Subset.rfl⟩
  | superset _ hsub ih =>
    obtain ⟨B, hB, hBA⟩ := ih
    exact ⟨B, hB, hBA.trans hsub⟩
  | inter _ _ ih₁ ih₂ =>
    obtain ⟨B₁, hB₁, hBA₁⟩ := ih₁
    obtain ⟨B₂, hB₂, hBA₂⟩ := ih₂
    rcases hB₁ with rfl | h₁
    · exact ⟨B₂, hB₂, Set.subset_inter ((Set.subset_univ _).trans hBA₁) hBA₂⟩
    · rcases hB₂ with rfl | h₂
      · exact ⟨B₁, Or.inr h₁, Set.subset_inter hBA₁ ((Set.subset_univ _).trans hBA₂)⟩
      · exact ⟨B₁ ∩ B₂, Or.inr (hinter _ h₁ _ h₂), Set.inter_subset_inter hBA₁ hBA₂⟩

/-- Every subfamily `ℬ ⊆ coideal K` closed under binary intersections extends to an ultrafilter
`p ∈ filterClosed K` whose sets are contained in `coideal K` (provided `K.NeBot`). -/
theorem exists_mem_filterClosed_of_inter_closed {K : Filter S} [K.NeBot] {ℬ : Set (Set S)}
    (hℬ : ℬ ⊆ coideal K) (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) :
    ∃ p ∈ filterClosed K, ℬ ⊆ p.sets ∧ p.sets ⊆ coideal K := by
  have hne : (K ⊓ Filter.generate ℬ).NeBot := by
    rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
    rintro ⟨C, hC, A, hA, hCA⟩
    obtain ⟨B, hB, hBA⟩ := exists_univ_or_mem_subset_of_generate hinter hA
    have hBco : B ∈ coideal K := by
      rcases hB with rfl | hBmem
      · exact univ_mem_coideal K
      · exact hℬ hBmem
    obtain ⟨x, hxB, hxC⟩ := mem_coideal_iff_forall_inter_nonempty.mp hBco C hC
    have hxCA : x ∈ C ∩ A := ⟨hxC, hBA hxB⟩
    rw [← hCA] at hxCA
    exact hxCA
  obtain ⟨p, hp⟩ := Filter.exists_ultrafilter_le (K ⊓ Filter.generate ℬ)
  refine ⟨p, hp.trans inf_le_left, ?_, fun A hAp ↦ mem_filterClosed_iff_subset_coideal.mp
    (hp.trans inf_le_left) A hAp⟩
  exact Filter.le_generate_iff.mp (hp.trans inf_le_right)

/-- A set `A` belongs to `K` iff it belongs to every ultrafilter in `filterClosed K`. -/
theorem mem_iff_forall_mem_filterClosed {K : Filter S} {A : Set S} :
    A ∈ K ↔ ∀ p ∈ filterClosed K, A ∈ p :=
  Filter.mem_iff_ultrafilter

end Extension

/-! ### 4. Inverse map and bijection onto closed/compact subspaces -/

section ClosedEquiv

variable {S : Type u}

/-- The filter associated to `C : Set (Ultrafilter S)` is the intersection of all ultrafilters in
`C` (in Mathlib's reverse-inclusion order, `⨆ p ∈ C, (p : Filter S)`). -/
def ofClosed (C : Set (Ultrafilter S)) : Filter S := ⨆ p ∈ C, (p : Filter S)

/-- Definitional unfolding of `Ultrafilter.ofClosed`. -/
theorem ofClosed_def (C : Set (Ultrafilter S)) :
    ofClosed C = ⨆ p ∈ C, (p : Filter S) := by rfl

@[simp, grind =]
theorem mem_ofClosed_iff {C : Set (Ultrafilter S)} {A : Set S} :
    A ∈ ofClosed C ↔ ∀ p ∈ C, A ∈ p := by
  simp only [ofClosed, Filter.mem_iSup, Ultrafilter.mem_coe]

/-- `Ultrafilter.ofClosed` is monotone with respect to subset inclusion. -/
@[mono, gcongr]
theorem ofClosed_mono : Monotone (ofClosed : Set (Ultrafilter S) → Filter S) := by
  intro C₁ C₂ h A hA
  rw [mem_ofClosed_iff] at hA ⊢
  exact fun p hp ↦ hA p (h hp)

@[simp]
theorem ofClosed_empty : ofClosed (∅ : Set (Ultrafilter S)) = ⊥ := by ext A; simp

@[simp]
theorem ofClosed_singleton (p : Ultrafilter S) : ofClosed {p} = (p : Filter S) := by ext A; simp

@[simp]
theorem ofClosed_union (C₁ C₂ : Set (Ultrafilter S)) :
    ofClosed (C₁ ∪ C₂) = ofClosed C₁ ⊔ ofClosed C₂ := by
  ext A; simp [or_imp, forall_and]

@[simp]
theorem ofClosed_univ : ofClosed (Set.univ : Set (Ultrafilter S)) = ⊤ := by
  ext A
  simp only [mem_ofClosed_iff, mem_univ, forall_true_left, Filter.mem_top]
  exact ⟨fun h ↦ eq_univ_iff_forall.mpr fun x ↦ h (pure x), fun h p ↦ h ▸ Filter.univ_mem⟩

/-- `ofClosed` recovers `K` from `filterClosed K`. -/
@[simp]
theorem ofClosed_filterClosed (K : Filter S) : ofClosed (filterClosed K) = K := by
  ext A
  rw [mem_ofClosed_iff]
  exact Filter.mem_iff_ultrafilter.symm

/-- Taking the filter closure of `ofClosed C` yields the topological closure `closure C`. -/
@[simp]
theorem filterClosed_ofClosed (C : Set (Ultrafilter S)) :
    filterClosed (ofClosed C) = closure C := by
  ext q
  rw [mem_filterClosed_iff, ultrafilterBasis_is_basis.mem_closure_iff]
  constructor
  · rintro hq _ ⟨A, rfl⟩ hAq
    by_contra hempty
    have hAc : ∀ p ∈ C, Aᶜ ∈ p := fun p hpC ↦
      Ultrafilter.compl_mem_iff_notMem.mpr fun hAp ↦ hempty ⟨p, hAp, hpC⟩
    exact Filter.compl_notMem hAq (hq (mem_ofClosed_iff.mpr hAc))
  · intro hq B hB
    rw [mem_ofClosed_iff] at hB
    by_contra hBq
    have hBqc : Bᶜ ∈ q := Ultrafilter.compl_mem_iff_notMem.mpr hBq
    obtain ⟨p, hpBc, hpC⟩ := hq _ ⟨Bᶜ, rfl⟩ hBqc
    exact Filter.compl_notMem (hB p hpC) hpBc

/-- If `C` is closed in `Ultrafilter S`, then `filterClosed (ofClosed C) = C`. -/
theorem filterClosed_ofClosed_of_isClosed {C : Set (Ultrafilter S)} (hC : IsClosed C) :
    filterClosed (ofClosed C) = C := by
  rw [filterClosed_ofClosed, hC.closure_eq]

@[simp]
theorem ofClosed_closure (C : Set (Ultrafilter S)) : ofClosed (closure C) = ofClosed C := by
  rw [← filterClosed_ofClosed, ofClosed_filterClosed]

/-- `ofClosed C` is a proper filter (`NeBot`) if and only if `C` is nonempty. -/
theorem neBot_ofClosed_iff {C : Set (Ultrafilter S)} : (ofClosed C).NeBot ↔ C.Nonempty := by
  rw [← nonempty_filterClosed_iff, filterClosed_ofClosed, closure_nonempty_iff]

/-- `filterClosed` is injective on `Filter S`. -/
theorem filterClosed_injective :
    Function.Injective (filterClosed : Filter S → Set (Ultrafilter S)) :=
  Function.LeftInverse.injective ofClosed_filterClosed

@[simp]
theorem filterClosed_subset_filterClosed_iff {K₁ K₂ : Filter S} :
    filterClosed K₁ ⊆ filterClosed K₂ ↔ K₁ ≤ K₂ :=
  ⟨fun h ↦ ofClosed_filterClosed K₁ ▸ ofClosed_filterClosed K₂ ▸ ofClosed_mono h,
    fun h ↦ filterClosed_mono h⟩

/-- Bijection between filters on `S` and closed subsets of `Ultrafilter S`. -/
@[expose] def filterClosedClosedEquiv (S : Type u) :
    Filter S ≃ { C : Set (Ultrafilter S) // IsClosed C } where
  toFun K := ⟨filterClosed K, isClosed_filterClosed K⟩
  invFun C := ofClosed C.val
  left_inv K := ofClosed_filterClosed K
  right_inv C := Subtype.ext (filterClosed_ofClosed_of_isClosed C.property)

@[simp]
theorem filterClosedClosedEquiv_apply (K : Filter S) :
    filterClosedClosedEquiv S K = ⟨filterClosed K, isClosed_filterClosed K⟩ := rfl

@[simp]
theorem filterClosedClosedEquiv_symm_apply (C : { C : Set (Ultrafilter S) // IsClosed C }) :
    (filterClosedClosedEquiv S).symm C = ofClosed C.val := rfl

/-- Bijection between proper (`NeBot`) filters on `S` and nonempty compact subsets of
`Ultrafilter S`. -/
@[expose] def filterClosedCompactEquiv (S : Type u) :
    { K : Filter S // K.NeBot } ≃ { C : Set (Ultrafilter S) // C.Nonempty ∧ IsCompact C } where
  toFun K := ⟨filterClosed K.val, nonempty_filterClosed_iff.mpr K.property,
    isCompact_filterClosed K.val⟩
  invFun C := ⟨ofClosed C.val, neBot_ofClosed_iff.mpr C.property.1⟩
  left_inv K := Subtype.ext (ofClosed_filterClosed K.val)
  right_inv C := Subtype.ext (filterClosed_ofClosed_of_isClosed C.property.2.isClosed)

@[simp]
theorem filterClosedCompactEquiv_apply (K : { K : Filter S // K.NeBot }) :
    filterClosedCompactEquiv S K =
      ⟨filterClosed K.val, nonempty_filterClosed_iff.mpr K.property,
        isCompact_filterClosed K.val⟩ :=
        rfl

@[simp]
theorem filterClosedCompactEquiv_symm_apply
    (C : { C : Set (Ultrafilter S) // C.Nonempty ∧ IsCompact C }) :
    (filterClosedCompactEquiv S).symm C = ⟨ofClosed C.val, neBot_ofClosed_iff.mpr C.property.1⟩ :=
      rfl

end ClosedEquiv

/-! ### 5. Concrete `[Nontrivial]` witnesses on `ℕ` -/

section Witnesses

/-- `Filter.hyperfilter ℕ` belongs to `filterClosed Filter.cofinite`. -/
theorem hyperfilter_mem_filterClosed_cofinite :
    Filter.hyperfilter ℕ ∈ filterClosed (Filter.cofinite : Filter ℕ) :=
  Filter.hyperfilter_le_cofinite

/-- The filter closure of `Filter.cofinite` on `ℕ` is nonempty. -/
theorem nonempty_filterClosed_cofinite :
    (filterClosed (Filter.cofinite : Filter ℕ)).Nonempty :=
  ⟨Filter.hyperfilter ℕ, hyperfilter_mem_filterClosed_cofinite⟩

/-- The principal ultrafilter `pure 0` does not lie in `filterClosed Filter.cofinite`. -/
theorem pure_zero_notMem_filterClosed_cofinite :
    (pure 0 : Ultrafilter ℕ) ∉ filterClosed (Filter.cofinite : Filter ℕ) := by
  intro h
  have hmem : ({0} : Set ℕ)ᶜ ∈ Filter.cofinite := (Set.finite_singleton 0).compl_mem_cofinite
  exact h hmem rfl

/-- The set of even natural numbers belongs to `coideal Filter.cofinite`. -/
theorem even_mem_coideal_cofinite :
    { n : ℕ | Even n } ∈ coideal (Filter.cofinite : Filter ℕ) := by
  rw [mem_coideal_iff, Filter.mem_cofinite, compl_compl]
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
    (fun _ _ h ↦ by dsimp at h; omega) fun k ↦ ⟨k, two_mul k⟩

/-- The set of odd natural numbers belongs to `coideal Filter.cofinite`, witnessing together with
`even_mem_coideal_cofinite` that `coideal Filter.cofinite` is not closed under binary intersections
and hence why intersection closure is needed in `exists_mem_filterClosed_of_inter_closed`. -/
theorem odd_mem_coideal_cofinite :
    { n : ℕ | Odd n } ∈ coideal (Filter.cofinite : Filter ℕ) := by
  rw [mem_coideal_iff, Filter.mem_cofinite, compl_compl]
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
    (fun _ _ h ↦ by dsimp at h; omega) fun k ↦ ⟨k, rfl⟩

/-- The singleton `{0}` does not belong to `coideal Filter.cofinite`. -/
theorem singleton_zero_notMem_coideal_cofinite :
    ({0} : Set ℕ) ∉ coideal (Filter.cofinite : Filter ℕ) := by
  rw [mem_coideal_iff, not_not]
  exact (Set.finite_singleton 0).compl_mem_cofinite

end Witnesses

end Ultrafilter
