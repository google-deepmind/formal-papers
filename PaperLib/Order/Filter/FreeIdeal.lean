module

public import PaperLib.Order.Filter.ModFiniteTukey
public import PaperLib.Order.Ideal.Basic
public import PaperLib.SetTheory.Cardinal.NormalIdeal
public import PaperLib.Topology.Sets.IdealTopology.LocalFunction

/-!
# Free Set Ideals, Dual Filters, and Fubini Products

This module develops set-theoretic ideals (`Order.Ideal (Set α)`), dual filters, tallness,
characterizations of the $P$-ideal property (`Order.Ideal.IsPIdeal`), countable generation,
bijective pushforwards, and Fubini products on Cartesian products.

## Main declarations

- `Order.Ideal.IsFree`, `Order.Ideal.isFree_iff_isAdmissible`,
  `Order.Ideal.isFree_iff_finite_subset_mem`, `Order.Ideal.isFree_iff_forall_singleton_mem`,
  `Order.Ideal.IsFree.infinite_univ`, `Order.Ideal.IsFree.inf`, `Order.Ideal.isFree_finite`,
  `Order.Ideal.not_isFree_bot`, `Order.Ideal.not_isFree_top`.
- `Order.Ideal.IsProper.dualFilter_neBot`, `Order.Ideal.dualFilter_neBot_iff_isProper`,
  `Order.Ideal.dualFilter_le_cofinite_iff`, `Order.Ideal.IsFree.dualFilter_le_cofinite`.
- `Order.Ideal.IsTall`, `Order.Ideal.isPIdeal_iff_countable_subset`,
  `Order.Ideal.isPIdeal_iff_hasCountablePseudointersections_dualFilter`,
  `Order.Ideal.IsCountablyGenerated`, `Order.Ideal.isCountablyGenerated_iff_exists_seq`,
  `Order.Ideal.not_isCountablyGenerated_of_isFree_of_isTall`.
- `Order.Ideal.mapEquiv`, `Order.Ideal.mapEquivOrderIso`, `Order.Ideal.mapEquiv_finite`,
  `Order.Ideal.isProper_mapEquiv_iff`, `Order.Ideal.isFree_mapEquiv_iff`,
  `Order.Ideal.isTall_mapEquiv_iff`, `Order.Ideal.isPIdeal_mapEquiv_iff`,
  `Order.Ideal.isCountablyGenerated_mapEquiv_iff`.
- `Order.Ideal.fubiniProd`, `Order.Ideal.mem_fubiniProd_bot_right_iff`,
  `Order.Ideal.mem_bot_fubiniProd_left_iff`, `Order.Ideal.isProper_fubiniProd_iff`,
  `Order.Ideal.isFree_fubiniProd`, `Order.Ideal.isTall_fubiniProd_left`,
  `Order.Ideal.isTall_fubiniProd_right`, `Order.Ideal.isTall_fubiniProd_finite`,
  `Order.Ideal.not_isPIdeal_fubiniProd`, `Order.Ideal.isPIdeal_bot_fubiniProd`,
  `Order.Ideal.isCountablyGenerated_fubiniProd_bot_finite`,
  `Order.Ideal.not_isCountablyGenerated_bot_fubiniProd_finite`.

## References

* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set

namespace Order.Ideal

/-! ### Section 1: Free set ideals -/

section FreeIdeals

variable {α : Type*}

/-- An ideal $\mathcal{I}$ on $\alpha$ is *free* (or *admissible*) if it is proper
($\alpha \notin \mathcal{I}$) and contains every finite subset (`Order.Ideal.finite α ≤ I`). -/
class IsFree (I : Order.Ideal (Set α)) : Prop extends I.IsProper where
  /-- Every finite subset of `α` belongs to `I`. -/
  finite_le : PaperLib.Order.Ideal.finite α ≤ I

/-- Propositional equality unfolding `Order.Ideal.IsFree`. -/
theorem isFree_def (I : Order.Ideal (Set α)) :
    I.IsFree = (I.IsProper ∧ PaperLib.Order.Ideal.finite α ≤ I) :=
  propext ⟨fun h ↦ ⟨h.toIsProper, h.finite_le⟩,
    fun ⟨hp, hf⟩ ↦ { toIsProper := hp, finite_le := hf }⟩

/-- Logical equivalence unfolding `Order.Ideal.IsFree`. -/
@[simp, grind =]
theorem isFree_iff {I : Order.Ideal (Set α)} :
    I.IsFree ↔ I.IsProper ∧ PaperLib.Order.Ideal.finite α ≤ I :=
  ⟨fun h ↦ ⟨h.toIsProper, h.finite_le⟩, fun ⟨hp, hf⟩ ↦ { toIsProper := hp, finite_le := hf }⟩

/-- Equivalence between `Order.Ideal.IsFree` and `Order.Ideal.IsAdmissible`. -/
theorem isFree_iff_isAdmissible {I : Order.Ideal (Set α)} : I.IsFree ↔ I.IsAdmissible :=
  ⟨fun h ↦ { toIsProper := h.toIsProper, finite_le := h.finite_le },
    fun h ↦ { toIsProper := h.toIsProper, finite_le := h.finite_le }⟩

/-- An ideal $\mathcal{I}$ on $\alpha$ is free if and only if $\mathcal{I}$ is proper and every
finite subset of $\alpha$ belongs to $\mathcal{I}$. -/
theorem isFree_iff_finite_subset_mem {I : Order.Ideal (Set α)} :
    I.IsFree ↔ I.IsProper ∧ ∀ s : Set α, s.Finite → s ∈ I :=
  isFree_iff.trans (and_congr_right'
    ⟨fun h _ hs ↦ h (PaperLib.Order.Ideal.mem_finite.mpr hs),
      fun h _ hs ↦ h _ (PaperLib.Order.Ideal.mem_finite.mp hs)⟩)

/-- An ideal $\mathcal{I}$ on $\alpha$ is free if and only if $\mathcal{I}$ is proper and every
singleton $\{x\}$ belongs to $\mathcal{I}$. -/
theorem isFree_iff_forall_singleton_mem {I : Order.Ideal (Set α)} :
    I.IsFree ↔ I.IsProper ∧ ∀ x : α, ({x} : Set α) ∈ I := by
  rw [isFree_iff_finite_subset_mem]
  refine and_congr_right' ⟨fun h x ↦ h {x} (finite_singleton x), fun h s hs ↦ ?_⟩
  have hmem : (⨆ x ∈ s, ({x} : Set α)) ∈ I := (I.biSup_mem_iff hs).mpr fun x _ ↦ h x
  simpa only [iSup_eq_iUnion, biUnion_of_singleton] using hmem

/-- Every finite subset of $\alpha$ belongs to a free ideal on $\alpha$. -/
theorem IsFree.finite_mem {I : Order.Ideal (Set α)} (hI : I.IsFree) {s : Set α} (hs : s.Finite) :
    s ∈ I := hI.finite_le (PaperLib.Order.Ideal.mem_finite.mpr hs)

/-- Every singleton subset of $\alpha$ belongs to a free ideal on $\alpha$. -/
theorem IsFree.singleton_mem {I : Order.Ideal (Set α)} (hI : I.IsFree) (x : α) :
    ({x} : Set α) ∈ I := hI.finite_mem (finite_singleton x)

/-- If $\alpha$ admits a free ideal $\mathcal{I}$, then $\alpha$ is infinite. -/
theorem IsFree.infinite_univ {I : Order.Ideal (Set α)} (hI : I.IsFree) : Infinite α :=
  infinite_univ_iff.mp fun hfin ↦ hI.toIsProper.top_notMem (hI.finite_mem hfin)

/-- The intersection `I ⊓ J` of two free ideals on $\alpha$ is free. -/
theorem IsFree.inf {I J : Order.Ideal (Set α)} (hI : I.IsFree) (hJ : J.IsFree) :
    (I ⊓ J).IsFree :=
  { toIsProper := isProper_iff_top_notMem.mpr fun htop ↦ hI.toIsProper.top_notMem htop.1
    finite_le := le_inf hI.finite_le hJ.finite_le }

/-- On any infinite type $\alpha$, the Fréchet ideal `Order.Ideal.finite α` is free. -/
theorem isFree_finite (α : Type*) [Infinite α] : (PaperLib.Order.Ideal.finite α).IsFree :=
  { toIsProper := isProper_iff_top_notMem.mpr fun h ↦
      infinite_univ (PaperLib.Order.Ideal.mem_finite.mp h)
    finite_le := le_rfl }

/-- Negative witness: the bottom ideal $\bot = \{\emptyset\}$ is never free on any type
$\alpha$. -/
theorem not_isFree_bot (α : Type*) : ¬ (⊥ : Order.Ideal (Set α)).IsFree := fun h ↦ by
  have : Infinite α := h.infinite_univ
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  have hx := h.singleton_mem x
  rw [← principal_bot, bot_eq_empty, mem_principal, subset_empty_iff] at hx
  exact (singleton_nonempty x).ne_empty hx

/-- Negative witness: the top ideal $\top = \mathcal{P}(\alpha)$ is never free on any type
$\alpha$. -/
theorem not_isFree_top (α : Type*) : ¬ (⊤ : Order.Ideal (Set α)).IsFree :=
  fun h ↦ h.toIsProper.ne_top rfl

end FreeIdeals

/-! ### Section 2: Dual filter of a set ideal -/

section DualFilter

variable {α : Type*}

/-- The dual filter `I.dualFilter` satisfies `Filter.NeBot` if and only if `I` is proper. -/
theorem dualFilter_neBot_iff_isProper {I : Order.Ideal (Set α)} :
    I.dualFilter.NeBot ↔ I.IsProper := by
  rw [dualFilter_neBot_iff_univ_notMem, ← top_eq_univ, isProper_iff_top_notMem]

/-- For every proper ideal `I` on $\alpha$, the dual filter `I.dualFilter` is nontrivial. -/
theorem IsProper.dualFilter_neBot {I : Order.Ideal (Set α)} (hI : I.IsProper) :
    I.dualFilter.NeBot := dualFilter_neBot_iff_isProper.mpr hI

/-- The dual filter `I.dualFilter` refines `Filter.cofinite` if and only if
`Order.Ideal.finite α ≤ I`. -/
theorem dualFilter_le_cofinite_iff {I : Order.Ideal (Set α)} :
    I.dualFilter ≤ Filter.cofinite ↔ PaperLib.Order.Ideal.finite α ≤ I := by
  rw [Filter.le_def]
  refine ⟨fun h A hA ↦ ?_,
    fun h S hS ↦ h (PaperLib.Order.Ideal.mem_finite.mpr (Filter.mem_cofinite.mp hS))⟩
  simpa using h Aᶜ (Filter.mem_cofinite.mpr (by simpa using PaperLib.Order.Ideal.mem_finite.mp hA))

/-- The dual filter of a free ideal on $\alpha$ refines `Filter.cofinite`. -/
theorem IsFree.dualFilter_le_cofinite {I : Order.Ideal (Set α)} (hI : I.IsFree) :
    I.dualFilter ≤ Filter.cofinite := dualFilter_le_cofinite_iff.mpr hI.finite_le

end DualFilter

/-! ### Section 3: Tall set ideals -/

section TallIdeals

variable {α : Type*}

/-- An ideal $\mathcal{I}$ on $\alpha$ is *tall* (or *dense*) if every infinite subset
$A \subseteq \alpha$ contains an infinite subset $B \subseteq A$ belonging to $\mathcal{I}$. -/
def IsTall (I : Order.Ideal (Set α)) : Prop :=
  ∀ A : Set α, A.Infinite → ∃ B ∈ I, B.Infinite ∧ B ⊆ A

/-- Definitional unfolding of `Order.Ideal.IsTall`. -/
lemma isTall_def (I : Order.Ideal (Set α)) :
    I.IsTall = ∀ A : Set α, A.Infinite → ∃ B ∈ I, B.Infinite ∧ B ⊆ A := by rfl

/-- Logical equivalence unfolding `Order.Ideal.IsTall`. -/
@[simp, grind =]
lemma isTall_iff {I : Order.Ideal (Set α)} :
    I.IsTall ↔ ∀ A : Set α, A.Infinite → ∃ B ∈ I, B.Infinite ∧ B ⊆ A := Iff.rfl

/-- Upward monotonicity of `Order.Ideal.IsTall`: if $I \le J$ and $I$ is tall, then $J$ is
tall. -/
theorem IsTall.mono {I J : Order.Ideal (Set α)} (hIJ : I ≤ J) (hI : I.IsTall) : J.IsTall :=
  fun A hA ↦ let ⟨B, hBI, hBinf, hBA⟩ := hI A hA; ⟨B, hIJ hBI, hBinf, hBA⟩

end TallIdeals

/-! ### Section 4: P-ideals -/

section PIdeals

variable {α : Type*}

/-- Countable-subfamily characterization of `Order.Ideal.IsPIdeal`: $\mathcal{I}$ is a $P$-ideal
if and only if every countable subset $\mathcal{C} \subseteq \mathcal{I}$ admits
$B \in \mathcal{I}$ with $A \setminus B$ finite for all $A \in \mathcal{C}$. -/
theorem isPIdeal_iff_countable_subset {I : Order.Ideal (Set α)} :
    I.IsPIdeal ↔ ∀ 𝒞 : Set (Set α), 𝒞.Countable → 𝒞 ⊆ (I : Set (Set α)) →
      ∃ B ∈ I, ∀ A ∈ 𝒞, (A \ B).Finite := by
  refine ⟨fun hI 𝒞 h𝒞 hsub ↦ ?_, fun h 𝒜 h𝒜 ↦ ?_⟩
  · rcases 𝒞.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, I.bot_mem, fun _ hA ↦ False.elim hA⟩
    · obtain ⟨𝒜, rfl⟩ := h𝒞.exists_eq_range hne
      obtain ⟨B, hBI, hBfin⟩ := hI 𝒜 fun n ↦ hsub (mem_range_self n)
      exact ⟨B, hBI, by rintro _ ⟨n, rfl⟩; exact hBfin n⟩
  · obtain ⟨B, hBI, hBfin⟩ := h (range 𝒜) (countable_range 𝒜) (by rintro _ ⟨n, rfl⟩; exact h𝒜 n)
    exact ⟨B, hBI, fun n ↦ hBfin (𝒜 n) (mem_range_self n)⟩

/-- Filter-duality characterization of `Order.Ideal.IsPIdeal`: $\mathcal{I}$ is a $P$-ideal if and
only if its dual filter `I.dualFilter` satisfies `Filter.HasCountablePseudointersections`. -/
theorem isPIdeal_iff_hasCountablePseudointersections_dualFilter {I : Order.Ideal (Set α)} :
    I.IsPIdeal ↔ I.dualFilter.HasCountablePseudointersections := by
  rw [isPIdeal_iff, Filter.hasCountablePseudointersections_iff]
  refine ⟨fun hI S hS ↦ ?_, fun hF 𝒜 h𝒜 ↦ ?_⟩
  · obtain ⟨B, hBI, hBfin⟩ := hI (fun n ↦ (S n)ᶜ) fun n ↦ mem_dualFilter_iff.mp (hS n)
    exact ⟨Bᶜ, by simp [hBI], fun n ↦ (hBfin n).subset fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  · obtain ⟨C, hCF, hCfin⟩ := hF (fun n ↦ (𝒜 n)ᶜ) fun n ↦ by simp [h𝒜 n]
    exact ⟨Cᶜ, mem_dualFilter_iff.mp hCF,
      fun n ↦ (hCfin n).subset fun _ hx ↦ ⟨not_not.mp hx.2, fun hnot ↦ hnot hx.1⟩⟩

end PIdeals

/-! ### Section 5: Countably generated set ideals -/

section CountablyGenerated

variable {α : Type*}

/-- An ideal $\mathcal{I}$ on $\alpha$ is *countably generated* if there exists a countable
subfamily $\mathcal{B} \subseteq \mathcal{I}$ cofinal in $(\mathcal{I}, \subseteq)$. -/
def IsCountablyGenerated (I : Order.Ideal (Set α)) : Prop :=
  ∃ ℬ : Set (Set α), ℬ.Countable ∧ ℬ ⊆ (I : Set (Set α)) ∧ ∀ A ∈ I, ∃ B ∈ ℬ, A ⊆ B

/-- Definitional unfolding of `Order.Ideal.IsCountablyGenerated`. -/
lemma isCountablyGenerated_def (I : Order.Ideal (Set α)) :
    I.IsCountablyGenerated =
      ∃ ℬ : Set (Set α), ℬ.Countable ∧ ℬ ⊆ (I : Set (Set α)) ∧ ∀ A ∈ I, ∃ B ∈ ℬ, A ⊆ B := by rfl

/-- Logical equivalence unfolding `Order.Ideal.IsCountablyGenerated`. -/
@[simp, grind =]
lemma isCountablyGenerated_iff {I : Order.Ideal (Set α)} :
    I.IsCountablyGenerated ↔
      ∃ ℬ : Set (Set α), ℬ.Countable ∧ ℬ ⊆ (I : Set (Set α)) ∧ ∀ A ∈ I, ∃ B ∈ ℬ, A ⊆ B :=
  Iff.rfl

/-- Sequential characterization of `Order.Ideal.IsCountablyGenerated`: $\mathcal{I}$ is countably
generated if and only if some sequence $B : \mathbb{N} \to \mathcal{P}(\alpha)$ in $\mathcal{I}$
is cofinal under subset inclusion. -/
theorem isCountablyGenerated_iff_exists_seq {I : Order.Ideal (Set α)} :
    I.IsCountablyGenerated ↔ ∃ B : ℕ → Set α, (∀ n, B n ∈ I) ∧ ∀ A ∈ I, ∃ n, A ⊆ B n := by
  refine ⟨fun ⟨ℬ, hcnt, hsub, hcof⟩ ↦ ?_, fun ⟨B, hBI, hcof⟩ ↦ ?_⟩
  · obtain ⟨B₀, hB₀, _⟩ := hcof ∅ I.bot_mem
    obtain ⟨B, rfl⟩ := hcnt.exists_eq_range ⟨B₀, hB₀⟩
    exact ⟨B, fun n ↦ hsub (mem_range_self n),
      fun A hA ↦ let ⟨_, ⟨n, rfl⟩, hAB⟩ := hcof A hA; ⟨n, hAB⟩⟩
  · exact ⟨range B, countable_range B, by rintro _ ⟨n, rfl⟩; exact hBI n,
      fun A hA ↦ let ⟨n, hn⟩ := hcof A hA; ⟨B n, mem_range_self n, hn⟩⟩

private noncomputable def pickComplElem {I : Order.Ideal (Set α)} (hI : I.IsProper)
    (A : Set α) (hA : A ∈ I) : α :=
  (nonempty_compl.mpr fun hEq : A = univ ↦ hI.top_notMem (by rwa [top_eq_univ, ← hEq])).some

private lemma pickComplElem_notMem {I : Order.Ideal (Set α)} (hI : I.IsProper)
    (A : Set α) (hA : A ∈ I) : pickComplElem hI A hA ∉ A :=
  (nonempty_compl.mpr fun hEq : A = univ ↦ hI.top_notMem (by rwa [top_eq_univ, ← hEq])).some_mem

/-- **Incompatibility of Freeness, Tallness, and Countable Generation**: no free tall ideal on any
type $\alpha$ is countably generated. -/
theorem not_isCountablyGenerated_of_isFree_of_isTall {I : Order.Ideal (Set α)}
    (hfree : I.IsFree) (htall : I.IsTall) : ¬ I.IsCountablyGenerated := by
  classical
  rw [isCountablyGenerated_iff_exists_seq]
  rintro ⟨B, hBI, hcof⟩
  let C : ℕ → Set α := fun n ↦ (Finset.range (n + 1)).sup B
  have hCI : ∀ n, C n ∈ I := fun n ↦ I.finsetSup_mem_iff.mpr fun k _ ↦ hBI k
  have hBC : ∀ n, B n ⊆ C n := fun n ↦
    Finset.le_sup (f := B) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hCmono : Monotone C := fun _ _ hmn ↦
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hfin_mem : ∀ s : Finset α, (s : Set α) ∈ I := fun s ↦ hfree.finite_mem s.finite_toSet
  let acc : ℕ → Finset α := fun n ↦
    Nat.rec (motive := fun _ ↦ Finset α) ∅
      (fun k s ↦ insert (pickComplElem hfree.toIsProper (C k ∪ (s : Set α))
        (I.sup_mem (hCI k) (hfin_mem s))) s) n
  let x : ℕ → α := fun n ↦ pickComplElem hfree.toIsProper (C n ∪ (acc n : Set α))
    (I.sup_mem (hCI n) (hfin_mem (acc n)))
  have hx_not : ∀ n, x n ∉ C n ∪ (acc n : Set α) := fun n ↦
    pickComplElem_notMem hfree.toIsProper (C n ∪ (acc n : Set α)) _
  have hacc_mono : Monotone acc := monotone_nat_of_le_succ fun _ ↦ Finset.subset_insert _ _
  have hx_succ : ∀ n, x n ∈ acc (n + 1) := fun _ ↦ Finset.mem_insert_self _ _
  have hx_inj : Injective x := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact False.elim (hx_not n (Or.inr (hmn ▸ hacc_mono hlt (hx_succ m))))
    · rfl
    · exact False.elim (hx_not m (Or.inr (hmn.symm ▸ hacc_mono hgt (hx_succ n))))
  obtain ⟨D, hDI, hDinf, hDsub⟩ := htall (range x) (infinite_range_of_injective hx_inj)
  obtain ⟨m, hDBm⟩ := hcof D hDI
  refine hDinf (((Finset.range m).finite_toSet.image x).subset fun y hyD ↦ ?_)
  obtain ⟨n, rfl⟩ := hDsub hyD
  refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
  by_contra! hmn
  exact hx_not n (Or.inl (hCmono hmn (hDBm.trans (hBC m) hyD)))

end CountablyGenerated

/-! ### Section 6: Bijective pushforwards and order isomorphisms -/

section MapEquiv

variable {α β γ : Type*}

/-- Pushforward of a set ideal `I : Order.Ideal (Set α)` along a bijection `e : α ≃ β`, with
carrier $\{B \subseteq \beta \mid e^{-1}(B) \in I\}$. -/
def mapEquiv (e : α ≃ β) (I : Order.Ideal (Set α)) : Order.Ideal (Set β) where
  toLowerSet := ⟨{B : Set β | e ⁻¹' B ∈ I}, fun _ _ hCB hB ↦ I.lower (preimage_mono hCB) hB⟩
  nonempty' := ⟨∅, by simpa using I.bot_mem⟩
  directed' B₁ h₁ B₂ h₂ := ⟨B₁ ∪ B₂, by
    rw [mem_ofPred_eq, preimage_union]
    exact I.sup_mem h₁ h₂, subset_union_left, subset_union_right⟩

/-- Definitional unfolding of `Order.Ideal.mapEquiv`. -/
lemma mapEquiv_def (e : α ≃ β) (I : Order.Ideal (Set α)) :
    (mapEquiv e I : Set (Set β)) = {B : Set β | e ⁻¹' B ∈ I} := by rfl

/-- Membership characterization for `Order.Ideal.mapEquiv`. -/
@[simp, grind =]
lemma mem_mapEquiv_iff {e : α ≃ β} {I : Order.Ideal (Set α)} {B : Set β} :
    B ∈ mapEquiv e I ↔ e ⁻¹' B ∈ I := Iff.rfl

/-- Pushing forward along `e.symm` and then `e` is the identity on `Order.Ideal (Set β)`. -/
@[simp, grind =]
theorem mapEquiv_apply_symm (e : α ≃ β) (J : Order.Ideal (Set β)) :
    mapEquiv e (mapEquiv e.symm J) = J := by ext; simp

/-- Pushing forward along `e` and then `e.symm` is the identity on `Order.Ideal (Set α)`. -/
theorem mapEquiv_symm_apply (e : α ≃ β) (I : Order.Ideal (Set α)) :
    mapEquiv e.symm (mapEquiv e I) = I := mapEquiv_apply_symm e.symm I

/-- Pushing forward along `Equiv.refl α` is the identity on `Order.Ideal (Set α)`. -/
@[simp, grind =]
theorem mapEquiv_refl (I : Order.Ideal (Set α)) : mapEquiv (Equiv.refl α) I = I := by ext; rfl

/-- Pushing forward along `e₁.trans e₂` composes `mapEquiv e₁` and `mapEquiv e₂`. -/
theorem mapEquiv_trans (e₁ : α ≃ β) (e₂ : β ≃ γ) (I : Order.Ideal (Set α)) :
    mapEquiv (e₁.trans e₂) I = mapEquiv e₂ (mapEquiv e₁ I) := by ext; rfl

/-- Order isomorphism `Order.Ideal (Set α) ≃o Order.Ideal (Set β)` induced by a bijection
`e : α ≃ β`. -/
def mapEquivOrderIso (e : α ≃ β) : Order.Ideal (Set α) ≃o Order.Ideal (Set β) where
  toFun := mapEquiv e
  invFun := mapEquiv e.symm
  left_inv := mapEquiv_symm_apply e
  right_inv := mapEquiv_apply_symm e
  map_rel_iff' {I₁ I₂} := ⟨fun h A hA ↦ by
    have h₁ : e.symm ⁻¹' A ∈ mapEquiv e I₁ := by
      rw [mem_mapEquiv_iff, preimage_preimage]; simpa using hA
    have h₂ : e.symm ⁻¹' A ∈ mapEquiv e I₂ := h h₁
    rw [mem_mapEquiv_iff, preimage_preimage] at h₂
    simpa using h₂, fun h _ hB ↦ h hB⟩

/-- Forward evaluation of `Order.Ideal.mapEquivOrderIso`. -/
@[simp, grind =]
lemma mapEquivOrderIso_apply (e : α ≃ β) (I : Order.Ideal (Set α)) :
    mapEquivOrderIso e I = mapEquiv e I := by rfl

/-- Inverse of `Order.Ideal.mapEquivOrderIso` coincides with `mapEquivOrderIso e.symm`. -/
@[simp, grind =]
lemma mapEquivOrderIso_symm (e : α ≃ β) :
    (mapEquivOrderIso e).symm = mapEquivOrderIso e.symm := by rfl

/-- Pushing `Order.Ideal.finite α` forward along `e : α ≃ β` yields `Order.Ideal.finite β`. -/
@[simp, grind =]
theorem mapEquiv_finite (e : α ≃ β) :
    mapEquiv e (PaperLib.Order.Ideal.finite α) = PaperLib.Order.Ideal.finite β := by
  ext B; simp only [SetLike.mem_coe, mem_mapEquiv_iff, PaperLib.Order.Ideal.mem_finite]
  exact ⟨fun h ↦ by simpa [e.image_preimage] using h.image e,
    fun h ↦ h.preimage e.injective.injOn⟩

/-- Preservation of `Order.Ideal.IsProper` under `Order.Ideal.mapEquiv`. -/
theorem IsProper.mapEquiv {I : Order.Ideal (Set α)} (hI : I.IsProper) (e : α ≃ β) :
    (mapEquiv e I).IsProper := by
  rw [isProper_iff_top_notMem, top_eq_univ, mem_mapEquiv_iff, preimage_univ, ← top_eq_univ]
  exact hI.top_notMem

/-- Equivalence of `Order.Ideal.IsProper` across `Order.Ideal.mapEquiv`. -/
@[simp, grind =]
theorem isProper_mapEquiv_iff {e : α ≃ β} {I : Order.Ideal (Set α)} :
    (mapEquiv e I).IsProper ↔ I.IsProper :=
  ⟨fun h ↦ mapEquiv_symm_apply e I ▸ h.mapEquiv e.symm, fun h ↦ h.mapEquiv e⟩

/-- Preservation of `Order.Ideal.IsFree` under `Order.Ideal.mapEquiv`. -/
theorem IsFree.mapEquiv {I : Order.Ideal (Set α)} (hI : I.IsFree) (e : α ≃ β) :
    (mapEquiv e I).IsFree :=
  { toIsProper := hI.toIsProper.mapEquiv e
    finite_le := mapEquiv_finite e ▸ (mapEquivOrderIso e).monotone hI.finite_le }

/-- Equivalence of `Order.Ideal.IsFree` across `Order.Ideal.mapEquiv`. -/
@[grind =]
theorem isFree_mapEquiv_iff {e : α ≃ β} {I : Order.Ideal (Set α)} :
    (mapEquiv e I).IsFree ↔ I.IsFree :=
  ⟨fun h ↦ mapEquiv_symm_apply e I ▸ h.mapEquiv e.symm, fun h ↦ h.mapEquiv e⟩

/-- Preservation of `Order.Ideal.IsTall` under `Order.Ideal.mapEquiv`. -/
theorem IsTall.mapEquiv {I : Order.Ideal (Set α)} (hI : I.IsTall) (e : α ≃ β) :
    (mapEquiv e I).IsTall := fun A hA ↦ by
  have hpre : (e ⁻¹' A).Infinite := e.image_symm_eq_preimage A ▸ hA.image e.symm.injective.injOn
  obtain ⟨B₀, hB₀I, hB₀inf, hB₀sub⟩ := hI (e ⁻¹' A) hpre
  exact ⟨e '' B₀, by rwa [mem_mapEquiv_iff, e.preimage_image],
    hB₀inf.image e.injective.injOn, image_subset_iff.mpr hB₀sub⟩

/-- Equivalence of `Order.Ideal.IsTall` across `Order.Ideal.mapEquiv`. -/
@[grind =]
theorem isTall_mapEquiv_iff {e : α ≃ β} {I : Order.Ideal (Set α)} :
    (mapEquiv e I).IsTall ↔ I.IsTall :=
  ⟨fun h ↦ mapEquiv_symm_apply e I ▸ h.mapEquiv e.symm, fun h ↦ h.mapEquiv e⟩

/-- Preservation of `Order.Ideal.IsPIdeal` under `Order.Ideal.mapEquiv`. -/
theorem IsPIdeal.mapEquiv {I : Order.Ideal (Set α)} (hI : I.IsPIdeal) (e : α ≃ β) :
    (mapEquiv e I).IsPIdeal := fun 𝒜 h𝒜 ↦ by
  obtain ⟨B₀, hB₀I, hB₀fin⟩ := hI (fun n ↦ e ⁻¹' 𝒜 n) fun n ↦ mem_mapEquiv_iff.mp (h𝒜 n)
  refine ⟨e '' B₀, by rwa [mem_mapEquiv_iff, e.preimage_image], fun n ↦ ?_⟩
  refine ((hB₀fin n).image e).subset fun y ⟨hy𝒜, hyB⟩ ↦ ⟨e.symm y, ⟨by simpa using hy𝒜, ?_⟩,
    e.apply_symm_apply y⟩
  exact fun hm ↦ hyB ⟨e.symm y, hm, e.apply_symm_apply y⟩

/-- Equivalence of `Order.Ideal.IsPIdeal` across `Order.Ideal.mapEquiv`. -/
@[grind =]
theorem isPIdeal_mapEquiv_iff {e : α ≃ β} {I : Order.Ideal (Set α)} :
    (mapEquiv e I).IsPIdeal ↔ I.IsPIdeal :=
  ⟨fun h ↦ mapEquiv_symm_apply e I ▸ h.mapEquiv e.symm, fun h ↦ h.mapEquiv e⟩

/-- Preservation of `Order.Ideal.IsCountablyGenerated` under `Order.Ideal.mapEquiv`. -/
theorem IsCountablyGenerated.mapEquiv {I : Order.Ideal (Set α)} (hI : I.IsCountablyGenerated)
    (e : α ≃ β) : (mapEquiv e I).IsCountablyGenerated := by
  rw [isCountablyGenerated_iff_exists_seq] at hI ⊢
  obtain ⟨B, hBI, hcof⟩ := hI
  refine ⟨fun n ↦ e '' B n,
    fun n ↦ by rw [mem_mapEquiv_iff, e.preimage_image]; exact hBI n, fun A hA ↦ ?_⟩
  obtain ⟨n, hn⟩ := hcof (e ⁻¹' A) (mem_mapEquiv_iff.mp hA)
  exact ⟨n, fun y hy ↦ ⟨e.symm y, hn (by simpa using hy), e.apply_symm_apply y⟩⟩

/-- Equivalence of `Order.Ideal.IsCountablyGenerated` across `Order.Ideal.mapEquiv`. -/
@[grind =]
theorem isCountablyGenerated_mapEquiv_iff {e : α ≃ β} {I : Order.Ideal (Set α)} :
    (mapEquiv e I).IsCountablyGenerated ↔ I.IsCountablyGenerated :=
  ⟨fun h ↦ mapEquiv_symm_apply e I ▸ h.mapEquiv e.symm, fun h ↦ h.mapEquiv e⟩

end MapEquiv

/-! ### Section 7: Fubini products of set ideals -/

section FubiniProd

variable {α β : Type*}

/-- The *Fubini product* $\mathcal{I} \times \mathcal{J}$ of set ideals `I : Order.Ideal (Set α)`
and `J : Order.Ideal (Set β)`, with carrier
$\{A \subseteq \alpha \times \beta \mid \{x : \alpha \mid \mathrm{Prod.mk}\;x\,^{-1}(A) \notin J\}
\in I\}$. -/
def fubiniProd (I : Order.Ideal (Set α)) (J : Order.Ideal (Set β)) :
    Order.Ideal (Set (α × β)) where
  toLowerSet :=
    ⟨{A : Set (α × β) | {x : α | Prod.mk x ⁻¹' A ∉ J} ∈ I},
      fun A B hBA hA ↦ I.lower
        (show {x : α | Prod.mk x ⁻¹' B ∉ J} ⊆ {x : α | Prod.mk x ⁻¹' A ∉ J} from
          fun _ hx hxA ↦ hx (J.lower (preimage_mono hBA) hxA)) hA⟩
  nonempty' := ⟨∅, by
    have hem : {x : α | Prod.mk x ⁻¹' (∅ : Set (α × β)) ∉ J} = ∅ :=
      eq_empty_of_forall_notMem fun _ hx ↦ hx J.bot_mem
    rw [mem_ofPred_eq, hem]; exact I.bot_mem⟩
  directed' A hA B hB :=
    ⟨A ∪ B, I.lower
      (show {x : α | Prod.mk x ⁻¹' (A ∪ B) ∉ J} ⊆
          {x : α | Prod.mk x ⁻¹' A ∉ J} ∪ {x : α | Prod.mk x ⁻¹' B ∉ J} from fun x hx ↦ by
        rw [mem_ofPred_eq, preimage_union] at hx
        by_contra hnot
        rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_not, not_not] at hnot
        exact hx (J.sup_mem hnot.1 hnot.2)) (I.sup_mem hA hB),
      subset_union_left, subset_union_right⟩

/-- Definitional unfolding of `Order.Ideal.fubiniProd`. -/
lemma fubiniProd_def (I : Order.Ideal (Set α)) (J : Order.Ideal (Set β)) :
    (fubiniProd I J : Set (Set (α × β))) =
      {A : Set (α × β) | {x : α | Prod.mk x ⁻¹' A ∉ J} ∈ I} := by rfl

/-- Membership characterization for `Order.Ideal.fubiniProd`. -/
@[simp, grind =]
lemma mem_fubiniProd_iff {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)} {A : Set (α × β)} :
    A ∈ fubiniProd I J ↔ {x : α | Prod.mk x ⁻¹' A ∉ J} ∈ I := Iff.rfl

/-- Right-boundary characterization: $A \in \mathcal{I} \times \bot$ if and only if
$\mathrm{Prod.fst}[A] \in \mathcal{I}$. -/
theorem mem_fubiniProd_bot_right_iff {I : Order.Ideal (Set α)} {A : Set (α × β)} :
    A ∈ fubiniProd I (⊥ : Order.Ideal (Set β)) ↔ Prod.fst '' A ∈ I := by
  rw [mem_fubiniProd_iff]
  have hset : {x : α | Prod.mk x ⁻¹' A ∉ (⊥ : Order.Ideal (Set β))} = Prod.fst '' A := by
    ext x
    simp only [mem_ofPred_eq, ← principal_bot, bot_eq_empty, mem_principal, subset_empty_iff,
      ne_empty_iff_nonempty, Set.Nonempty, mem_preimage, mem_image, Prod.exists,
      exists_and_right, exists_eq_right]
  rw [hset]

/-- Left-boundary characterization: $A \in \bot \times \mathcal{J}$ if and only if every vertical
fiber $\mathrm{Prod.mk}\;x\,^{-1}(A)$ belongs to $\mathcal{J}$. -/
theorem mem_bot_fubiniProd_left_iff {J : Order.Ideal (Set β)} {A : Set (α × β)} :
    A ∈ fubiniProd (⊥ : Order.Ideal (Set α)) J ↔ ∀ x : α, Prod.mk x ⁻¹' A ∈ J := by
  rw [mem_fubiniProd_iff, ← principal_bot, bot_eq_empty, mem_principal, subset_empty_iff,
    eq_empty_iff_forall_notMem]; simp

/-- Monotonicity of `Order.Ideal.fubiniProd` in both ideal arguments. -/
theorem fubiniProd_mono {I₁ I₂ : Order.Ideal (Set α)} {J₁ J₂ : Order.Ideal (Set β)}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) : fubiniProd I₁ J₁ ≤ fubiniProd I₂ J₂ :=
  fun A hA ↦ hI (I₁.lower
    (show {x : α | Prod.mk x ⁻¹' A ∉ J₂} ⊆ {x : α | Prod.mk x ⁻¹' A ∉ J₁} from
      fun _ hx hx₁ ↦ hx (hJ hx₁)) hA)

/-- Exact properness characterization for `Order.Ideal.fubiniProd`. -/
theorem isProper_fubiniProd_iff {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)} :
    (fubiniProd I J).IsProper ↔ I.IsProper ∧ J.IsProper := by
  simp only [isProper_iff_top_notMem, top_eq_univ, mem_fubiniProd_iff, preimage_univ]
  by_cases hJ : (univ : Set β) ∈ J
  · have hem : ({x : α | (univ : Set β) ∉ J} : Set α) = ∅ :=
      eq_empty_of_forall_notMem fun _ h ↦ h hJ
    rw [hem]
    exact ⟨fun h ↦ False.elim (h I.bot_mem), fun ⟨_, hJ'⟩ ↦ False.elim (hJ' hJ)⟩
  · have huniv : ({x : α | (univ : Set β) ∉ J} : Set α) = univ := eq_univ_of_forall fun _ ↦ hJ
    rw [huniv]; exact ⟨fun hI ↦ ⟨hI, hJ⟩, fun ⟨hI, _⟩ ↦ hI⟩

/-- If `I` and `J` are proper ideals, then `fubiniProd I J` is proper. -/
theorem isProper_fubiniProd {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hI : I.IsProper) (hJ : J.IsProper) : (fubiniProd I J).IsProper :=
  isProper_fubiniProd_iff.mpr ⟨hI, hJ⟩

private lemma isFree_fubiniProd_of_left {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hI : I.IsFree) (hJ : J.IsProper) : (fubiniProd I J).IsFree := by
  rw [isFree_iff_forall_singleton_mem]
  refine ⟨isProper_fubiniProd hI.toIsProper hJ, fun ⟨a, b⟩ ↦ ?_⟩
  rw [mem_fubiniProd_iff]
  refine I.lower (show {x : α | Prod.mk x ⁻¹' ({(a, b)} : Set (α × β)) ∉ J} ⊆ {a} from
    fun x hx ↦ by
      rw [mem_singleton_iff]
      by_contra hxa
      have hem : Prod.mk x ⁻¹' ({(a, b)} : Set (α × β)) = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ hxa (Prod.mk.inj (mem_singleton_iff.mp hy)).1
      exact hx (hem ▸ J.bot_mem)) (hI.singleton_mem a)

private lemma isFree_fubiniProd_of_right {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hI : I.IsProper) (hJ : J.IsFree) : (fubiniProd I J).IsFree := by
  rw [isFree_iff_forall_singleton_mem]
  refine ⟨isProper_fubiniProd hI hJ.toIsProper, fun ⟨a, b⟩ ↦ ?_⟩
  rw [mem_fubiniProd_iff]
  have hem : {x : α | Prod.mk x ⁻¹' ({(a, b)} : Set (α × β)) ∉ J} = ∅ :=
    eq_empty_of_forall_notMem fun _ hx ↦ hx <|
      J.lower (fun _ hy ↦ (Prod.mk.inj (mem_singleton_iff.mp hy)).2) (hJ.singleton_mem b)
  rw [hem]; exact I.bot_mem

/-- If `I` and `J` are free ideals, then `fubiniProd I J` is free. -/
theorem isFree_fubiniProd {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hI : I.IsFree) (hJ : J.IsFree) : (fubiniProd I J).IsFree :=
  isFree_fubiniProd_of_left hI hJ.toIsProper

/-- If $\beta$ is nonempty and `I` is free, then `fubiniProd I ⊥` is free. -/
theorem isFree_fubiniProd_bot [Nonempty β] {I : Order.Ideal (Set α)} (hI : I.IsFree) :
    (fubiniProd I (⊥ : Order.Ideal (Set β))).IsFree :=
  isFree_fubiniProd_of_left hI (by rw [← principal_bot, isProper_principal_iff]; exact bot_ne_top)

/-- If $\alpha$ is nonempty and `J` is free, then `fubiniProd ⊥ J` is free. -/
theorem isFree_bot_fubiniProd [Nonempty α] {J : Order.Ideal (Set β)} (hJ : J.IsFree) :
    (fubiniProd (⊥ : Order.Ideal (Set α)) J).IsFree :=
  isFree_fubiniProd_of_right (by rw [← principal_bot, isProper_principal_iff]; exact bot_ne_top)
    hJ

/-- Left lifting of tallness: if `I` is free and tall, then `fubiniProd I J` is tall for every
ideal `J` on $\beta$. -/
theorem isTall_fubiniProd_left {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hfree : I.IsFree) (hI : I.IsTall) : (fubiniProd I J).IsTall := fun A hA ↦ by
  by_cases hp : (Prod.fst '' A).Finite
  · refine ⟨A, ?_, hA, Subset.rfl⟩
    rw [mem_fubiniProd_iff]
    refine I.lower (show {x : α | Prod.mk x ⁻¹' A ∉ J} ⊆ Prod.fst '' A from fun x hx ↦ ?_)
      (hfree.finite_mem hp)
    by_contra hxnot
    have hem : Prod.mk x ⁻¹' A = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ hxnot ⟨(x, y), hy, rfl⟩
    exact hx (hem ▸ J.bot_mem)
  · obtain ⟨C, hCI, hCinf, hCsub⟩ := hI (Prod.fst '' A) (not_finite.mp hp)
    let B : Set (α × β) := {p ∈ A | p.1 ∈ C}
    have hproj : Prod.fst '' B = C := Subset.antisymm (by rintro _ ⟨p, hpB, rfl⟩; exact hpB.2)
      fun x hxC ↦ let ⟨⟨x', y⟩, hpA, heq⟩ := hCsub hxC; ⟨(x', y), ⟨hpA, heq.symm ▸ hxC⟩, heq⟩
    refine ⟨B, ?_, fun hBfin ↦ hCinf (hproj ▸ hBfin.image Prod.fst), fun _ hpB ↦ hpB.1⟩
    rw [mem_fubiniProd_iff]
    refine I.lower (show {x : α | Prod.mk x ⁻¹' B ∉ J} ⊆ C from fun x hx ↦ ?_) hCI
    by_contra hxC
    have hem : Prod.mk x ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun _ hy ↦ hxC hy.2
    exact hx (hem ▸ J.bot_mem)

/-- Right lifting of tallness: if `J` is free and tall, then `fubiniProd I J` is tall for every
ideal `I` on $\alpha$. -/
theorem isTall_fubiniProd_right {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hfree : J.IsFree) (hJ : J.IsTall) : (fubiniProd I J).IsTall := fun A hA ↦ by
  classical
  by_cases hp : (Prod.fst '' A).Finite
  · have hex_inf : ∃ x ∈ Prod.fst '' A, (Prod.mk x ⁻¹' A).Infinite := by
      by_contra! hall_fin
      refine hA ((hp.biUnion fun x hx ↦ (hall_fin x hx).image (Prod.mk x)).subset ?_)
      rintro ⟨x, y⟩ hxy; exact mem_biUnion ⟨(x, y), hxy, rfl⟩ ⟨y, hxy, rfl⟩
    obtain ⟨x₀, _, hx₀_inf⟩ := hex_inf
    obtain ⟨C, hCJ, hCinf, hCsub⟩ := hJ (Prod.mk x₀ ⁻¹' A) hx₀_inf
    refine ⟨Prod.mk x₀ '' C, ?_, hCinf.image (Prod.mk_right_injective x₀).injOn,
      by rintro _ ⟨y, hyC, rfl⟩; exact hCsub hyC⟩
    rw [mem_fubiniProd_iff]
    have hem : {x : α | Prod.mk x ⁻¹' (Prod.mk x₀ '' C) ∉ J} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ hx ?_
      rcases eq_or_ne x x₀ with rfl | hne
      · rw [(Prod.mk_right_injective x).preimage_image C]; exact hCJ
      · have h0 : Prod.mk x ⁻¹' (Prod.mk x₀ '' C) = ∅ :=
          eq_empty_of_forall_notMem fun _ ⟨_, _, heq⟩ ↦ hne (Prod.mk.inj heq).1.symm
        rw [h0]; exact J.bot_mem
    rw [hem]; exact I.bot_mem
  · have hex_y : ∀ x : Prod.fst '' A, ∃ y : β, (x.val, y) ∈ A := fun x ↦
      let ⟨⟨_, y⟩, hxy, heq⟩ := x.property; ⟨y, heq ▸ hxy⟩
    choose f hf using hex_y
    let g : Prod.fst '' A → α × β := fun x ↦ (x.val, f x)
    have hg_inj : Injective g := fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1
    have : Infinite (Prod.fst '' A) := (not_finite.mp hp).to_subtype
    refine ⟨range g, ?_, infinite_range_of_injective hg_inj, by rintro _ ⟨x, rfl⟩; exact hf x⟩
    rw [mem_fubiniProd_iff]
    have hem : {x : α | Prod.mk x ⁻¹' range g ∉ J} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ hx (hfree.finite_mem ?_)
      refine Set.Subsingleton.finite fun _ ⟨u₁, hu₁⟩ _ ⟨u₂, hu₂⟩ ↦ ?_
      have hu : u₁ = u₂ := Subtype.ext ((Prod.mk.inj hu₁).1.trans (Prod.mk.inj hu₂).1.symm)
      exact (Prod.mk.inj hu₁).2.symm.trans (hu ▸ (Prod.mk.inj hu₂).2)
    rw [hem]; exact I.bot_mem

/-- The Fubini product `fubiniProd (Order.Ideal.finite α) (Order.Ideal.finite β)`
($\mathrm{Fin}(\alpha) \times \mathrm{Fin}(\beta)$) is tall for any types $\alpha$ and
$\beta$. -/
theorem isTall_fubiniProd_finite (α β : Type*) :
    (fubiniProd (PaperLib.Order.Ideal.finite α) (PaperLib.Order.Ideal.finite β)).IsTall :=
  fun A hA ↦ by
  classical
  by_cases hp : (Prod.fst '' A).Finite
  · have hex_inf : ∃ x ∈ Prod.fst '' A, (Prod.mk x ⁻¹' A).Infinite := by
      by_contra! hall_fin
      refine hA ((hp.biUnion fun x hx ↦ (hall_fin x hx).image (Prod.mk x)).subset ?_)
      rintro ⟨x, y⟩ hxy; exact mem_biUnion ⟨(x, y), hxy, rfl⟩ ⟨y, hxy, rfl⟩
    obtain ⟨x₀, _, hx₀_inf⟩ := hex_inf
    refine ⟨Prod.mk x₀ '' (Prod.mk x₀ ⁻¹' A), ?_,
      hx₀_inf.image (Prod.mk_right_injective x₀).injOn, by rintro _ ⟨y, hy, rfl⟩; exact hy⟩
    rw [mem_fubiniProd_iff]
    refine (PaperLib.Order.Ideal.finite α).lower
      (show {x : α | Prod.mk x ⁻¹' (Prod.mk x₀ '' (Prod.mk x₀ ⁻¹' A)) ∉
            PaperLib.Order.Ideal.finite β} ⊆
          {x₀} from fun x hx ↦ ?_)
      (PaperLib.Order.Ideal.mem_finite.mpr (finite_singleton x₀))
    rw [mem_singleton_iff]; by_contra hne
    have h0 : Prod.mk x ⁻¹' (Prod.mk x₀ '' (Prod.mk x₀ ⁻¹' A)) = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨_, _, heq⟩ ↦ hne (Prod.mk.inj heq).1.symm
    exact hx (h0 ▸ (PaperLib.Order.Ideal.finite β).bot_mem)
  · have hex_y : ∀ x : Prod.fst '' A, ∃ y : β, (x.val, y) ∈ A := fun x ↦
      let ⟨⟨_, y⟩, hxy, heq⟩ := x.property; ⟨y, heq ▸ hxy⟩
    choose f hf using hex_y
    let g : Prod.fst '' A → α × β := fun x ↦ (x.val, f x)
    have hg_inj : Injective g := fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1
    have : Infinite (Prod.fst '' A) := (not_finite.mp hp).to_subtype
    refine ⟨range g, ?_, infinite_range_of_injective hg_inj, by rintro _ ⟨x, rfl⟩; exact hf x⟩
    rw [mem_fubiniProd_iff]
    have hem : {x : α | Prod.mk x ⁻¹' range g ∉ PaperLib.Order.Ideal.finite β} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ hx (PaperLib.Order.Ideal.mem_finite.mpr ?_)
      refine Set.Subsingleton.finite fun _ ⟨u₁, hu₁⟩ _ ⟨u₂, hu₂⟩ ↦ ?_
      have hu : u₁ = u₂ := Subtype.ext ((Prod.mk.inj hu₁).1.trans (Prod.mk.inj hu₂).1.symm)
      exact (Prod.mk.inj hu₁).2.symm.trans (hu ▸ (Prod.mk.inj hu₂).2)
    rw [hem]; exact (PaperLib.Order.Ideal.finite α).bot_mem

/-- If $\beta$ is nonempty and `I` is not tall, then `fubiniProd I ⊥` is not tall. -/
theorem not_isTall_fubiniProd_bot [Nonempty β] {I : Order.Ideal (Set α)} (hI : ¬ I.IsTall) :
    ¬ (fubiniProd I (⊥ : Order.Ideal (Set β))).IsTall := by
  intro htall; rw [isTall_iff] at hI; push Not at hI
  obtain ⟨S, hSinf, hSno⟩ := hI; obtain ⟨b₀⟩ := ‹Nonempty β›
  obtain ⟨B, hBmem, hBinf, hBsub⟩ :=
    htall ((fun x : α ↦ (x, b₀)) '' S) (hSinf.image fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
  rw [mem_fubiniProd_bot_right_iff] at hBmem
  have hproj_sub : Prod.fst '' B ⊆ S := by
    rintro _ ⟨_, hpB, rfl⟩; obtain ⟨x, hxS, rfl⟩ := hBsub hpB; exact hxS
  have hproj_fin : (Prod.fst '' B).Finite := by
    by_contra hinf; exact hSno _ hBmem (not_finite.mp hinf) hproj_sub
  refine hBinf ((hproj_fin.image fun x ↦ (x, b₀)).subset fun p hpB ↦ ?_)
  obtain ⟨x, _, rfl⟩ := hBsub hpB; exact ⟨x, ⟨(x, b₀), hpB, rfl⟩, rfl⟩

/-- If $\alpha$ is nonempty and `J` is not tall, then `fubiniProd ⊥ J` is not tall. -/
theorem not_isTall_bot_fubiniProd [Nonempty α] {J : Order.Ideal (Set β)} (hJ : ¬ J.IsTall) :
    ¬ (fubiniProd (⊥ : Order.Ideal (Set α)) J).IsTall := by
  intro htall; rw [isTall_iff] at hJ; push Not at hJ
  obtain ⟨S, hSinf, hSno⟩ := hJ; obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨B, hBmem, hBinf, hBsub⟩ :=
    htall (Prod.mk a₀ '' S) (hSinf.image (Prod.mk_right_injective a₀).injOn)
  have hfib_mem : Prod.mk a₀ ⁻¹' B ∈ J := (mem_bot_fubiniProd_left_iff.mp hBmem) a₀
  have hfib_sub : Prod.mk a₀ ⁻¹' B ⊆ S := fun _ hy ↦
    let ⟨_, hy'S, heq⟩ := hBsub hy; (Prod.mk.inj heq).2 ▸ hy'S
  have hfib_fin : (Prod.mk a₀ ⁻¹' B).Finite := by
    by_contra hinf; exact hSno _ hfib_mem (not_finite.mp hinf) hfib_sub
  refine hBinf ((hfib_fin.image (Prod.mk a₀)).subset fun p hpB ↦ ?_)
  obtain ⟨y, _, rfl⟩ := hBsub hpB; exact ⟨y, hpB, rfl⟩

/-- If $\alpha$ is countable, $\beta$ is infinite, and `I` is free on $\alpha$, then
`fubiniProd I ⊥` is not a $P$-ideal. -/
theorem not_isPIdeal_fubiniProd_bot [Countable α] [Infinite β] {I : Order.Ideal (Set α)}
    (hI : I.IsFree) : ¬ (fubiniProd I (⊥ : Order.Ideal (Set β))).IsPIdeal := by
  have : Infinite α := hI.infinite_univ
  obtain ⟨g, hg⟩ := exists_surjective_nat α
  intro hp
  let 𝒜 : ℕ → Set (α × β) := fun n ↦ {p : α × β | p.1 = g n}
  have h𝒜 : ∀ n, 𝒜 n ∈ fubiniProd I (⊥ : Order.Ideal (Set β)) := fun n ↦
    mem_fubiniProd_bot_right_iff.mpr <| I.lower
      (by rintro _ ⟨_, hp1, rfl⟩; exact mem_singleton_iff.mpr hp1) (hI.singleton_mem (g n))
  obtain ⟨B, hBmem, hBfin⟩ := hp 𝒜 h𝒜
  rw [mem_fubiniProd_bot_right_iff] at hBmem
  have huniv : Prod.fst '' B = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨n, rfl⟩ := hg x
    have hc : (Prod.mk (g n) ⁻¹' B)ᶜ.Finite :=
      ((hBfin n).preimage (Prod.mk_right_injective (g n)).injOn).subset fun _ hy ↦ ⟨rfl, hy⟩
    obtain ⟨y, hy⟩ := (infinite_univ.sdiff hc).nonempty
    exact ⟨(g n, y), not_not.mp hy.2, rfl⟩
  have htop : (univ : Set α) ∈ I := huniv ▸ hBmem
  exact hI.toIsProper.top_notMem htop

/-- If $\alpha$ is countable and both `I` and `J` are free ideals, then `fubiniProd I J` is not a
$P$-ideal. -/
theorem not_isPIdeal_fubiniProd [Countable α] {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hI : I.IsFree) (hJ : J.IsFree) : ¬ (fubiniProd I J).IsPIdeal := by
  have : Infinite α := hI.infinite_univ
  obtain ⟨g, hg⟩ := exists_surjective_nat α
  intro hp
  let 𝒜 : ℕ → Set (α × β) := fun n ↦ {p : α × β | p.1 = g n}
  have h𝒜 : ∀ n, 𝒜 n ∈ fubiniProd I J := fun n ↦ by
    rw [mem_fubiniProd_iff]
    refine I.lower (show {x : α | Prod.mk x ⁻¹' 𝒜 n ∉ J} ⊆ {g n} from fun x hx ↦ ?_)
      (hI.singleton_mem (g n))
    rw [mem_singleton_iff]
    by_contra hne
    have hem : Prod.mk x ⁻¹' 𝒜 n = ∅ := eq_empty_of_forall_notMem fun _ hy ↦ hne hy
    exact hx (hem ▸ J.bot_mem)
  obtain ⟨B, hBmem, hBfin⟩ := hp 𝒜 h𝒜
  rw [mem_fubiniProd_iff] at hBmem
  have huniv : {x : α | Prod.mk x ⁻¹' B ∉ J} = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨n, rfl⟩ := hg x
    have hc : (Prod.mk (g n) ⁻¹' B)ᶜ.Finite :=
      ((hBfin n).preimage (Prod.mk_right_injective (g n)).injOn).subset fun _ hy ↦ ⟨rfl, hy⟩
    exact hJ.toIsProper.notMem_of_compl_mem (hJ.finite_mem hc)
  have htop : (univ : Set α) ∈ I := huniv ▸ hBmem
  exact hI.toIsProper.top_notMem htop

/-- If $\alpha$ is countable and `J` is a $P$-ideal on $\beta$, then `fubiniProd ⊥ J` is a
$P$-ideal on $\alpha \times \beta$. -/
theorem isPIdeal_bot_fubiniProd [Countable α] {J : Order.Ideal (Set β)} (hJ : J.IsPIdeal) :
    (fubiniProd (⊥ : Order.Ideal (Set α)) J).IsPIdeal := fun 𝒜 h𝒜 ↦ by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat α
  choose C hCJ hCfin using fun x : α ↦
    hJ (fun n ↦ Prod.mk x ⁻¹' 𝒜 n) fun n ↦ (mem_bot_fubiniProd_left_iff.mp (h𝒜 n)) x
  let Bfib : α → Set β := fun x ↦ C x ∪ (Finset.range (e x + 1)).sup fun k ↦ Prod.mk x ⁻¹' 𝒜 k
  have hBfibJ : ∀ x : α, Bfib x ∈ J := fun x ↦ J.sup_mem (hCJ x)
    (J.finsetSup_mem_iff.mpr fun k _ ↦ (mem_bot_fubiniProd_left_iff.mp (h𝒜 k)) x)
  refine ⟨{p : α × β | p.2 ∈ Bfib p.1}, mem_bot_fubiniProd_left_iff.mpr hBfibJ, fun n ↦ ?_⟩
  refine (((finite_lt_nat n).preimage he.injOn).biUnion fun x _ ↦
    (hCfin x n).image (Prod.mk x)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy𝒜, hxyB⟩
  have hlt : e x < n := by
    by_contra! hle
    exact hxyB (Or.inr <| Finset.le_sup (f := fun k ↦ Prod.mk x ⁻¹' 𝒜 k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hxy𝒜)
  exact mem_biUnion hlt ⟨y, ⟨hxy𝒜, fun hyC ↦ hxyB (Or.inl hyC)⟩, rfl⟩

/-- For every countable type $\alpha$, `Order.Ideal.finite α` is countably generated. -/
theorem isCountablyGenerated_finite (α : Type*) [Countable α] :
    (PaperLib.Order.Ideal.finite α).IsCountablyGenerated :=
  ⟨range ((↑) : Finset α → Set α), countable_range _,
    by rintro _ ⟨s, rfl⟩; exact PaperLib.Order.Ideal.mem_finite.mpr s.finite_toSet,
    fun _ hA ↦ let hfin := PaperLib.Order.Ideal.mem_finite.mp hA
      ⟨hfin.toFinset, mem_range_self _, fun _ hx ↦ hfin.mem_toFinset.mpr hx⟩⟩

/-- For any countable type $\alpha$ and arbitrary type $\beta$, the Fubini product
`fubiniProd (Order.Ideal.finite α) ⊥` ($\mathrm{Fin}(\alpha) \times \bot$) is countably
generated. -/
theorem isCountablyGenerated_fubiniProd_bot_finite (α β : Type*) [Countable α] :
    (fubiniProd (PaperLib.Order.Ideal.finite α)
      (⊥ : Order.Ideal (Set β))).IsCountablyGenerated := by
  rw [isCountablyGenerated_iff_exists_seq]
  obtain ⟨B, hBI, hcof⟩ := isCountablyGenerated_iff_exists_seq.mp (isCountablyGenerated_finite α)
  exact ⟨fun n ↦ Prod.fst ⁻¹' B n,
    fun n ↦ mem_fubiniProd_bot_right_iff.mpr
      ((PaperLib.Order.Ideal.finite α).lower (image_preimage_subset Prod.fst (B n)) (hBI n)),
    fun A hA ↦ let ⟨n, hn⟩ := hcof _ (mem_fubiniProd_bot_right_iff.mp hA)
      ⟨n, fun p hp ↦ hn ⟨p, hp, rfl⟩⟩⟩

/-- Diagonalization contrast: when both $\alpha$ and $\beta$ are infinite,
`fubiniProd ⊥ (Order.Ideal.finite β)` ($\bot \times \mathrm{Fin}(\beta)$) is not countably
generated. -/
theorem not_isCountablyGenerated_bot_fubiniProd_finite (α β : Type*) [Infinite α] [Infinite β] :
    ¬ (fubiniProd (⊥ : Order.Ideal (Set α))
        (PaperLib.Order.Ideal.finite β)).IsCountablyGenerated := by
  rw [isCountablyGenerated_iff_exists_seq]
  rintro ⟨B, hBmem, hcof⟩
  let ι : ℕ ↪ α := Infinite.natEmbedding α
  choose y hy using fun n : ℕ ↦
    let hfin := PaperLib.Order.Ideal.mem_finite.mp
      ((mem_bot_fubiniProd_left_iff.mp (hBmem n)) (ι n))
    show ∃ y : β, (ι n, y) ∉ B n from
      let ⟨y, hy⟩ := (infinite_univ.sdiff hfin).nonempty; ⟨y, hy.2⟩
  let A : Set (α × β) := range fun n : ℕ ↦ (ι n, y n)
  have hA : A ∈ fubiniProd (⊥ : Order.Ideal (Set α)) (PaperLib.Order.Ideal.finite β) :=
    mem_bot_fubiniProd_left_iff.mpr fun _ ↦ PaperLib.Order.Ideal.mem_finite.mpr <|
      Set.Subsingleton.finite fun _ ⟨n₁, hn₁⟩ _ ⟨n₂, hn₂⟩ ↦ by
        have hn : n₁ = n₂ := ι.injective ((Prod.mk.inj hn₁).1.trans (Prod.mk.inj hn₂).1.symm)
        exact (Prod.mk.inj hn₁).2.symm.trans (hn ▸ (Prod.mk.inj hn₂).2)
  obtain ⟨m, hm⟩ := hcof A hA
  exact hy m (hm (mem_range_self m))

end FubiniProd

end Order.Ideal
