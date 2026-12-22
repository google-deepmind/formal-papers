module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Sequences

/-!
# Restricted Sumsets, Følner Sequences, and Upper Banach Density in Abelian Groups

This module develops restricted sumsets, discrete Følner sequences, and upper Banach density on
arbitrary commutative additive groups without decidable-equality assumptions:

1. **Restricted sumsets** (`Set.restrictedAdd`): the distinct-element sumset
   $B \oplus C = \{b + c : b \in B,\, c \in C,\, b \neq c\}$, together with commutativity,
   monotonicity, inclusion in $B + C$, singleton vanishing, and diagonal translation identities.
2. **Følner sequences and upper Banach density** (`AddCommGroup.IsFolnerSeq`,
   `AddCommGroup.folnerRelDensity`, `AddCommGroup.folnerUpperDensity`,
   `AddCommGroup.upperBanachDensity`): defined via `Set.ncard` so signatures carry zero
   `DecidableEq` or `DecidablePred` binders, paired with `Finset` intersection and symmetric-
   difference bridges, monotonicity, finite subadditivity, subsequence stability, sequence-
   translation and isomorphism invariance, cardinality divergence $|Φ_N| \to \infty$ in infinite
   groups, and translation invariance.
3. **Existence, finite-index cosets, and convergent extraction**: existence of Følner sequences in
   every countable abelian group (`AddCommGroup.exists_isFolnerSeq`), convergence of coset relative
   densities to $1 / [G : H]$ (`AddCommGroup.IsFolnerSeq.tendsto_folnerRelDensity_coset`,
   `AddCommGroup.upperBanachDensity_coset`), and extraction of a Følner subsequence along which
   relative densities converge to a positive limit whenever $d^*(A) > 0$
   (`AddCommGroup.exists_isFolnerSeq_tendsto_folnerRelDensity`).

## Main declarations

- `Set.restrictedAdd`, `Set.restrictedAdd_def`, `Set.mem_restrictedAdd_iff`,
  `Set.restrictedAdd_comm`, `Set.restrictedAdd_mono`, `Set.restrictedAdd_subset_add`,
  `Set.restrictedAdd_empty_left`, `Set.restrictedAdd_empty_right`,
  `Set.restrictedAdd_singleton_self`, `Set.restrictedAdd_image_sub_self`,
  `Set.restrictedAdd_image_add_left_self`.
- `AddCommGroup.IsFolnerSeq`, `AddCommGroup.isFolnerSeq_def`, `AddCommGroup.isFolnerSeq_iff`,
  `AddCommGroup.folnerRelDensity`, `AddCommGroup.folnerRelDensity_def`,
  `AddCommGroup.folnerUpperDensity`, `AddCommGroup.folnerUpperDensity_def`,
  `AddCommGroup.upperBanachDensity`, `AddCommGroup.upperBanachDensity_def`,
  `AddCommGroup.ncard_inter_image_add_eq_card`, `AddCommGroup.isFolnerSeq_iff_card_inter_image`,
  `AddCommGroup.isFolnerSeq_iff_ncard_symmDiff_sub`,
  `AddCommGroup.isFolnerSeq_iff_ncard_symmDiff_vadd`,
  `AddCommGroup.isFolnerSeq_iff_card_symmDiff_sub`,
  `AddCommGroup.isFolnerSeq_iff_card_symmDiff_add`,
  `AddCommGroup.isFolnerSeq_iff_card_inter_sub`, `AddCommGroup.isFolnerSeq_iff_card_inter_add`,
  `AddCommGroup.folnerRelDensity_eq_card_filter_div`.
- `AddCommGroup.folnerRelDensity_nonneg`, `AddCommGroup.folnerRelDensity_le_one`,
  `AddCommGroup.folnerRelDensity_mono`, `AddCommGroup.folnerRelDensity_union_le`,
  `AddCommGroup.folnerRelDensity_empty`, `AddCommGroup.folnerRelDensity_univ`,
  `AddCommGroup.folnerRelDensity_vadd`, `AddCommGroup.folnerRelDensity_sub_singleton`,
  `AddCommGroup.folnerRelDensity_map_addEquiv`,
  `AddCommGroup.folnerUpperDensity_nonneg`, `AddCommGroup.folnerUpperDensity_le_one`,
  `AddCommGroup.folnerUpperDensity_mono`, `AddCommGroup.folnerUpperDensity_union_le`,
  `AddCommGroup.folnerUpperDensity_union_eq_left_of_eq_zero`,
  `AddCommGroup.folnerUpperDensity_empty`, `AddCommGroup.folnerUpperDensity_univ`,
  `AddCommGroup.folnerUpperDensity_univ_of_eventually_nonempty`,
  `AddCommGroup.folnerUpperDensity_comp_le`, `AddCommGroup.folnerUpperDensity_shift_eq`,
  `AddCommGroup.folnerUpperDensity_map_addEquiv`,
  `AddCommGroup.upperBanachDensity_nonneg`, `AddCommGroup.upperBanachDensity_le_one`,
  `AddCommGroup.folnerUpperDensity_le_upperBanachDensity`,
  `AddCommGroup.upperBanachDensity_le_iff`, `AddCommGroup.upperBanachDensity_pos_iff`,
  `AddCommGroup.nonempty_of_upperBanachDensity_pos`, `AddCommGroup.upperBanachDensity_mono`,
  `AddCommGroup.upperBanachDensity_union_le`, `AddCommGroup.upperBanachDensity_biUnion_le`,
  `AddCommGroup.upperBanachDensity_empty`.
- `AddCommGroup.IsFolnerSeq.comp`, `AddCommGroup.IsFolnerSeq.comp_tendsto`,
  `AddCommGroup.IsFolnerSeq.map_addRight`, `AddCommGroup.IsFolnerSeq.map_addLeft`,
  `AddCommGroup.IsFolnerSeq.image_add_left`, `AddCommGroup.IsFolnerSeq.image_add_right`,
  `AddCommGroup.IsFolnerSeq.map_addEquiv`, `AddCommGroup.isFolnerSeq_map_addEquiv_iff`,
  `AddCommGroup.IsFolnerSeq.tendsto_card_atTop`,
  `AddCommGroup.IsFolnerSeq.folnerUpperDensity_image_add_left`,
  `AddCommGroup.IsFolnerSeq.folnerUpperDensity_image_sub_right`,
  `AddCommGroup.IsFolnerSeq.folnerUpperDensity_vadd`,
  `AddCommGroup.IsFolnerSeq.folnerUpperDensity_sub_singleton`,
  `AddCommGroup.upperBanachDensity_image_add_left`,
  `AddCommGroup.upperBanachDensity_image_add_right`,
  `AddCommGroup.upperBanachDensity_image_sub_right`,
  `AddCommGroup.upperBanachDensity_vadd`, `AddCommGroup.upperBanachDensity_sub_singleton`,
  `AddCommGroup.upperBanachDensity_map_addEquiv`,
  `AddCommGroup.upperBanachDensity_preimage_addEquiv`.
- `AddCommGroup.exists_isFolnerSeq`, `AddCommGroup.upperBanachDensity_univ`,
  `AddCommGroup.IsFolnerSeq.tendsto_folnerRelDensity_coset`,
  `AddCommGroup.upperBanachDensity_coset`,
  `AddCommGroup.exists_isFolnerSeq_tendsto_folnerRelDensity`.

## References

* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

public section

open Filter
open scoped Pointwise Topology symmDiff

/-! ### Restricted sumsets -/

namespace Set

section Add

variable {G : Type*} [Add G]

/-- The restricted sumset $B \oplus C := \{b + c : b \in B,\, c \in C,\, b \neq c\}$ of two subsets
of an additive type. -/
@[expose]
def restrictedAdd (B C : Set G) : Set G :=
  {x : G | ∃ b ∈ B, ∃ c ∈ C, b ≠ c ∧ b + c = x}

/-- Definitional unfolding of `Set.restrictedAdd`. -/
theorem restrictedAdd_def (B C : Set G) :
    restrictedAdd B C = {x : G | ∃ b ∈ B, ∃ c ∈ C, b ≠ c ∧ b + c = x} := rfl

/-- Membership characterization for the restricted sumset `Set.restrictedAdd`. -/
@[simp, grind =]
lemma mem_restrictedAdd_iff {B C : Set G} {x : G} :
    x ∈ restrictedAdd B C ↔ ∃ b ∈ B, ∃ c ∈ C, b ≠ c ∧ b + c = x := Iff.rfl

/-- Monotonicity of `Set.restrictedAdd` in both arguments. -/
theorem restrictedAdd_mono {B₁ B₂ C₁ C₂ : Set G} (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    restrictedAdd B₁ C₁ ⊆ restrictedAdd B₂ C₂ := by
  rintro _ ⟨b, hb, c, hc, hne, rfl⟩; exact ⟨b, hB hb, c, hC hc, hne, rfl⟩

/-- Every restricted sumset is contained in the full pointwise sumset $B + C$. -/
theorem restrictedAdd_subset_add (B C : Set G) : restrictedAdd B C ⊆ B + C := by
  rintro _ ⟨b, hb, c, hc, _, rfl⟩; exact add_mem_add hb hc

/-- Left empty-set law for `Set.restrictedAdd`. -/
@[simp]
theorem restrictedAdd_empty_left (C : Set G) : restrictedAdd (∅ : Set G) C = ∅ := by ext x; simp

/-- Right empty-set law for `Set.restrictedAdd`. -/
@[simp]
theorem restrictedAdd_empty_right (B : Set G) : restrictedAdd B (∅ : Set G) = ∅ := by ext x; simp

/-- The restricted sumset of a singleton with itself is empty. -/
@[simp]
theorem restrictedAdd_singleton_self (x : G) : restrictedAdd ({x} : Set G) {x} = ∅ := by
  ext y; simp

end Add

section AddCommMagma

variable {G : Type*} [AddCommMagma G]

/-- Commutativity of `Set.restrictedAdd` in an additive commutative magma. -/
theorem restrictedAdd_comm (B C : Set G) : restrictedAdd B C = restrictedAdd C B := by
  ext x
  constructor
  · rintro ⟨b, hb, c, hc, hne, rfl⟩; exact ⟨c, hc, b, hb, hne.symm, add_comm c b⟩
  · rintro ⟨c, hc, b, hb, hne, rfl⟩; exact ⟨b, hb, c, hc, hne.symm, add_comm b c⟩

end AddCommMagma

section AddCommGroup

variable {G : Type*} [AddCommGroup G]

/-- Shifting $B$ by $-s$ shifts the diagonal restricted sumset $B \oplus B$ by $-(s + s)$. -/
theorem restrictedAdd_image_sub_self (B : Set G) (s : G) :
    restrictedAdd ((· - s) '' B) ((· - s) '' B) = (· - (s + s)) '' restrictedAdd B B := by
  ext y; simp only [mem_restrictedAdd_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hne, rfl⟩
    exact ⟨b + c, ⟨b, hb, c, hc, fun h ↦ hne (by rw [h]), rfl⟩, by abel⟩
  · rintro ⟨_, ⟨b, hb, c, hc, hne, rfl⟩, rfl⟩
    exact ⟨b - s, ⟨b, hb, rfl⟩, c - s, ⟨c, hc, rfl⟩, fun h ↦ hne (sub_left_injective h), by abel⟩

/-- Translating $B$ on the left by $s$ translates $B \oplus B$ by $s + s$. -/
theorem restrictedAdd_image_add_left_self (B : Set G) (s : G) :
    restrictedAdd ((s + ·) '' B) ((s + ·) '' B) = ((s + s) + ·) '' restrictedAdd B B := by
  ext y; simp only [mem_restrictedAdd_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hne, rfl⟩
    exact ⟨b + c, ⟨b, hb, c, hc, fun h ↦ hne (by rw [h]), rfl⟩, by abel⟩
  · rintro ⟨_, ⟨b, hb, c, hc, hne, rfl⟩, rfl⟩
    exact ⟨s + b, ⟨b, hb, rfl⟩, s + c, ⟨c, hc, rfl⟩, fun h ↦ hne (add_right_injective s h), by abel⟩

end AddCommGroup

end Set

/-! ### Discrete Følner sequences and upper Banach density -/

namespace AddCommGroup

section RelDensity

variable {α : Type*}

/-- Relative density $|A \cap F| / |F|$ of a set $A \subseteq \alpha$ inside a finite set $F$. -/
@[expose]
noncomputable def folnerRelDensity (F : Finset α) (A : Set α) : ℝ :=
  ((A ∩ (F : Set α)).ncard : ℝ) / (F.card : ℝ)

/-- Definitional unfolding of `AddCommGroup.folnerRelDensity`. -/
theorem folnerRelDensity_def (F : Finset α) (A : Set α) :
    folnerRelDensity F A = ((A ∩ (F : Set α)).ncard : ℝ) / (F.card : ℝ) := rfl

/-- Bridge expressing `AddCommGroup.folnerRelDensity` via `Finset.filter` when membership in $A$ is
decidable. -/
theorem folnerRelDensity_eq_card_filter_div (F : Finset α) (A : Set α) [DecidablePred (· ∈ A)] :
    folnerRelDensity F A = ((F.filter (· ∈ A)).card : ℝ) / (F.card : ℝ) := by
  rw [folnerRelDensity_def]; congr 2
  have h : A ∩ (F : Set α) = ((F.filter (· ∈ A) : Finset α) : Set α) := by ext x; simp [and_comm]
  rw [h, Set.ncard_coe_finset]

/-- Relative density in any finite set is nonnegative. -/
theorem folnerRelDensity_nonneg (F : Finset α) (A : Set α) : 0 ≤ folnerRelDensity F A := by
  rw [folnerRelDensity_def]; positivity

/-- Relative density in any finite set is at most $1$. -/
theorem folnerRelDensity_le_one (F : Finset α) (A : Set α) : folnerRelDensity F A ≤ 1 := by
  classical
  rw [folnerRelDensity_eq_card_filter_div]
  rcases Nat.eq_zero_or_pos F.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

/-- Monotonicity of `AddCommGroup.folnerRelDensity` in the target set. -/
theorem folnerRelDensity_mono (F : Finset α) {A B : Set α} (h : A ⊆ B) :
    folnerRelDensity F A ≤ folnerRelDensity F B := by
  classical
  rw [folnerRelDensity_eq_card_filter_div, folnerRelDensity_eq_card_filter_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Nat.cast_le]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

/-- Finite subadditivity of `AddCommGroup.folnerRelDensity` on binary unions. -/
theorem folnerRelDensity_union_le (F : Finset α) (A B : Set α) :
    folnerRelDensity F (A ∪ B) ≤ folnerRelDensity F A + folnerRelDensity F B := by
  classical
  rw [folnerRelDensity_eq_card_filter_div, folnerRelDensity_eq_card_filter_div,
    folnerRelDensity_eq_card_filter_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, Nat.cast_le]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx; simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union] at hx ⊢; tauto

/-- The empty set has relative density $0$ in every finite set. -/
@[simp]
theorem folnerRelDensity_empty (F : Finset α) : folnerRelDensity F (∅ : Set α) = 0 := by
  simp [folnerRelDensity_def]

/-- `Set.univ` has relative density $1$ in every nonempty finite set. -/
theorem folnerRelDensity_univ {F : Finset α} (hF : F.Nonempty) :
    folnerRelDensity F (Set.univ : Set α) = 1 := by
  have hpos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  rw [folnerRelDensity_def, Set.univ_inter, Set.ncard_coe_finset, div_self hpos.ne']

/-- Translating $A$ on the left by $g$ shifts the finite window $F$ by $-g$. -/
theorem folnerRelDensity_vadd {G : Type*} [AddGroup G] (F : Finset G) (g : G) (A : Set G) :
    folnerRelDensity F (g +ᵥ A) = folnerRelDensity (F.map (Equiv.addLeft (-g)).toEmbedding) A := by
  rw [folnerRelDensity_def, folnerRelDensity_def, Finset.card_map]
  have hinter : (g +ᵥ A) ∩ (F : Set G) =
      (g + ·) '' (A ∩ ((F.map (Equiv.addLeft (-g)).toEmbedding : Finset G) : Set G)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      Set.mem_image, Finset.coe_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, Finset.mem_coe]
    constructor
    · rintro ⟨hxA, hxF⟩
      exact ⟨-g + x, ⟨hxA, x, hxF, rfl⟩, by simp⟩
    · rintro ⟨y, ⟨hyA, z, hzF, hzy⟩, rfl⟩
      subst hzy
      exact ⟨by simpa [neg_add_cancel_left] using hyA, by simpa [add_neg_cancel_left] using hzF⟩
  rw [hinter, Set.ncard_image_of_injective _ (add_right_injective g)]

/-- Relative density is preserved under additive group isomorphisms. -/
theorem folnerRelDensity_map_addEquiv {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (F : Finset G) (A : Set G) :
    folnerRelDensity (F.map e.toEquiv.toEmbedding) (e '' A) = folnerRelDensity F A := by
  rw [folnerRelDensity_def, folnerRelDensity_def, Finset.card_map]
  have hcoe : ((F.map e.toEquiv.toEmbedding : Finset H) : Set H) = e '' (F : Set G) := by
    ext y; simp
  rw [hcoe, ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective]

private lemma card_filter_le_add_sub {P Q : Finset α} [DecidableEq α] (C : Set α)
    [DecidablePred (· ∈ C)] :
    (P.filter (· ∈ C)).card ≤ (Q.filter (· ∈ C)).card + (P.card - (P ∩ Q).card) := by
  have h1 : P.filter (· ∈ C) ⊆ Q.filter (· ∈ C) ∪ (P \ Q) := fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    exact if hq : x ∈ Q then Or.inl ⟨hq, hx.2⟩ else Or.inr ⟨hx.1, hq⟩
  have h2 : (P \ Q).card = P.card - (P ∩ Q).card := by
    have := Finset.card_sdiff_add_card_inter P Q; omega
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by rw [h2]))

end RelDensity

section UpperDensity

variable {G : Type*}

/-- Upper density $\overline{d}_\Phi(A) = \limsup_{N \to \infty} |A \cap \Phi_N| / |\Phi_N|$ of a
set $A$ along a sequence $\Phi : \mathbb{N} \to \mathrm{Finset}\, G$. -/
@[expose]
noncomputable def folnerUpperDensity (Φ : ℕ → Finset G) (A : Set G) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ folnerRelDensity (Φ N) A) Filter.atTop

/-- Definitional unfolding of `AddCommGroup.folnerUpperDensity`. -/
theorem folnerUpperDensity_def (Φ : ℕ → Finset G) (A : Set G) :
    folnerUpperDensity Φ A =
      Filter.limsup (fun N : ℕ ↦ folnerRelDensity (Φ N) A) Filter.atTop :=
  rfl

private lemma isBoundedUnder_folnerRelDensity (Φ : ℕ → Finset G) (A : Set G) :
    IsBoundedUnder (· ≤ ·) atTop (fun N ↦ folnerRelDensity (Φ N) A) :=
  isBoundedUnder_of_eventually_le (a := 1)
    (Eventually.of_forall fun _ ↦ folnerRelDensity_le_one _ _)

private lemma isCoboundedUnder_folnerRelDensity (Φ : ℕ → Finset G) (A : Set G) :
    IsCoboundedUnder (· ≤ ·) atTop (fun N ↦ folnerRelDensity (Φ N) A) :=
  isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ folnerRelDensity_nonneg _ _

/-- Upper density along any sequence of finite sets is nonnegative. -/
theorem folnerUpperDensity_nonneg (Φ : ℕ → Finset G) (A : Set G) :
    0 ≤ folnerUpperDensity Φ A :=
  le_limsup_of_le (isBoundedUnder_folnerRelDensity Φ A) fun _ hc ↦ by
    obtain ⟨N, hN⟩ := hc.exists; exact (folnerRelDensity_nonneg _ _).trans hN

/-- Upper density along any sequence of finite sets is at most $1$. -/
theorem folnerUpperDensity_le_one (Φ : ℕ → Finset G) (A : Set G) :
    folnerUpperDensity Φ A ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_folnerRelDensity Φ A)
    (Eventually.of_forall fun _ ↦ folnerRelDensity_le_one _ _)

/-- An eventual upper bound on relative densities bounds `AddCommGroup.folnerUpperDensity`. -/
theorem folnerUpperDensity_le_of_eventually {Φ : ℕ → Finset G} {A : Set G} {c : ℝ}
    (h : ∀ᶠ N in atTop, folnerRelDensity (Φ N) A ≤ c) : folnerUpperDensity Φ A ≤ c :=
  limsup_le_of_le (isCoboundedUnder_folnerRelDensity Φ A) h

/-- If $\overline{d}_\Phi(A) < c$, then eventually $|A \cap \Phi_N| / |\Phi_N| < c$. -/
theorem eventually_folnerRelDensity_lt (Φ : ℕ → Finset G) (A : Set G) {c : ℝ}
    (hc : folnerUpperDensity Φ A < c) : ∀ᶠ N in atTop, folnerRelDensity (Φ N) A < c :=
  eventually_lt_of_limsup_lt hc (isBoundedUnder_folnerRelDensity Φ A)

/-- If the relative densities along $\Phi$ converge to $c$, then $\overline{d}_\Phi(A) = c$. -/
theorem folnerUpperDensity_eq_of_tendsto {Φ : ℕ → Finset G} {A : Set G} {c : ℝ}
    (h : Tendsto (fun N ↦ folnerRelDensity (Φ N) A) atTop (𝓝 c)) :
    folnerUpperDensity Φ A = c := h.limsup_eq

/-- Monotonicity of `AddCommGroup.folnerUpperDensity` in the set argument. -/
theorem folnerUpperDensity_mono (Φ : ℕ → Finset G) {A B : Set G} (h : A ⊆ B) :
    folnerUpperDensity Φ A ≤ folnerUpperDensity Φ B :=
  limsup_le_limsup (Eventually.of_forall fun _ ↦ folnerRelDensity_mono _ h)
    (isCoboundedUnder_folnerRelDensity Φ A) (isBoundedUnder_folnerRelDensity Φ B)

/-- Subadditivity of `AddCommGroup.folnerUpperDensity` on binary unions. -/
theorem folnerUpperDensity_union_le (Φ : ℕ → Finset G) (A B : Set G) :
    folnerUpperDensity Φ (A ∪ B) ≤ folnerUpperDensity Φ A + folnerUpperDensity Φ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ folnerUpperDensity_le_of_eventually ?_
  have hA := eventually_folnerRelDensity_lt Φ A
    (show folnerUpperDensity Φ A < folnerUpperDensity Φ A + ε / 2 by linarith)
  have hB := eventually_folnerRelDensity_lt Φ B
    (show folnerUpperDensity Φ B < folnerUpperDensity Φ B + ε / 2 by linarith)
  filter_upwards [hA, hB] with N hAN hBN
  linarith [folnerRelDensity_union_le (Φ N) A B]

/-- Unioning with a set of zero upper density preserves `AddCommGroup.folnerUpperDensity`. -/
theorem folnerUpperDensity_union_eq_left_of_eq_zero (Φ : ℕ → Finset G) (A : Set G)
    {B : Set G} (hB : folnerUpperDensity Φ B = 0) :
    folnerUpperDensity Φ (A ∪ B) = folnerUpperDensity Φ A :=
  le_antisymm ((folnerUpperDensity_union_le Φ A B).trans_eq (by rw [hB, add_zero]))
    (folnerUpperDensity_mono Φ Set.subset_union_left)

/-- The empty set has upper density $0$ along every sequence of finite sets. -/
@[simp]
theorem folnerUpperDensity_empty (Φ : ℕ → Finset G) :
    folnerUpperDensity Φ (∅ : Set G) = 0 := by rw [folnerUpperDensity_def]; simp

/-- `Set.univ` has upper density $1$ along every eventually nonempty sequence of finite sets. -/
theorem folnerUpperDensity_univ_of_eventually_nonempty {Φ : ℕ → Finset G}
    (hΦ : ∀ᶠ N in atTop, (Φ N).Nonempty) :
    folnerUpperDensity Φ (Set.univ : Set G) = 1 := by
  rw [folnerUpperDensity_def]
  have hev : (fun N ↦ folnerRelDensity (Φ N) (Set.univ : Set G)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
    hΦ.mono fun _ hN ↦ folnerRelDensity_univ hN
  rw [limsup_congr hev, limsup_const]

/-- `Set.univ` has upper density $1$ along every sequence of nonempty finite sets. -/
theorem folnerUpperDensity_univ {Φ : ℕ → Finset G} (hΦ : ∀ N, (Φ N).Nonempty) :
    folnerUpperDensity Φ (Set.univ : Set G) = 1 :=
  folnerUpperDensity_univ_of_eventually_nonempty (Eventually.of_forall hΦ)

/-- Passing to any reindexing tending to infinity can only decrease
`AddCommGroup.folnerUpperDensity`. -/
theorem folnerUpperDensity_comp_le (Φ : ℕ → Finset G) (A : Set G) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    folnerUpperDensity (Φ ∘ φ) A ≤ folnerUpperDensity Φ A :=
  limsup_le_limsup_of_le hφ (isCoboundedUnder_folnerRelDensity (Φ ∘ φ) A)
    (isBoundedUnder_folnerRelDensity Φ A)

/-- Shifting indices by a constant offset preserves `AddCommGroup.folnerUpperDensity`. -/
theorem folnerUpperDensity_shift_eq (Φ : ℕ → Finset G) (A : Set G) (K : ℕ) :
    folnerUpperDensity (fun N ↦ Φ (N + K)) A = folnerUpperDensity Φ A := by
  refine le_antisymm (folnerUpperDensity_comp_le Φ A (tendsto_add_atTop_nat K)) ?_
  let r : ℕ → ℝ := fun N ↦ folnerRelDensity (Φ N) A
  have hev : r =ᶠ[atTop] fun N ↦ r ((N - K) + K) :=
    (eventually_ge_atTop K).mono fun N hN ↦ by dsimp [r]; rw [Nat.sub_add_cancel hN]
  have hsub : Tendsto (fun N : ℕ ↦ N - K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + K, fun _ hn ↦ by omega⟩
  rw [folnerUpperDensity_def, folnerUpperDensity_def, limsup_congr hev]
  exact limsup_le_limsup_of_le hsub
    (isCoboundedUnder_folnerRelDensity (fun N ↦ Φ (N - K + K)) A)
    (isBoundedUnder_folnerRelDensity (fun N ↦ Φ (N + K)) A)

/-- Upper density along a sequence of finite windows is preserved under additive group
isomorphisms. -/
theorem folnerUpperDensity_map_addEquiv {H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (Φ : ℕ → Finset G) (A : Set G) :
    folnerUpperDensity (fun N ↦ (Φ N).map e.toEquiv.toEmbedding) (e '' A) =
      folnerUpperDensity Φ A := by
  simp only [folnerUpperDensity_def, folnerRelDensity_map_addEquiv]

end UpperDensity

section FolnerAndBanach

variable {G : Type*} [AddCommGroup G]

/-- A discrete Følner sequence in an additive commutative group $G$: a sequence of nonempty finite
subsets $\Phi_N \subseteq G$ such that $|\Phi_N \cap (g + \Phi_N)| / |\Phi_N| \to 1$ for every
$g \in G$. -/
@[expose]
def IsFolnerSeq (Φ : ℕ → Finset G) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧ ∀ g : G,
    Filter.Tendsto (fun N : ℕ ↦
      (((Φ N : Set G) ∩ ((g + ·) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `AddCommGroup.IsFolnerSeq`. -/
theorem isFolnerSeq_def (Φ : ℕ → Finset G) :
    IsFolnerSeq Φ = ((∀ N : ℕ, (Φ N).Nonempty) ∧ ∀ g : G,
      Filter.Tendsto (fun N : ℕ ↦
        (((Φ N : Set G) ∩ ((g + ·) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop (nhds 1)) := rfl

/-- Logical characterization of `AddCommGroup.IsFolnerSeq`. -/
@[simp, grind =]
theorem isFolnerSeq_iff {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ N : ℕ, (Φ N).Nonempty) ∧ ∀ g : G,
      Filter.Tendsto (fun N : ℕ ↦
        (((Φ N : Set G) ∩ ((g + ·) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop (nhds 1) := Iff.rfl

/-- Every term of a Følner sequence is nonempty. -/
theorem IsFolnerSeq.nonempty {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (N : ℕ) : (Φ N).Nonempty :=
  hΦ.1 N

/-- Every term of a Følner sequence has strictly positive cardinality. -/
theorem IsFolnerSeq.card_pos {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (N : ℕ) :
    0 < (Φ N).card := (hΦ.nonempty N).card_pos

/-- Asymptotic invariance ratio $|\Phi_N \cap (g + \Phi_N)| / |\Phi_N| \to 1$ of a Følner
sequence. -/
theorem IsFolnerSeq.tendsto_inter_div {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (g : G) :
    Tendsto (fun N : ℕ ↦
      (((Φ N : Set G) ∩ ((g + ·) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ))
      atTop (𝓝 1) := hΦ.2 g

/-- Bridge equating `Set.ncard` of $(F : \mathrm{Set}\, G) \cap (g + F)$ with `Finset.card` when
`DecidableEq G` is available. -/
theorem ncard_inter_image_add_eq_card [DecidableEq G] (F : Finset G) (g : G) :
    ((F : Set G) ∩ ((g + ·) '' (F : Set G))).ncard = (F ∩ F.image (g + ·)).card := by
  rw [← Finset.coe_image, ← Finset.coe_inter, Set.ncard_coe_finset]

/-- Characterization of `AddCommGroup.IsFolnerSeq` via `Finset` intersection and image cardinalities
when `DecidableEq G` is available. -/
theorem isFolnerSeq_iff_card_inter_image [DecidableEq G] {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ N : ℕ, (Φ N).Nonempty) ∧ ∀ g : G,
      Tendsto (fun N ↦ ((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) / ((Φ N).card : ℝ))
        atTop (𝓝 1) := by simp_rw [isFolnerSeq_iff, ncard_inter_image_add_eq_card]

omit [AddCommGroup G] in
private lemma card_symmDiff_image_div_eq [DecidableEq G] {S : Finset G} (hS : S.Nonempty)
    (f : G → G) (hf : Function.Injective f) :
    (((S ∆ S.image f).card : ℝ) / (S.card : ℝ)) =
      2 * (1 - (((S ∩ S.image f).card : ℝ) / (S.card : ℝ))) := by
  let B := S.image f
  have hB : B.card = S.card := Finset.card_image_of_injective S hf
  have h1 := Finset.card_sdiff_add_card_inter S B
  have h2 := Finset.card_sdiff_add_card_inter B S; rw [Finset.inter_comm B S] at h2
  have hsd : (S ∆ B).card = (S \ B).card + (B \ S).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hcard : (S ∆ S.image f).card = 2 * (S.card - (S ∩ S.image f).card) := by
    change (S ∆ B).card = 2 * (S.card - (S ∩ B).card); omega
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hle : (S ∩ S.image f).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  rw [hcard]; push_cast [Nat.cast_sub hle]; field_simp [hpos.ne']

private lemma ncard_symmDiff_sub_eq_inter_add {S : Finset G} (hS : S.Nonempty) (g : G) :
    (((S : Set G) ∆ ((· - g) '' (S : Set G))).ncard : ℝ) / (S.card : ℝ) =
      2 * (1 - (((S : Set G) ∩ ((g + ·) '' (S : Set G))).ncard : ℝ) / (S.card : ℝ)) := by
  classical
  have himg_sub : ((· - g) '' (S : Set G)) = ((S.image (· - g) : Finset G) : Set G) := by
    ext x; simp
  have himg_add : ((g + ·) '' (S : Set G)) = ((S.image (g + ·) : Finset G) : Set G) := by
    ext x; simp
  have hinter : (S ∩ S.image (g + ·)).card = (S ∩ S.image (· - g)).card := by
    refine Finset.card_bij (fun x _ ↦ x - g) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
    · intro x hx; simp only [Finset.mem_inter, Finset.mem_image] at hx ⊢
      rcases hx with ⟨hxS, _, hyS, hyx⟩
      exact ⟨by rw [← hyx]; simpa using hyS, x, hxS, rfl⟩
    · intro y hy; simp only [Finset.mem_inter, Finset.mem_image] at hy ⊢
      rcases hy with ⟨hyS, x, hxS, hxy⟩
      exact ⟨x, ⟨hxS, y, hyS, by rw [← hxy]; abel⟩, hxy⟩
  rw [himg_sub, ← Finset.coe_symmDiff, Set.ncard_coe_finset, himg_add, ← Finset.coe_inter,
    Set.ncard_coe_finset, hinter]
  exact card_symmDiff_image_div_eq hS (· - g) (fun _ _ h ↦ sub_left_inj.mp h)

private lemma tendsto_symmDiff_zero_iff_tendsto_inter_one {u v : ℕ → ℝ}
    (huv : ∀ N, u N = 2 * (1 - v N)) :
    Tendsto u atTop (𝓝 0) ↔ Tendsto v atTop (𝓝 1) := by
  have hfn : u = fun N ↦ 2 * (1 - v N) := funext huv
  rw [hfn]
  constructor
  · intro h
    have h1 : Tendsto (fun N ↦ 1 - v N) atTop (𝓝 0) := by simpa using h.const_mul (1 / 2 : ℝ)
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  · intro h; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (2 : ℝ)

/-- Characterization of `AddCommGroup.IsFolnerSeq` via `Set.ncard` symmetric-difference decay
under negative shifts `· - g`. -/
theorem isFolnerSeq_iff_ncard_symmDiff_sub {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ ((((Φ N : Set G) ∆ ((· - g) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ)))
      atTop (𝓝 0) := by
  rw [isFolnerSeq_iff]
  refine and_congr_right fun hne ↦ forall_congr' fun g ↦ ?_
  exact (tendsto_symmDiff_zero_iff_tendsto_inter_one
    (fun N ↦ ncard_symmDiff_sub_eq_inter_add (hne N) g)).symm

/-- Characterization of `AddCommGroup.IsFolnerSeq` via `Set.ncard` symmetric-difference decay
under left translations `g +ᵥ Φ_N`. -/
theorem isFolnerSeq_iff_ncard_symmDiff_vadd {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((g +ᵥ (Φ N : Set G)) ∆ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ))
      atTop (𝓝 0) := by
  rw [isFolnerSeq_iff_ncard_symmDiff_sub]
  refine and_congr_right fun _ ↦ ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · refine (h (-g)).congr fun N ↦ ?_
    have heq : g +ᵥ (Φ N : Set G) = (· - (-g)) '' (Φ N : Set G) := by
      ext x
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_image, Finset.mem_coe, vadd_eq_add]
      exact ⟨fun hx ↦ ⟨-g + x, hx, by abel⟩,
        fun ⟨y, hy, hyx⟩ ↦ by convert hy using 1; rw [← hyx]; abel⟩
    rw [heq, symmDiff_comm]
  · refine (h (-g)).congr fun N ↦ ?_
    have heq : (· - g) '' (Φ N : Set G) = (-g) +ᵥ (Φ N : Set G) := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, neg_neg]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by convert hy using 1; rw [← hyx]; abel,
        fun hx ↦ ⟨g + x, hx, by abel⟩⟩
    rw [heq, symmDiff_comm]

/-- Characterization of `AddCommGroup.IsFolnerSeq` via `Finset` symmetric-difference decay under
negative shifts `· - g`. -/
theorem isFolnerSeq_iff_card_symmDiff_sub [DecidableEq G] {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((Φ N ∆ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 0) := by
  rw [isFolnerSeq_iff_ncard_symmDiff_sub]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  have hc : ∀ N, ((((Φ N : Set G) ∆ ((· - g) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ)) =
      (((Φ N ∆ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ)) := fun N ↦ by
    rw [← Finset.coe_image, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  simp_rw [hc]

/-- Characterization of `AddCommGroup.IsFolnerSeq` via `Finset` symmetric-difference decay under
positive shifts `· + g`. -/
theorem isFolnerSeq_iff_card_symmDiff_add [DecidableEq G] {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((Φ N ∆ (Φ N).image (· + g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 0) := by
  rw [isFolnerSeq_iff_card_symmDiff_sub]
  refine and_congr_right fun _ ↦ ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · refine (h (-g)).congr fun N ↦ ?_
    have himg : (Φ N).image (· - (-g)) = (Φ N).image (· + g) := by ext x; simp [sub_neg_eq_add]
    rw [himg]
  · refine (h (-g)).congr fun N ↦ ?_
    have himg : (Φ N).image (· + (-g)) = (Φ N).image (· - g) := by ext x; simp [sub_eq_add_neg]
    rw [himg]

/-- Characterization of `AddCommGroup.IsFolnerSeq` via `Finset` intersection decay under negative
shifts `· - g`. -/
theorem isFolnerSeq_iff_card_inter_sub [DecidableEq G] {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((Φ N ∩ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 1) := by
  rw [isFolnerSeq_iff_card_symmDiff_sub]
  refine and_congr_right fun hne ↦ forall_congr' fun g ↦ ?_
  exact tendsto_symmDiff_zero_iff_tendsto_inter_one fun N ↦
    card_symmDiff_image_div_eq (hne N) (· - g) (fun _ _ h ↦ sub_left_inj.mp h)

/-- Characterization of `AddCommGroup.IsFolnerSeq` via `Finset` intersection decay under positive
shifts `· + g`. -/
theorem isFolnerSeq_iff_card_inter_add [DecidableEq G] {Φ : ℕ → Finset G} :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((Φ N ∩ (Φ N).image (· + g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 1) := by
  rw [isFolnerSeq_iff_card_inter_image]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  have heq : ∀ N, (Φ N).image (· + g) = (Φ N).image (g + ·) := fun N ↦ by
    ext x; simp [add_comm]
  simp_rw [heq]

/-- Upper Banach density $d^*(A) = \sup_\Phi \overline{d}_\Phi(A)$, defined as the supremum of
`AddCommGroup.folnerUpperDensity` over all Følner sequences in $G$. -/
@[expose]
noncomputable def upperBanachDensity (A : Set G) : ℝ :=
  ⨆ Φ : {Φ : ℕ → Finset G // IsFolnerSeq Φ}, folnerUpperDensity Φ.val A

/-- Definitional unfolding of `AddCommGroup.upperBanachDensity`. -/
theorem upperBanachDensity_def (A : Set G) :
    upperBanachDensity A =
      ⨆ Φ : {Φ : ℕ → Finset G // IsFolnerSeq Φ}, folnerUpperDensity Φ.val A :=
  rfl

private lemma bddAbove_folnerUpperDensity (A : Set G) :
    BddAbove
      (Set.range fun Φ : {Φ : ℕ → Finset G // IsFolnerSeq Φ} ↦ folnerUpperDensity Φ.val A) :=
  ⟨1, by rintro _ ⟨Φ, rfl⟩; exact folnerUpperDensity_le_one _ _⟩

/-- Upper Banach density is nonnegative. -/
theorem upperBanachDensity_nonneg (A : Set G) : 0 ≤ upperBanachDensity A :=
  Real.iSup_nonneg fun _ ↦ folnerUpperDensity_nonneg _ _

/-- Upper density along any Følner sequence is bounded above by
`AddCommGroup.upperBanachDensity`. -/
theorem folnerUpperDensity_le_upperBanachDensity {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (A : Set G) : folnerUpperDensity Φ A ≤ upperBanachDensity A :=
  le_ciSup (bddAbove_folnerUpperDensity A) ⟨Φ, hΦ⟩

/-- Bound `AddCommGroup.upperBanachDensity` from a uniform nonnegative bound across all Følner
sequences. -/
theorem upperBanachDensity_le_of_forall {A : Set G} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Φ, IsFolnerSeq Φ → folnerUpperDensity Φ A ≤ c) : upperBanachDensity A ≤ c := by
  by_cases hne : Nonempty {Φ : ℕ → Finset G // IsFolnerSeq Φ}
  · exact ciSup_le fun Φ ↦ h Φ.val Φ.property
  · rw [not_nonempty_iff] at hne; simp only [upperBanachDensity, Real.iSup_of_isEmpty]; exact hc

/-- Upper-bound characterization of `AddCommGroup.upperBanachDensity` for nonnegative
thresholds. -/
theorem upperBanachDensity_le_iff {A : Set G} {c : ℝ} (hc : 0 ≤ c) :
    upperBanachDensity A ≤ c ↔ ∀ Φ, IsFolnerSeq Φ → folnerUpperDensity Φ A ≤ c :=
  ⟨fun h _ hΦ ↦ (folnerUpperDensity_le_upperBanachDensity hΦ A).trans h,
    upperBanachDensity_le_of_forall hc⟩

/-- Upper Banach density is at most $1$. -/
theorem upperBanachDensity_le_one (A : Set G) : upperBanachDensity A ≤ 1 :=
  upperBanachDensity_le_of_forall zero_le_one fun _ _ ↦ folnerUpperDensity_le_one _ _

/-- Upper Banach density is strictly positive if and only if some Følner sequence witnesses strictly
positive upper density. -/
theorem upperBanachDensity_pos_iff (A : Set G) :
    0 < upperBanachDensity A ↔ ∃ Φ, IsFolnerSeq Φ ∧ 0 < folnerUpperDensity Φ A := by
  constructor
  · intro h
    by_cases hne : Nonempty {Φ : ℕ → Finset G // IsFolnerSeq Φ}
    · obtain ⟨Φ, hΦ⟩ := (lt_ciSup_iff (bddAbove_folnerUpperDensity A)).mp h
      exact ⟨Φ.val, Φ.property, hΦ⟩
    · rw [not_nonempty_iff] at hne; simp [upperBanachDensity] at h
  · rintro ⟨Φ, hΦ, h⟩; exact h.trans_le (folnerUpperDensity_le_upperBanachDensity hΦ A)

/-- Monotonicity of `AddCommGroup.upperBanachDensity` under set inclusion. -/
theorem upperBanachDensity_mono {A B : Set G} (h : A ⊆ B) :
    upperBanachDensity A ≤ upperBanachDensity B :=
  upperBanachDensity_le_of_forall (upperBanachDensity_nonneg B) fun Φ hΦ ↦
    (folnerUpperDensity_mono Φ h).trans (folnerUpperDensity_le_upperBanachDensity hΦ B)

/-- Binary subadditivity of `AddCommGroup.upperBanachDensity`. -/
theorem upperBanachDensity_union_le (A B : Set G) :
    upperBanachDensity (A ∪ B) ≤ upperBanachDensity A + upperBanachDensity B :=
  upperBanachDensity_le_of_forall
    (add_nonneg (upperBanachDensity_nonneg A) (upperBanachDensity_nonneg B)) fun Φ hΦ ↦
      (folnerUpperDensity_union_le Φ A B).trans
        (add_le_add (folnerUpperDensity_le_upperBanachDensity hΦ A)
          (folnerUpperDensity_le_upperBanachDensity hΦ B))

/-- Finite subadditivity of `AddCommGroup.upperBanachDensity` over indexed unions. -/
theorem upperBanachDensity_biUnion_le {ι : Type*} (s : Finset ι) (X : ι → Set G) :
    upperBanachDensity (⋃ i ∈ s, X i) ≤ ∑ i ∈ s, upperBanachDensity (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    exact upperBanachDensity_le_of_forall le_rfl fun Φ _ ↦ by simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.set_biUnion_insert]
    exact (upperBanachDensity_union_le _ _).trans (add_le_add le_rfl ih)

/-- The empty set has upper Banach density $0$. -/
@[simp]
theorem upperBanachDensity_empty : upperBanachDensity (∅ : Set G) = 0 :=
  le_antisymm (upperBanachDensity_le_of_forall le_rfl fun _ _ ↦ by simp)
    (upperBanachDensity_nonneg _)

/-- Every set with strictly positive upper Banach density is nonempty. -/
theorem nonempty_of_upperBanachDensity_pos {A : Set G} (hA : 0 < upperBanachDensity A) :
    A.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rw [h, upperBanachDensity_empty] at hA
  exact lt_irrefl 0 hA

/-! ### Subsequences, sequence translations, cardinality growth, and translation invariance -/

/-- Reindexing a discrete Følner sequence by any map tending to infinity preserves
`AddCommGroup.IsFolnerSeq`. -/
theorem IsFolnerSeq.comp_tendsto {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsFolnerSeq (Φ ∘ φ) :=
  ⟨fun N ↦ hΦ.1 (φ N), fun g ↦ (hΦ.2 g).comp hφ⟩

/-- Any strictly increasing subsequence of a Følner sequence is a Følner sequence. -/
theorem IsFolnerSeq.comp {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsFolnerSeq (Φ ∘ φ) :=
  hΦ.comp_tendsto hφ.tendsto_atTop

/-- Translating each term $\Phi_N$ on the right by an arbitrary group element $\tau_N$ via
`Equiv.addRight` preserves the Følner property without requiring `DecidableEq G`. -/
theorem IsFolnerSeq.map_addRight {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (τ : ℕ → G) :
    IsFolnerSeq (fun N ↦ (Φ N).map (Equiv.addRight (τ N)).toEmbedding) := by
  refine ⟨fun N ↦ (hΦ.1 N).map, fun g ↦ (hΦ.2 g).congr fun N ↦ ?_⟩
  rw [Finset.card_map]; congr 2
  have hset :
      (((Φ N).map (Equiv.addRight (τ N)).toEmbedding : Finset G) : Set G) ∩
          ((g + ·) '' (((Φ N).map (Equiv.addRight (τ N)).toEmbedding : Finset G) : Set G)) =
        (· + τ N) '' ((Φ N : Set G) ∩ ((g + ·) '' (Φ N : Set G))) := by
    ext x
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Equiv.coe_addRight, Set.mem_inter_iff,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨_, ⟨b, hb, rfl⟩, hgb⟩⟩
      exact ⟨a, ⟨ha, ⟨b, hb, add_left_injective (τ N) (by simpa [add_assoc] using hgb)⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, ⟨b, hb, rfl⟩⟩, rfl⟩
      exact ⟨⟨g + b, ha, rfl⟩, ⟨b + τ N, ⟨b, hb, rfl⟩, by abel⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (add_left_injective (τ N))]

/-- Translating each term $\Phi_N$ on the left by $\tau_N$ via `Equiv.addLeft` preserves the
Følner property without requiring `DecidableEq G`. -/
theorem IsFolnerSeq.map_addLeft {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (τ : ℕ → G) :
    IsFolnerSeq (fun N ↦ (Φ N).map (Equiv.addLeft (τ N)).toEmbedding) := by
  have heq : (fun N ↦ (Φ N).map (Equiv.addLeft (τ N)).toEmbedding) =
      fun N ↦ (Φ N).map (Equiv.addRight (τ N)).toEmbedding := by funext N; ext x; simp [add_comm]
  rw [heq]; exact hΦ.map_addRight τ

/-- Translating each term $\Phi_N$ on the left via `Finset.image (τ N + ·)` preserves the Følner
property. -/
theorem IsFolnerSeq.image_add_left [DecidableEq G] {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (τ : ℕ → G) : IsFolnerSeq (fun N ↦ (Φ N).image (τ N + ·)) := by
  have heq : (fun N ↦ (Φ N).image (τ N + ·)) =
      fun N ↦ (Φ N).map (Equiv.addLeft (τ N)).toEmbedding := by funext N; ext x; simp
  rw [heq]; exact hΦ.map_addLeft τ

/-- Translating each term $\Phi_N$ on the right via `Finset.image (· + τ N)` preserves the Følner
property. -/
theorem IsFolnerSeq.image_add_right [DecidableEq G] {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (τ : ℕ → G) : IsFolnerSeq (fun N ↦ (Φ N).image (· + τ N)) := by
  have heq : (fun N ↦ (Φ N).image (· + τ N)) =
      fun N ↦ (Φ N).map (Equiv.addRight (τ N)).toEmbedding := by funext N; ext x; simp
  rw [heq]; exact hΦ.map_addRight τ

/-- Relative density in a right-translated finset $F + t$ equals relative density of $A - t$ in
$F$. -/
theorem folnerRelDensity_map_addRight (F : Finset G) (t : G) (A : Set G) :
    folnerRelDensity (F.map (Equiv.addRight t).toEmbedding) A =
      folnerRelDensity F ((· - t) '' A) := by
  rw [folnerRelDensity_def, folnerRelDensity_def, Finset.card_map]; congr 2
  have hset : A ∩ ((F.map (Equiv.addRight t).toEmbedding : Finset G) : Set G) =
      (· + t) '' (((· - t) '' A) ∩ (F : Set G)) := by
    ext x
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Equiv.coe_addRight, Set.mem_inter_iff,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hxA, y, hyF, rfl⟩; exact ⟨y, ⟨⟨y + t, hxA, by abel⟩, hyF⟩, rfl⟩
    · rintro ⟨y, ⟨⟨z, hzA, hzy⟩, hyF⟩, rfl⟩
      exact ⟨by convert hzA using 1; rw [← hzy]; abel, y, hyF, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ (add_left_injective t)]

/-- Relative density in a left-translated finset $t + F$ equals relative density of $-t + A$ in
$F$. -/
theorem folnerRelDensity_map_addLeft (F : Finset G) (t : G) (A : Set G) :
    folnerRelDensity (F.map (Equiv.addLeft t).toEmbedding) A =
      folnerRelDensity F (((-t) + ·) '' A) := by
  have hmap : F.map (Equiv.addLeft t).toEmbedding = F.map (Equiv.addRight t).toEmbedding := by
    ext x; simp [add_comm]
  have hset : ((· - t) '' A) = ((-t) + ·) '' A := by ext x; simp [sub_eq_neg_add]
  rw [hmap, folnerRelDensity_map_addRight, hset]

private lemma sub_singleton_eq_neg_vadd (A : Set G) (g : G) : A - ({g} : Set G) = (-g) +ᵥ A := by
  ext x
  simp only [Set.mem_sub, Set.mem_singleton_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_neg]
  exact ⟨fun ⟨y, hy, _, rfl, h⟩ ↦ by convert hy using 1; rw [← h]; abel,
    fun hx ↦ ⟨g + x, hx, g, rfl, add_sub_cancel_left g x⟩⟩

/-- Relative density of a difference-shifted set $A - \{g\}$ equals relative density of $A$ in the
shifted window $g + F$. -/
theorem folnerRelDensity_sub_singleton (F : Finset G) (g : G) (A : Set G) :
    folnerRelDensity F (A - {g}) =
      folnerRelDensity (F.map (Equiv.addLeft g).toEmbedding) A := by
  rw [sub_singleton_eq_neg_vadd, folnerRelDensity_vadd, neg_neg]

/-- Transport of a discrete Følner sequence along an additive group isomorphism `e : G ≃+ H`. -/
theorem IsFolnerSeq.map_addEquiv {H : Type*} [AddCommGroup H] {Φ : ℕ → Finset G}
    (hΦ : IsFolnerSeq Φ) (e : G ≃+ H) :
    IsFolnerSeq (fun N ↦ (Φ N).map e.toEquiv.toEmbedding) := by
  refine isFolnerSeq_iff.mpr ⟨fun N ↦ (hΦ.nonempty N).map, fun g' ↦ ?_⟩
  refine (hΦ.tendsto_inter_div (e.symm g')).congr fun N ↦ ?_
  rw [Finset.card_map]
  have hcoe : (((Φ N).map e.toEquiv.toEmbedding : Finset H) : Set H) = e '' (Φ N : Set G) := by
    ext y; simp
  have himg : (g' + ·) '' (e '' (Φ N : Set G)) = e '' ((e.symm g' + ·) '' (Φ N : Set G)) := by
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e.symm g' + x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
  rw [hcoe, himg, ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective]

/-- Invariance of `AddCommGroup.IsFolnerSeq` under an additive group isomorphism `e : G ≃+ H`. -/
theorem isFolnerSeq_map_addEquiv_iff {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {Φ : ℕ → Finset G} :
    IsFolnerSeq (fun N ↦ (Φ N).map e.toEquiv.toEmbedding) ↔ IsFolnerSeq Φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_addEquiv e⟩
  have hinv := h.map_addEquiv e.symm
  have heq : (fun N ↦ ((Φ N).map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding) = Φ := by
    funext N; ext x; simp
  rwa [heq] at hinv

/-- In an infinite abelian group, the cardinalities $|\Phi_N|$ of any Følner sequence tend to
$\infty$. -/
theorem IsFolnerSeq.tendsto_card_atTop [Infinite G] {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) :
    Tendsto (fun N ↦ (Φ N).card) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq G (b + 1)
  have hsum : Tendsto (fun N ↦ ∑ g ∈ S,
      (((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 (b + 1 : ℝ)) := by
    have h1 : ∀ g ∈ S, Tendsto
        (fun N ↦ ((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) / ((Φ N).card : ℝ)) atTop (𝓝 1) :=
      fun g _ ↦ (isFolnerSeq_iff_card_inter_image.mp hΦ).2 g
    simpa [hScard] using tendsto_finsetSum S h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hsum.eventually (lt_mem_nhds (show (b : ℝ) < (b + 1 : ℝ) by linarith)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hsq : ∑ g ∈ S, (Φ N ∩ (Φ N).image (g + ·)).card ≤ (Φ N).card * (Φ N).card := by
    rw [← Finset.card_sigma, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.2, p.2 - p.1)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_inter, Finset.mem_image] at hp
      rcases hp with ⟨_, hp1, y, hy, hyx⟩
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp1, ?_⟩)
      simpa [← hyx] using hy
    · intro ⟨g₁, x₁⟩ _ ⟨g₂, x₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hsub⟩
      have hg : g₁ = g₂ := by simpa [sub_sub_cancel] using congrArg (fun z ↦ x₁ - z) hsub
      subst hg; rfl
  have hpos : (0 : ℝ) < (Φ N).card := by exact_mod_cast (hΦ.1 N).card_pos
  have hle : ∑ g ∈ S, (((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) / ((Φ N).card : ℝ)) ≤
      ((Φ N).card : ℝ) := by rw [← Finset.sum_div, div_le_iff₀ hpos]; exact_mod_cast hsq
  exact le_of_lt (Nat.cast_lt.mp ((hN₀ N hN).trans_le hle))

/-- Quantitative bound on the change in relative density under left translation by $g$:
$|d_F(g + A) - d_F(A)| \le 1 - |F \cap (-g + F)| / |F|$. -/
theorem abs_folnerRelDensity_image_add_left_sub_le {F : Finset G} (hF : F.Nonempty) (A : Set G)
    (g : G) :
    |folnerRelDensity F ((g + ·) '' A) - folnerRelDensity F A| ≤
      1 - (((F : Set G) ∩ (((-g) + ·) '' (F : Set G))).ncard : ℝ) / (F.card : ℝ) := by
  classical
  rw [folnerRelDensity_eq_card_filter_div, folnerRelDensity_eq_card_filter_div,
    ncard_inter_image_add_eq_card]
  set Ψ := F.image ((-g) + ·)
  have hΨ : Ψ.card = F.card := Finset.card_image_of_injective _ (add_right_injective _)
  have hshift : (F.filter (· ∈ (g + ·) '' A)).card = (Ψ.filter (· ∈ A)).card := by
    refine Finset.card_bij (fun x _ ↦ -g + x) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Set.mem_image] at hx
      rcases hx with ⟨hxF, a, haA, rfl⟩
      simp only [Ψ, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨g + a, hxF, rfl⟩, by simpa using haA⟩
    · intro y hy
      simp only [Ψ, Finset.mem_filter, Finset.mem_image] at hy
      rcases hy with ⟨⟨x, hxF, rfl⟩, hyA⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hxF, -g + x, hyA, add_neg_cancel_left g x⟩, rfl⟩
  have hpos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hint : (F ∩ Ψ).card ≤ F.card := Finset.card_le_card Finset.inter_subset_left
  have a1 := card_filter_le_add_sub (P := Ψ) (Q := F) A
  have a2 := card_filter_le_add_sub (P := F) (Q := Ψ) A
  rw [hΨ, Finset.inter_comm] at a1
  have b1 : ((Ψ.filter (· ∈ A)).card : ℝ) ≤
      (F.filter (· ∈ A)).card + (F.card - (F ∩ Ψ).card : ℝ) := by
    have := Nat.cast_le (α := ℝ) |>.mpr a1; push_cast [Nat.cast_sub hint] at this; linarith
  have b2 : ((F.filter (· ∈ A)).card : ℝ) ≤
      (Ψ.filter (· ∈ A)).card + (F.card - (F ∩ Ψ).card : ℝ) := by
    have := Nat.cast_le (α := ℝ) |>.mpr a2; push_cast [Nat.cast_sub hint] at this; linarith
  rw [hshift, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, sub_mul, one_mul,
    div_mul_cancel₀ _ hpos.ne', abs_le]
  constructor <;> linarith

/-- Along a Følner sequence $\Phi$, the difference $d_{\Phi_N}(g + A) - d_{\Phi_N}(A)$ tends to
$0$. -/
theorem IsFolnerSeq.tendsto_folnerRelDensity_image_add_left_sub {Φ : ℕ → Finset G}
    (hΦ : IsFolnerSeq Φ) (A : Set G) (g : G) :
    Tendsto (fun N ↦ folnerRelDensity (Φ N) ((g + ·) '' A) - folnerRelDensity (Φ N) A)
      atTop (𝓝 0) := by
  have h0 : Tendsto
      (fun N ↦ 1 - (((Φ N : Set G) ∩ (((-g) + ·) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ))
      atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hΦ.2 (-g))
  refine squeeze_zero_norm (fun N ↦ ?_) h0
  rw [Real.norm_eq_abs]; exact abs_folnerRelDensity_image_add_left_sub_le (hΦ.1 N) A g

/-- Left-translation invariance of `AddCommGroup.folnerUpperDensity` along any Følner sequence. -/
theorem IsFolnerSeq.folnerUpperDensity_image_add_left {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (g : G) (A : Set G) : folnerUpperDensity Φ ((g + ·) '' A) = folnerUpperDensity Φ A := by
  have hle : ∀ (x : G) (B : Set G),
      folnerUpperDensity Φ ((x + ·) '' B) ≤ folnerUpperDensity Φ B := fun x B ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ folnerUpperDensity_le_of_eventually ?_
    have h1 := (hΦ.tendsto_folnerRelDensity_image_add_left_sub B x).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    have h2 := eventually_folnerRelDensity_lt Φ B
      (show folnerUpperDensity Φ B < folnerUpperDensity Φ B + ε / 2 by linarith)
    filter_upwards [h1, h2] with N hN1 hN2; linarith
  refine le_antisymm (hle g A) ?_
  have hinv : ((-g) + ·) '' ((g + ·) '' A) = A := by
    ext x; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
      fun hx ↦ ⟨g + x, ⟨x, hx, rfl⟩, by abel⟩⟩
  have hrev := hle (-g) ((g + ·) '' A)
  rwa [hinv] at hrev

/-- Right-subtraction invariance of `AddCommGroup.folnerUpperDensity` along any Følner sequence. -/
theorem IsFolnerSeq.folnerUpperDensity_image_sub_right {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (g : G) (A : Set G) : folnerUpperDensity Φ ((· - g) '' A) = folnerUpperDensity Φ A := by
  have heq : ((· - g) '' A) = ((-g) + ·) '' A := by ext x; simp [sub_eq_neg_add]
  rw [heq, hΦ.folnerUpperDensity_image_add_left]

/-- Pointwise left-translation invariance of `AddCommGroup.folnerUpperDensity` along any Følner
sequence. -/
theorem IsFolnerSeq.folnerUpperDensity_vadd {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (g : G) (A : Set G) : folnerUpperDensity Φ (g +ᵥ A) = folnerUpperDensity Φ A := by
  have heq : g +ᵥ A = (g + ·) '' A := by
    ext x; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
  rw [heq, hΦ.folnerUpperDensity_image_add_left]

/-- Difference-shift invariance of `AddCommGroup.folnerUpperDensity` along any Følner sequence. -/
theorem IsFolnerSeq.folnerUpperDensity_sub_singleton {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ)
    (g : G) (A : Set G) : folnerUpperDensity Φ (A - {g}) = folnerUpperDensity Φ A := by
  rw [sub_singleton_eq_neg_vadd, hΦ.folnerUpperDensity_vadd]

/-- Left-translation invariance of `AddCommGroup.upperBanachDensity`. -/
theorem upperBanachDensity_image_add_left (g : G) (A : Set G) :
    upperBanachDensity ((g + ·) '' A) = upperBanachDensity A :=
  iSup_congr fun Φ ↦ Φ.property.folnerUpperDensity_image_add_left g A

/-- Right-translation invariance of `AddCommGroup.upperBanachDensity`. -/
theorem upperBanachDensity_image_add_right (g : G) (A : Set G) :
    upperBanachDensity ((· + g) '' A) = upperBanachDensity A := by
  have heq : ((· + g) '' A) = (g + ·) '' A := by ext x; simp [add_comm]
  rw [heq, upperBanachDensity_image_add_left]

/-- Right-subtraction invariance of `AddCommGroup.upperBanachDensity`. -/
theorem upperBanachDensity_image_sub_right (g : G) (A : Set G) :
    upperBanachDensity ((· - g) '' A) = upperBanachDensity A := by
  have heq : ((· - g) '' A) = ((-g) + ·) '' A := by ext x; simp [sub_eq_neg_add]
  rw [heq, upperBanachDensity_image_add_left]

/-- Pointwise left-translation invariance of `AddCommGroup.upperBanachDensity`. -/
@[simp]
theorem upperBanachDensity_vadd (g : G) (A : Set G) :
    upperBanachDensity (g +ᵥ A) = upperBanachDensity A := by
  have heq : g +ᵥ A = (g + ·) '' A := by
    ext x; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
  rw [heq, upperBanachDensity_image_add_left]

/-- Difference-shift invariance of `AddCommGroup.upperBanachDensity`. -/
theorem upperBanachDensity_sub_singleton (g : G) (A : Set G) :
    upperBanachDensity (A - {g}) = upperBanachDensity A := by
  rw [sub_singleton_eq_neg_vadd, upperBanachDensity_vadd]

private lemma upperBanachDensity_le_map_addEquiv {H : Type*} [AddCommGroup H]
    (e : G ≃+ H) (A : Set G) :
    upperBanachDensity A ≤ upperBanachDensity (e '' A) := by
  refine (upperBanachDensity_le_iff (upperBanachDensity_nonneg _)).mpr fun Φ hΦ ↦ ?_
  rw [← folnerUpperDensity_map_addEquiv e Φ A]
  exact folnerUpperDensity_le_upperBanachDensity (hΦ.map_addEquiv e) (e '' A)

/-- Upper Banach density is invariant under image by an additive group isomorphism. -/
theorem upperBanachDensity_map_addEquiv {H : Type*} [AddCommGroup H]
    (e : G ≃+ H) (A : Set G) :
    upperBanachDensity (e '' A) = upperBanachDensity A := by
  refine le_antisymm ?_ (upperBanachDensity_le_map_addEquiv e A)
  have hback := upperBanachDensity_le_map_addEquiv e.symm (e '' A)
  rwa [← Set.image_comp, e.symm_comp_self, Set.image_id] at hback

/-- Upper Banach density is invariant under preimage by an additive group isomorphism. -/
theorem upperBanachDensity_preimage_addEquiv {H : Type*} [AddCommGroup H]
    (e : G ≃+ H) (A' : Set H) :
    upperBanachDensity (e ⁻¹' A') = upperBanachDensity A' := by
  rw [← upperBanachDensity_map_addEquiv e (e ⁻¹' A'), Set.image_preimage_eq A' e.surjective]

/-! ### Existence of Følner sequences in countable abelian groups -/

private def folnerBox [DecidableEq G] (s : ℕ → G) (n M : ℕ) : Finset G :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (M + 1)).image
    fun a ↦ ∑ i : Fin n, a i • s (i : ℕ)

private lemma folnerBox_nonempty [DecidableEq G] (s : ℕ → G) (n M : ℕ) :
    (folnerBox s n M).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨fun _ ↦ 0, by simp, by simp⟩⟩

private lemma folnerBox_card_le [DecidableEq G] (s : ℕ → G) (n M : ℕ) :
    (folnerBox s n M).card ≤ (M + 1) ^ n := Finset.card_image_le.trans (by simp)

private lemma folnerBox_mono [DecidableEq G] (s : ℕ → G) (n M : ℕ) :
    folnerBox s n M ⊆ folnerBox s n (M + 1) := by
  intro x hx
  simp only [folnerBox, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a, fun i ↦ by have := ha i; omega, rfl⟩

private lemma folnerBox_add_subset [DecidableEq G] (s : ℕ → G) (n M : ℕ) (j : Fin n) :
    (folnerBox s n M).image (s j + ·) ⊆ folnerBox s n (M + 1) := by
  intro x hx
  simp only [folnerBox, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hx
  refine ⟨a + Pi.single j 1, fun i ↦ ?_, ?_⟩
  · have := ha i; simp only [Pi.add_apply]
    by_cases hij : i = j
    · subst hij; simp; omega
    · rw [Pi.single_eq_of_ne hij]; omega
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [add_comm]; congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [Pi.single_eq_of_ne hij, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma exists_folnerBox_good [DecidableEq G] (s : ℕ → G) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, ((folnerBox s n (M + 1)).card : ℝ) ≤ (1 + δ) * (folnerBox s n M).card := by
  by_contra hcon; push Not at hcon
  have hgrow : ∀ M, (1 + δ) ^ M ≤ ((folnerBox s n M).card : ℝ) := fun M ↦ by
    induction M with
    | zero => simp only [pow_zero, Nat.one_le_cast]; exact (folnerBox_nonempty s n 0).card_pos
    | succ M ih => rw [pow_succ]; have := hcon M; nlinarith
  have hbound : ∀ M : ℕ, (1 + δ) ^ M ≤ ((M : ℝ) + 1) ^ n := fun M ↦
    (hgrow M).trans (by exact_mod_cast folnerBox_card_le s n M)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt n (show 1 < 1 + δ by linarith)).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ :=
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (1 + δ) by positivity))).exists
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hM
  have hpos : (0 : ℝ) < (1 + δ) ^ (M + 1) := by positivity
  rw [div_lt_iff₀ hpos, pow_succ, one_div, ← mul_assoc, mul_comm _ ((1 + δ) ^ M), mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one] at hM
  linarith [hbound M]

private lemma folnerBox_inter_bound [DecidableEq G] (s : ℕ → G) (n M : ℕ) {δ : ℝ}
    (hM : ((folnerBox s n (M + 1)).card : ℝ) ≤ (1 + δ) * (folnerBox s n M).card) (j : Fin n) :
    (1 - δ) * (folnerBox s n M).card ≤
      (folnerBox s n M ∩ (folnerBox s n M).image (s j + ·)).card := by
  set B := folnerBox s n M
  have hinj : (B.image (s j + ·)).card = B.card :=
    Finset.card_image_of_injective _ (add_right_injective _)
  have hU : (B ∪ B.image (s j + ·)).card ≤ (folnerBox s n (M + 1)).card :=
    Finset.card_le_card (Finset.union_subset (folnerBox_mono s n M) (folnerBox_add_subset s n M j))
  have h1 := Finset.card_union_add_card_inter B (B.image (s j + ·))
  rw [hinj] at h1
  have h2 : ((B ∪ B.image (s j + ·)).card : ℝ) + (B ∩ B.image (s j + ·)).card =
      B.card + B.card := by exact_mod_cast h1
  have h3 : ((B ∪ B.image (s j + ·)).card : ℝ) ≤ (folnerBox s n (M + 1)).card := by
    exact_mod_cast hU
  linarith

variable (G) in
/-- Every countable additive commutative group admits a discrete Følner sequence. -/
theorem exists_isFolnerSeq [Countable G] : ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have hM : ∀ N : ℕ, ∃ M,
      ((folnerBox e N (M + 1)).card : ℝ) ≤ (1 + 1 / ((N : ℝ) + 1)) * (folnerBox e N M).card :=
    fun N ↦ exists_folnerBox_good e N (by positivity)
  choose M hM using hM
  refine ⟨fun N ↦ folnerBox e N (M N), ?_⟩
  rw [isFolnerSeq_iff_card_inter_image]
  refine ⟨fun N ↦ folnerBox_nonempty _ _ _, fun g ↦ ?_⟩
  obtain ⟨j, rfl⟩ := he g
  have hlow : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop j] with N hN
    have hpos : (0 : ℝ) < (folnerBox e N (M N)).card := by
      exact_mod_cast (folnerBox_nonempty _ _ _).card_pos
    rw [le_div_iff₀ hpos]; exact folnerBox_inter_bound e N (M N) (hM N) ⟨j, hN⟩
  · refine Eventually.of_forall fun N ↦ ?_
    have hpos : (0 : ℝ) < (folnerBox e N (M N)).card := by
      exact_mod_cast (folnerBox_nonempty _ _ _).card_pos
    rw [div_le_one hpos]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left

/-- In a countable additive commutative group, `Set.univ` has upper Banach density $1$. -/
theorem upperBanachDensity_univ [Countable G] : upperBanachDensity (Set.univ : Set G) = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_isFolnerSeq G
  refine le_antisymm (upperBanachDensity_le_one _) ?_
  rw [← folnerUpperDensity_univ hΦ.1]
  exact folnerUpperDensity_le_upperBanachDensity hΦ _

/-! ### Finite-index cosets and convergent subsequence extraction -/

/-- Along any Følner sequence $\Phi$, the relative density of any coset $r + H$ of a finite-index
subgroup $H \le G$ converges to $1 / [G : H]$. -/
theorem IsFolnerSeq.tendsto_folnerRelDensity_coset (H : AddSubgroup G) [H.FiniteIndex]
    {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (r : G) :
    Tendsto (fun N ↦ folnerRelDensity (Φ N) ((r + ·) '' (H : Set G))) atTop
      (𝓝 (1 / (H.index : ℝ))) := by
  classical
  let instFQ : Fintype (G ⧸ H) := Fintype.ofFinite _
  set Q := G ⧸ H
  let fib : Q → Set G := fun q ↦ {g : G | (g : Q) = q}
  have hcoset : ((r + ·) '' (H : Set G)) = fib (r : Q) := by
    ext g; simp only [fib, Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
    rw [QuotientAddGroup.eq, neg_add_eq_sub]
    exact ⟨by rintro ⟨h, hhH, rfl⟩; simpa using H.neg_mem hhH,
      fun hmem ↦ ⟨g - r, by simpa using H.neg_mem hmem, by abel⟩⟩
  rw [hcoset]
  have hx : ∀ q : Q, ∃ x : G, fib q = (x + ·) '' fib (r : Q) := fun q ↦ by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (q - (r : Q))
    refine ⟨x, ?_⟩; ext g; simp only [fib, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hg ↦ ⟨g - x, by rw [QuotientAddGroup.mk_sub, hg, hx]; abel, by abel⟩,
      by rintro ⟨y, hy, rfl⟩; rw [QuotientAddGroup.mk_add, hx, hy]; abel⟩
  choose x hx using hx
  have hsum : ∀ N, ∑ q : Q, folnerRelDensity (Φ N) (fib q) = 1 := fun N ↦ by
    have hpos : (0 : ℝ) < (Φ N).card := by exact_mod_cast (hΦ.1 N).card_pos
    simp_rw [folnerRelDensity_eq_card_filter_div]
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun g : G ↦ (g : Q)) (s := Φ N)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [hpart]; push_cast
    refine Finset.sum_congr rfl fun q _ ↦
      congrArg (fun s : Finset G ↦ ((s.card : ℕ) : ℝ)) (Finset.ext fun g ↦ ?_)
    simp [fib]
  have hdiff : ∀ q : Q,
      Tendsto (fun N ↦ folnerRelDensity (Φ N) (fib q) - folnerRelDensity (Φ N) (fib (r : Q)))
        atTop (𝓝 0) := fun q ↦ by
    rw [hx q]; exact hΦ.tendsto_folnerRelDensity_image_add_left_sub _ (x q)
  have hℓ : (Fintype.card Q : ℝ) = H.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hℓpos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have key : ∀ N, folnerRelDensity (Φ N) (fib (r : Q)) =
      (1 - ∑ q : Q, (folnerRelDensity (Φ N) (fib q) - folnerRelDensity (Φ N) (fib (r : Q)))) /
        Fintype.card Q := fun N ↦ by
    rw [Finset.sum_sub_distrib, hsum N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  rw [← hℓ]
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_finsetSum (Finset.univ : Finset Q) fun q _ ↦ hdiff q)).div_const (Fintype.card Q : ℝ)
  rw [Finset.sum_const_zero, sub_zero] at hlim
  exact hlim.congr fun N ↦ (key N).symm

/-- In a countable additive commutative group, every coset $r + H$ of a finite-index subgroup
$H \le G$ has upper Banach density $1 / [G : H]$. -/
theorem upperBanachDensity_coset [Countable G] (H : AddSubgroup G) [H.FiniteIndex] (r : G) :
    upperBanachDensity ((r + ·) '' (H : Set G)) = 1 / (H.index : ℝ) := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isFolnerSeq G
  have hne : Nonempty {Φ : ℕ → Finset G // IsFolnerSeq Φ} := ⟨⟨Φ₀, hΦ₀⟩⟩
  rw [upperBanachDensity_def]
  have hconst : ∀ Φ : {Φ : ℕ → Finset G // IsFolnerSeq Φ},
      folnerUpperDensity Φ.val ((r + ·) '' (H : Set G)) = 1 / (H.index : ℝ) :=
    fun Φ ↦ folnerUpperDensity_eq_of_tendsto (Φ.property.tendsto_folnerRelDensity_coset H r)
  simp_rw [hconst, ciSup_const]

/-- If $A \subseteq G$ has strictly positive upper Banach density, there exist a Følner sequence
$\Phi$ and $c > 0$ along which the relative densities $d_{\Phi_N}(A)$ converge to $c$. -/
theorem exists_isFolnerSeq_tendsto_folnerRelDensity {A : Set G}
    (hA : 0 < upperBanachDensity A) :
    ∃ (Φ : ℕ → Finset G) (c : ℝ),
      IsFolnerSeq Φ ∧ 0 < c ∧
        Tendsto (fun N ↦ folnerRelDensity (Φ N) A) atTop (𝓝 c) := by
  obtain ⟨Φ₀, hΦ₀, hpos⟩ := (upperBanachDensity_pos_iff A).mp hA
  set δ := folnerUpperDensity Φ₀ A / 2
  have hδpos : 0 < δ := half_pos hpos
  have hfreq : ∃ᶠ N in atTop, δ < folnerRelDensity (Φ₀ N) A :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_folnerRelDensity Φ₀ A) (half_lt_self hpos)
  have hmem : ∃ᶠ N in atTop, folnerRelDensity (Φ₀ N) A ∈ Set.Icc δ 1 :=
    hfreq.mono fun N hN ↦ ⟨hN.le, folnerRelDensity_le_one _ _⟩
  obtain ⟨c, hc, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hmem
  exact ⟨Φ₀ ∘ φ, c, hΦ₀.comp hφ, hδpos.trans_le hc.1, hlim⟩

end FolnerAndBanach

end AddCommGroup
