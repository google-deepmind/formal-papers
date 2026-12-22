module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Quotient Completeness and Saturation of Ideals on Power Sets

This module formalizes Kanamori's theorem relating completeness of the quotient Boolean algebra
$\mathcal{P}(\alpha)/I$ to the saturation of an ideal $I$ on $\mathcal{P}(\alpha)$
(Kanamori, *The Higher Infinite*, 2nd ed., Chapter 3, §17):

1. **Quotient order, least upper bounds, antichains, and saturation**: for an order ideal
   `I : Order.Ideal (Set α)`, we define the quotient preorder `Order.Ideal.QuotientLe`
   ($s \le_I t \iff s \setminus t \in I$), quotient least upper bounds `Order.Ideal.IsQuotientLub`,
   quotient completeness `Order.Ideal.IsQuotientComplete`, antichains modulo $I$
   (`Order.Ideal.IsModAntichain`), and $\lambda$-saturation (`Order.Ideal.IsSaturated`).
2. **Separation of distinct subfamilies**: if $\mathcal{A}$ is an antichain modulo $I$ and
   $X, Y \subseteq \mathcal{A}$ have quotient least upper bounds $b_X, b_Y$, then any
   $a \in X \setminus Y$ witnesses $b_X \setminus b_Y \notin I$
   (`Order.Ideal.IsQuotientLub.sdiff_notMem_of_mem_sdiff`) and hence $b_X \ne b_Y$.
3. **Kanamori's saturation bounds**: whenever $\mathcal{P}(\alpha)/I$ is complete, every antichain
   $\mathcal{A}$ modulo $I$ satisfies $2^{\#\mathcal{A}} \le 2^{\#\alpha}$
   (`Order.Ideal.IsQuotientComplete.two_pow_mk_le_of_isModAntichain`). Consequently:
   - if $I$ is not $\lambda$-saturated, then $2^\lambda \le 2^{\#\alpha}$
     (`Order.Ideal.IsQuotientComplete.two_pow_le_of_not_isSaturated`);
   - $I$ is unconditionally $2^{\#\alpha}$-saturated
     (`Order.Ideal.IsQuotientComplete.isSaturated_two_pow`);
   - if $2^{\#\alpha} < 2^{(\#\alpha)^+}$, then $I$ is $(\#\alpha)^+$-saturated
     (`Order.Ideal.IsQuotientComplete.isSaturated_succ_of_two_pow_lt`).
   Specializations to `Set κ.out` for any cardinal $\kappa$ are exported in the `Cardinal`
   namespace (`Cardinal.ideal_saturation_of_isQuotientComplete`).
4. **Canonical positive and negative witnesses**: the trivial ideal `Order.Ideal.principal ∅` is
   quotient-complete and $(\#\alpha)^+$-saturated on every type $\alpha$ (and not
   $\aleph_0$-saturated on any infinite type), while the Fréchet ideal `Order.Ideal.finiteIdeal α`
   of finite subsets fails both quotient completeness and $\aleph_0$-saturation on every infinite
   type.

## Main declarations

- `Order.Ideal.QuotientLe`, `Order.Ideal.IsQuotientLub`, `Order.Ideal.IsQuotientComplete`
- `Order.Ideal.IsModAntichain`, `Order.Ideal.IsSaturated`
- `Order.Ideal.IsQuotientLub.inter_mem_of_notMem`,
  `Order.Ideal.IsQuotientLub.sdiff_notMem_of_mem_sdiff`
- `Order.Ideal.IsQuotientComplete.two_pow_mk_le_of_isModAntichain`,
  `Order.Ideal.IsQuotientComplete.two_pow_le_of_not_isSaturated`,
  `Order.Ideal.IsQuotientComplete.isSaturated_of_two_pow_lt`,
  `Order.Ideal.IsQuotientComplete.isSaturated_two_pow`,
  `Order.Ideal.IsQuotientComplete.isSaturated_succ_of_two_pow_lt`
- `Cardinal.ideal_saturation_of_isQuotientComplete`
- `Order.Ideal.finiteIdeal`, `Order.Ideal.isQuotientComplete_principal_empty`,
  `Order.Ideal.not_isQuotientComplete_finiteIdeal`,
  `Order.Ideal.not_isSaturated_aleph0_finiteIdeal`
-/

@[expose] public section

open Set
open scoped Cardinal

universe u

namespace Order.Ideal

variable {α : Type u}

/-! ### Quotient preorder, least upper bounds, antichains, and saturation -/

section Definitions

/-- The quotient preorder $s \le_I t$ on $\mathcal{P}(\alpha)$ induced by an ideal $I$, defined by
$s \setminus t \in I$. -/
def QuotientLe (I : Order.Ideal (Set α)) (s t : Set α) : Prop :=
  s \ t ∈ I

theorem quotientLe_def (I : Order.Ideal (Set α)) (s t : Set α) :
    I.QuotientLe s t ↔ s \ t ∈ I :=
  Iff.rfl

@[simp, grind =]
theorem quotientLe_iff (I : Order.Ideal (Set α)) (s t : Set α) :
    I.QuotientLe s t ↔ s \ t ∈ I :=
  Iff.rfl

theorem quotientLe_refl (I : Order.Ideal (Set α)) (s : Set α) : I.QuotientLe s s := by
  simpa [quotientLe_iff] using I.bot_mem

theorem QuotientLe.trans {I : Order.Ideal (Set α)} {r s t : Set α}
    (hrs : I.QuotientLe r s) (hst : I.QuotientLe s t) : I.QuotientLe r t := by
  have hsub : r \ t ⊆ (r \ s) ∪ (s \ t) := by
    intro x hx
    by_cases hxs : x ∈ s
    · exact Or.inr ⟨hxs, hx.2⟩
    · exact Or.inl ⟨hx.1, hxs⟩
  exact I.lower hsub (I.sup_mem hrs hst)

theorem quotientLe_of_subset (I : Order.Ideal (Set α)) {s t : Set α} (h : s ⊆ t) :
    I.QuotientLe s t := by
  rw [quotientLe_iff, sdiff_eq_empty.mpr h]
  exact I.bot_mem

theorem quotientLe_of_mem {I : Order.Ideal (Set α)} {s : Set α} (hs : s ∈ I) (t : Set α) :
    I.QuotientLe s t :=
  I.lower sdiff_subset hs

theorem quotientLe_empty (I : Order.Ideal (Set α)) (s : Set α) : I.QuotientLe ∅ s :=
  I.quotientLe_of_subset (empty_subset s)

theorem quotientLe_univ (I : Order.Ideal (Set α)) (s : Set α) : I.QuotientLe s univ :=
  I.quotientLe_of_subset (subset_univ s)

theorem mem_of_quotientLe_empty {I : Order.Ideal (Set α)} {s : Set α}
    (hs : I.QuotientLe s ∅) : s ∈ I := by
  simpa [quotientLe_iff] using hs

/-- A set $b \subseteq \alpha$ is a quotient least upper bound of a family $\mathcal{F}$ modulo
$I$ if $s \le_I b$ for all $s \in \mathcal{F}$ and $b \le_I c$ for every quotient upper bound $c$
of $\mathcal{F}$. -/
def IsQuotientLub (I : Order.Ideal (Set α)) (F : Set (Set α)) (b : Set α) : Prop :=
  (∀ s ∈ F, I.QuotientLe s b) ∧ ∀ c : Set α, (∀ s ∈ F, I.QuotientLe s c) → I.QuotientLe b c

theorem isQuotientLub_def (I : Order.Ideal (Set α)) (F : Set (Set α)) (b : Set α) :
    I.IsQuotientLub F b ↔
      (∀ s ∈ F, I.QuotientLe s b) ∧ ∀ c : Set α, (∀ s ∈ F, I.QuotientLe s c) → I.QuotientLe b c :=
  Iff.rfl

@[grind =]
theorem isQuotientLub_iff (I : Order.Ideal (Set α)) (F : Set (Set α)) (b : Set α) :
    I.IsQuotientLub F b ↔
      (∀ s ∈ F, s \ b ∈ I) ∧ ∀ c : Set α, (∀ s ∈ F, s \ c ∈ I) → b \ c ∈ I :=
  Iff.rfl

theorem IsQuotientLub.le {I : Order.Ideal (Set α)} {F : Set (Set α)} {b : Set α}
    (hb : I.IsQuotientLub F b) {s : Set α} (hs : s ∈ F) : I.QuotientLe s b :=
  hb.1 s hs

theorem IsQuotientLub.lub {I : Order.Ideal (Set α)} {F : Set (Set α)} {b : Set α}
    (hb : I.IsQuotientLub F b) {c : Set α} (hc : ∀ s ∈ F, I.QuotientLe s c) :
    I.QuotientLe b c :=
  hb.2 c hc

/-- Any two quotient least upper bounds of the same family differ by an element of $I$. -/
theorem IsQuotientLub.symmDiff_mem {I : Order.Ideal (Set α)} {F : Set (Set α)} {b₁ b₂ : Set α}
    (hb₁ : I.IsQuotientLub F b₁) (hb₂ : I.IsQuotientLub F b₂) :
    symmDiff b₁ b₂ ∈ I :=
  I.sup_mem (hb₁.lub hb₂.1) (hb₂.lub hb₁.1)

/-- The quotient Boolean algebra $\mathcal{P}(\alpha)/I$ is *complete* if every family
$\mathcal{F} \subseteq \mathcal{P}(\alpha)$ admits a quotient least upper bound modulo $I$. -/
def IsQuotientComplete (I : Order.Ideal (Set α)) : Prop :=
  ∀ F : Set (Set α), ∃ b : Set α, I.IsQuotientLub F b

theorem isQuotientComplete_def (I : Order.Ideal (Set α)) :
    I.IsQuotientComplete ↔ ∀ F : Set (Set α), ∃ b : Set α, I.IsQuotientLub F b :=
  Iff.rfl

@[grind =]
theorem isQuotientComplete_iff (I : Order.Ideal (Set α)) :
    I.IsQuotientComplete ↔ ∀ F : Set (Set α), ∃ b : Set α, I.IsQuotientLub F b :=
  Iff.rfl

/-- A family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is an *antichain modulo $I$* if every
$a \in \mathcal{A}$ is $I$-positive ($a \notin I$) and distinct members of $\mathcal{A}$ meet in
$I$. -/
def IsModAntichain (I : Order.Ideal (Set α)) (A : Set (Set α)) : Prop :=
  (∀ a ∈ A, a ∉ I) ∧ A.Pairwise fun a b ↦ a ∩ b ∈ I

theorem isModAntichain_def (I : Order.Ideal (Set α)) (A : Set (Set α)) :
    I.IsModAntichain A ↔ (∀ a ∈ A, a ∉ I) ∧ A.Pairwise fun a b ↦ a ∩ b ∈ I :=
  Iff.rfl

@[grind =]
theorem isModAntichain_iff (I : Order.Ideal (Set α)) (A : Set (Set α)) :
    I.IsModAntichain A ↔ (∀ a ∈ A, a ∉ I) ∧ A.Pairwise fun a b ↦ a ∩ b ∈ I :=
  Iff.rfl

@[simp]
theorem isModAntichain_empty (I : Order.Ideal (Set α)) : I.IsModAntichain ∅ :=
  ⟨fun _ h ↦ h.elim, pairwise_empty _⟩

theorem IsModAntichain.mono {I : Order.Ideal (Set α)} {A B : Set (Set α)}
    (hB : B ⊆ A) (hA : I.IsModAntichain A) : I.IsModAntichain B :=
  ⟨fun a ha ↦ hA.1 a (hB ha), hA.2.mono hB⟩

/-- Any pairwise disjoint family of $I$-positive sets is an antichain modulo $I$. -/
theorem isModAntichain_of_pairwiseDisjoint {I : Order.Ideal (Set α)} {A : Set (Set α)}
    (hpos : ∀ a ∈ A, a ∉ I) (hdisj : A.PairwiseDisjoint id) : I.IsModAntichain A := by
  refine ⟨hpos, fun a ha b hb hab ↦ ?_⟩
  have hdis : Disjoint a b := hdisj ha hb hab
  dsimp only
  rw [disjoint_iff_inter_eq_empty.mp hdis]
  exact I.bot_mem

/-- An ideal $I$ on $\mathcal{P}(\alpha)$ is *$\lambda$-saturated* if every antichain modulo $I$
has cardinality strictly less than $\lambda$. -/
def IsSaturated (I : Order.Ideal (Set α)) (lam : Cardinal.{u}) : Prop :=
  ∀ A : Set (Set α), I.IsModAntichain A → #A < lam

theorem isSaturated_def (I : Order.Ideal (Set α)) (lam : Cardinal.{u}) :
    I.IsSaturated lam ↔ ∀ A : Set (Set α), I.IsModAntichain A → #A < lam :=
  Iff.rfl

@[grind =]
theorem isSaturated_iff (I : Order.Ideal (Set α)) (lam : Cardinal.{u}) :
    I.IsSaturated lam ↔ ∀ A : Set (Set α), I.IsModAntichain A → #A < lam :=
  Iff.rfl

theorem IsSaturated.mono {I : Order.Ideal (Set α)} {lam mu : Cardinal.{u}}
    (hle : lam ≤ mu) (h : I.IsSaturated lam) : I.IsSaturated mu :=
  fun A hA ↦ lt_of_lt_of_le (h A hA) hle

theorem not_isSaturated_iff (I : Order.Ideal (Set α)) (lam : Cardinal.{u}) :
    ¬ I.IsSaturated lam ↔ ∃ A : Set (Set α), I.IsModAntichain A ∧ lam ≤ #A := by
  simp only [isSaturated_iff, not_forall, not_lt, exists_prop]

end Definitions

/-! ### Separation of quotient least upper bounds and Kanamori's saturation bounds -/

section Saturation

/-- If $\mathcal{A}$ is an antichain modulo $I$, $Y \subseteq \mathcal{A}$ has quotient least upper
bound $b_Y$, and $a \in \mathcal{A} \setminus Y$, then $a \cap b_Y \in I$. -/
theorem IsQuotientLub.inter_mem_of_notMem {I : Order.Ideal (Set α)}
    {A Y : Set (Set α)} {a bY : Set α}
    (hA : I.IsModAntichain A) (hYA : Y ⊆ A) (hbY : I.IsQuotientLub Y bY)
    (haA : a ∈ A) (haY : a ∉ Y) : a ∩ bY ∈ I := by
  have hub : ∀ s ∈ Y, I.QuotientLe s (bY \ a) := by
    intro s hs
    have hne : s ≠ a := fun h ↦ haY (h ▸ hs)
    have hsA : s ∈ A := hYA hs
    have hsub : s \ (bY \ a) ⊆ (s \ bY) ∪ (s ∩ a) := by
      intro x hx
      by_cases hxa : x ∈ a
      · exact Or.inr ⟨hx.1, hxa⟩
      · exact Or.inl ⟨hx.1, fun hxb ↦ hx.2 ⟨hxb, hxa⟩⟩
    exact I.lower hsub (I.sup_mem (hbY.le hs) (hA.2 hsA haA hne))
  have hdiff : bY \ (bY \ a) ∈ I := hbY.lub hub
  have hsub : a ∩ bY ⊆ bY \ (bY \ a) := fun x hx ↦ ⟨hx.2, fun h ↦ h.2 hx.1⟩
  exact I.lower hsub hdiff

/-- If $\mathcal{A}$ is an antichain modulo $I$ and $X, Y \subseteq \mathcal{A}$ have quotient
least upper bounds $b_X, b_Y$, then any $a \in X \setminus Y$ witnesses $b_X \setminus b_Y \notin
I$. -/
theorem IsQuotientLub.sdiff_notMem_of_mem_sdiff {I : Order.Ideal (Set α)}
    {A X Y : Set (Set α)} {a bX bY : Set α}
    (hA : I.IsModAntichain A) (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (hbX : I.IsQuotientLub X bX) (hbY : I.IsQuotientLub Y bY)
    (haX : a ∈ X) (haY : a ∉ Y) : bX \ bY ∉ I := by
  intro hmem
  have haA : a ∈ A := hXA haX
  have ha_bX : a \ bX ∈ I := hbX.le haX
  have ha_bY : a ∩ bY ∈ I := hbY.inter_mem_of_notMem hA hYA haA haY
  have hsub : a ⊆ (a \ bX) ∪ ((a ∩ bY) ∪ (bX \ bY)) := by
    intro x hxa
    by_cases hxbX : x ∈ bX
    · by_cases hxbY : x ∈ bY
      · exact Or.inr (Or.inl ⟨hxa, hxbY⟩)
      · exact Or.inr (Or.inr ⟨hxbX, hxbY⟩)
    · exact Or.inl ⟨hxa, hxbX⟩
  exact hA.1 a haA (I.lower hsub (I.sup_mem ha_bX (I.sup_mem ha_bY hmem)))

/-- If $\mathcal{A}$ is an antichain modulo $I$ and $X, Y \subseteq \mathcal{A}$ have quotient
least upper bounds $b_X, b_Y$, then any $a \in X \setminus Y$ witnesses
$b_X \triangle b_Y \notin I$. -/
theorem IsQuotientLub.symmDiff_notMem_of_mem_sdiff {I : Order.Ideal (Set α)}
    {A X Y : Set (Set α)} {a bX bY : Set α}
    (hA : I.IsModAntichain A) (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (hbX : I.IsQuotientLub X bX) (hbY : I.IsQuotientLub Y bY)
    (haX : a ∈ X) (haY : a ∉ Y) : symmDiff bX bY ∉ I := by
  intro hmem
  have hsub : bX \ bY ⊆ symmDiff bX bY := le_sup_left
  exact hbX.sdiff_notMem_of_mem_sdiff hA hXA hYA hbY haX haY (I.lower hsub hmem)

/-- Distinct subfamilies $X, Y \subseteq \mathcal{A}$ of an antichain modulo $I$ have distinct
quotient least upper bounds whenever $X \setminus Y$ is nonempty. -/
theorem IsQuotientLub.ne_of_mem_sdiff {I : Order.Ideal (Set α)}
    {A X Y : Set (Set α)} {a bX bY : Set α}
    (hA : I.IsModAntichain A) (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (hbX : I.IsQuotientLub X bX) (hbY : I.IsQuotientLub Y bY)
    (haX : a ∈ X) (haY : a ∉ Y) : bX ≠ bY := by
  intro heq
  subst heq
  exact hbX.sdiff_notMem_of_mem_sdiff hA hXA hYA hbY haX haY (I.quotientLe_refl bX)

/-- If $\mathcal{P}(\alpha)/I$ is complete, then every antichain $\mathcal{A}$ modulo $I$ satisfies
$2^{\#\mathcal{A}} \le 2^{\#\alpha}$. -/
theorem IsQuotientComplete.two_pow_mk_le_of_isModAntichain {I : Order.Ideal (Set α)}
    (hcomp : I.IsQuotientComplete) {A : Set (Set α)} (hA : I.IsModAntichain A) :
    (2 : Cardinal.{u}) ^ #A ≤ 2 ^ #α := by
  let f : Set A → Set α := fun X ↦ Classical.choose (hcomp (Subtype.val '' X))
  have hf : ∀ X : Set A, I.IsQuotientLub (Subtype.val '' X) (f X) :=
    fun X ↦ Classical.choose_spec (hcomp (Subtype.val '' X))
  have hinj : Function.Injective f := by
    intro X Y hXY
    ext a
    constructor
    · intro haX
      by_contra haY
      have hmemX : (a : Set α) ∈ Subtype.val '' X := ⟨a, haX, rfl⟩
      have hnotY : (a : Set α) ∉ Subtype.val '' Y := by
        rintro ⟨b, hbY, hba⟩
        exact haY (Subtype.ext hba ▸ hbY)
      exact (hf X).ne_of_mem_sdiff hA (Subtype.coe_image_subset A X) (Subtype.coe_image_subset A Y)
        (hf Y) hmemX hnotY hXY
    · intro haY
      by_contra haX
      have hmemY : (a : Set α) ∈ Subtype.val '' Y := ⟨a, haY, rfl⟩
      have hnotX : (a : Set α) ∉ Subtype.val '' X := by
        rintro ⟨b, hbX, hba⟩
        exact haX (Subtype.ext hba ▸ hbX)
      exact (hf Y).ne_of_mem_sdiff hA (Subtype.coe_image_subset A Y) (Subtype.coe_image_subset A X)
        (hf X) hmemY hnotX hXY.symm
  have hle : #(Set A) ≤ #(Set α) := Cardinal.mk_le_of_injective hinj
  simpa only [Cardinal.mk_set] using hle

/-- If $\mathcal{P}(\alpha)/I$ is complete and $I$ is not $\lambda$-saturated, then
$2^\lambda \le 2^{\#\alpha}$. -/
theorem IsQuotientComplete.two_pow_le_of_not_isSaturated {I : Order.Ideal (Set α)}
    (hcomp : I.IsQuotientComplete) {lam : Cardinal.{u}} (hnsat : ¬ I.IsSaturated lam) :
    (2 : Cardinal.{u}) ^ lam ≤ 2 ^ #α := by
  obtain ⟨A, hA, hlam⟩ := (I.not_isSaturated_iff lam).mp hnsat
  exact (Cardinal.power_le_power_left two_ne_zero hlam).trans
    (hcomp.two_pow_mk_le_of_isModAntichain hA)

/-- If $\mathcal{P}(\alpha)/I$ is complete and $2^{\#\alpha} < 2^\lambda$, then $I$ is
$\lambda$-saturated. -/
theorem IsQuotientComplete.isSaturated_of_two_pow_lt {I : Order.Ideal (Set α)}
    (hcomp : I.IsQuotientComplete) {lam : Cardinal.{u}}
    (hlt : (2 : Cardinal.{u}) ^ #α < 2 ^ lam) : I.IsSaturated lam := by
  by_contra hnsat
  exact not_le_of_gt hlt (hcomp.two_pow_le_of_not_isSaturated hnsat)

/-- If $\mathcal{P}(\alpha)/I$ is complete, then $I$ is $2^{\#\alpha}$-saturated. -/
theorem IsQuotientComplete.isSaturated_two_pow {I : Order.Ideal (Set α)}
    (hcomp : I.IsQuotientComplete) : I.IsSaturated ((2 : Cardinal.{u}) ^ #α) :=
  hcomp.isSaturated_of_two_pow_lt (Cardinal.cantor ((2 : Cardinal.{u}) ^ #α))

/-- If $\mathcal{P}(\alpha)/I$ is complete and $2^{\#\alpha} < 2^{(\#\alpha)^+}$, then $I$ is
$(\#\alpha)^+$-saturated. -/
theorem IsQuotientComplete.isSaturated_succ_of_two_pow_lt {I : Order.Ideal (Set α)}
    (hcomp : I.IsQuotientComplete)
    (hlt : (2 : Cardinal.{u}) ^ #α < 2 ^ Order.succ #α) :
    I.IsSaturated (Order.succ #α) :=
  hcomp.isSaturated_of_two_pow_lt hlt

end Saturation

/-! ### Canonical witnesses: the trivial ideal and the Fréchet ideal -/

section Witnesses

/-- The Fréchet ideal of finite subsets of $\alpha$. -/
def finiteIdeal (α : Type u) : Order.Ideal (Set α) where
  carrier := {s : Set α | s.Finite}
  lower' := fun {_ _} hle ht ↦ ht.subset hle
  nonempty' := ⟨∅, finite_empty⟩
  directed' := fun s hs t ht ↦ ⟨s ∪ t, hs.union ht, subset_union_left, subset_union_right⟩

@[simp, grind =]
theorem mem_finiteIdeal_iff (s : Set α) : s ∈ finiteIdeal α ↔ s.Finite :=
  Iff.rfl

/-- The trivial ideal `Order.Ideal.principal ∅` has complete quotient
$\mathcal{P}(\alpha)/\{\emptyset\} \cong \mathcal{P}(\alpha)$, with quotient least upper bound
given by $\bigcup \mathcal{F}$. -/
theorem isQuotientComplete_principal_empty (α : Type u) :
    (Order.Ideal.principal (∅ : Set α)).IsQuotientComplete := by
  intro F
  refine ⟨⋃₀ F, fun s hs ↦ ?_, fun c hc ↦ ?_⟩
  · exact (Order.Ideal.principal (∅ : Set α)).quotientLe_of_subset (subset_sUnion_of_mem hs)
  · rw [quotientLe_iff, Order.Ideal.mem_principal]
    intro x hx
    obtain ⟨s, hsF, hxs⟩ := hx.1
    have hsc : s \ c ⊆ ∅ := by simpa [quotientLe_iff, Order.Ideal.mem_principal] using hc s hsF
    exact hsc ⟨hxs, hx.2⟩

/-- Every antichain modulo the trivial ideal `Order.Ideal.principal ∅` is a pairwise disjoint family
of nonempty subsets of $\alpha$, so `Order.Ideal.principal ∅` is $(\#\alpha)^+$-saturated. -/
theorem isSaturated_succ_principal_empty (α : Type u) :
    (Order.Ideal.principal (∅ : Set α)).IsSaturated (Order.succ #α) := by
  intro A hA
  have hne : ∀ a : A, (a : Set α).Nonempty := by
    intro a
    rw [← ne_empty_iff_nonempty]
    intro hemp
    apply hA.1 a a.property
    rw [hemp]
    exact (Order.Ideal.principal (∅ : Set α)).bot_mem
  let f : A → α := fun a ↦ Classical.choose (hne a)
  have hf : ∀ a : A, f a ∈ (a : Set α) := fun a ↦ Classical.choose_spec (hne a)
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne_ab
    have hinter : (a : Set α) ∩ (b : Set α) = ∅ := by
      have hmem := hA.2 a.property b.property (Subtype.coe_ne_coe.mpr hne_ab)
      simpa [Order.Ideal.mem_principal] using hmem
    have hmem_inter : f a ∈ (a : Set α) ∩ (b : Set α) := ⟨hf a, hab ▸ hf b⟩
    rw [hinter] at hmem_inter
    exact hmem_inter
  exact Order.lt_succ_of_le (Cardinal.mk_le_of_injective hinj)

/-- On any infinite type, the trivial ideal `Order.Ideal.principal ∅` is not
$\aleph_0$-saturated. -/
theorem not_isSaturated_aleph0_principal_empty [Infinite α] :
    ¬ (Order.Ideal.principal (∅ : Set α)).IsSaturated ℵ₀ := by
  rw [not_isSaturated_iff]
  let e : ℕ ↪ α := Infinite.natEmbedding α
  let A : Set (Set α) := range fun n : ℕ ↦ ({e n} : Set α)
  refine ⟨A, isModAntichain_of_pairwiseDisjoint ?_ ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ hmem
    simp [Order.Ideal.mem_principal] at hmem
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    rw [Function.onFun, id, id, disjoint_singleton]
    intro heq
    exact hne (congrArg (fun x ↦ ({x} : Set α)) heq)
  · refine Cardinal.aleph0_le_mk_iff.mpr (Infinite.of_injective
      (fun n : ℕ ↦ (⟨{e n}, ⟨n, rfl⟩⟩ : A)) fun m n h ↦ ?_)
    exact e.injective (singleton_injective (congrArg Subtype.val h))

/-- On any infinite type, the Fréchet ideal of finite subsets is not quotient-complete. -/
theorem not_isQuotientComplete_finiteIdeal [Infinite α] :
    ¬ (finiteIdeal α).IsQuotientComplete := by
  intro hcomp
  let e : ℕ ↪ α := Infinite.natEmbedding α
  let col : ℕ → Set α := fun n ↦ range fun k : ℕ ↦ e (Nat.pair n k)
  have hcol_inf : ∀ n : ℕ, (col n).Infinite := fun n ↦
    infinite_range_of_injective fun k₁ k₂ h ↦
      (Nat.pair_eq_pair.mp (e.injective h)).2
  have hcol_disj : ∀ {m n : ℕ} {x : α}, x ∈ col m → x ∈ col n → m = n := by
    rintro m n x ⟨k₁, rfl⟩ ⟨k₂, h⟩
    exact (Nat.pair_eq_pair.mp (e.injective h)).1.symm
  obtain ⟨b, hb⟩ := hcomp (range col)
  have hne : ∀ n : ℕ, (col n ∩ b).Nonempty := by
    intro n
    have hfin : (col n \ b).Finite := hb.le ⟨n, rfl⟩
    have hsub : col n \ (col n \ b) ⊆ col n ∩ b := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      by_contra hxb
      exact hx.2 ⟨hx.1, hxb⟩
    exact (((hcol_inf n).sdiff hfin).mono hsub).nonempty
  let f : ℕ → α := fun n ↦ Classical.choose (hne n)
  have hf_mem : ∀ n : ℕ, f n ∈ col n ∩ b := fun n ↦ Classical.choose_spec (hne n)
  have hf_inj : Function.Injective f := fun m n h ↦
    hcol_disj (hf_mem m).1 (h ▸ (hf_mem n).1)
  let T : Set α := range f
  have hT_sub : T ⊆ b := by
    rintro _ ⟨n, rfl⟩
    exact (hf_mem n).2
  have hT_inf : T.Infinite := infinite_range_of_injective hf_inj
  have hub : ∀ s ∈ range col, (finiteIdeal α).QuotientLe s (b \ T) := by
    rintro _ ⟨n, rfl⟩
    have hsub : col n \ (b \ T) ⊆ (col n \ b) ∪ {f n} := by
      intro x hx
      by_cases hxb : x ∈ b
      · right
        have hxT : x ∈ T := by_contra fun hnT ↦ hx.2 ⟨hxb, hnT⟩
        obtain ⟨m, rfl⟩ := hxT
        have hmn : m = n := hcol_disj (hf_mem m).1 hx.1
        simp [hmn]
      · exact Or.inl ⟨hx.1, hxb⟩
    have hfin_diff : (col n \ b).Finite := hb.le ⟨n, rfl⟩
    exact (hfin_diff.union (finite_singleton (f n))).subset hsub
  have hfin_bT : (b \ (b \ T)).Finite := hb.lub hub
  have hT_sub_diff : T ⊆ b \ (b \ T) := fun x hx ↦ ⟨hT_sub hx, fun h ↦ h.2 hx⟩
  exact hT_inf (hfin_bT.subset hT_sub_diff)

/-- On any infinite type, the Fréchet ideal of finite subsets is not $\aleph_0$-saturated. -/
theorem not_isSaturated_aleph0_finiteIdeal [Infinite α] :
    ¬ (finiteIdeal α).IsSaturated ℵ₀ := by
  rw [not_isSaturated_iff]
  let e : ℕ ↪ α := Infinite.natEmbedding α
  let col : ℕ → Set α := fun n ↦ range fun k : ℕ ↦ e (Nat.pair n k)
  have hcol_inf : ∀ n : ℕ, (col n).Infinite := fun n ↦
    infinite_range_of_injective fun k₁ k₂ h ↦
      (Nat.pair_eq_pair.mp (e.injective h)).2
  have hcol_inj : Function.Injective col := by
    intro m n h
    have hmem : e (Nat.pair m 0) ∈ col n := h ▸ ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := hmem
    exact (Nat.pair_eq_pair.mp (e.injective hk)).1.symm
  refine ⟨range col, isModAntichain_of_pairwiseDisjoint ?_ ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ hfin
    exact hcol_inf n hfin
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    rw [Function.onFun, id, id, disjoint_left]
    rintro x ⟨k₁, rfl⟩ ⟨k₂, hk⟩
    exact hne (congrArg col (Nat.pair_eq_pair.mp (e.injective hk)).1.symm)
  · refine Cardinal.aleph0_le_mk_iff.mpr (Infinite.of_injective
      (fun n : ℕ ↦ (⟨col n, ⟨n, rfl⟩⟩ : range col)) fun m n h ↦ ?_)
    exact hcol_inj (congrArg Subtype.val h)

/-- On the nontrivial finite type `Fin 2`, $2^{\#\mathrm{Fin}\ 2} < 2^{(\#\mathrm{Fin}\ 2)^+}$
holds unconditionally, providing a concrete witness of the hypothesis of
`Order.Ideal.IsQuotientComplete.isSaturated_succ_of_two_pow_lt`. -/
theorem isSaturated_succ_fin_two_of_isQuotientComplete
    (I : Order.Ideal (Set (Fin 2))) (hcomp : I.IsQuotientComplete) :
    I.IsSaturated (Order.succ #(Fin 2)) := by
  apply hcomp.isSaturated_succ_of_two_pow_lt
  have hcard : #(Fin 2) = ((2 : ℕ) : Cardinal.{0}) := by simp
  have h3 : ((2 : ℕ) : Cardinal.{0}) + 1 = ((3 : ℕ) : Cardinal.{0}) := by norm_cast
  rw [hcard, Cardinal.succ_natCast (2 : ℕ), h3, Cardinal.power_natCast, Cardinal.power_natCast]
  have h2 : (2 : Cardinal.{0}) = ((2 : ℕ) : Cardinal.{0}) := rfl
  rw [h2, ← Nat.cast_pow, ← Nat.cast_pow]
  exact_mod_cast (by decide : 2 ^ 2 < 2 ^ 3)

end Witnesses

end Order.Ideal

namespace Cardinal

/-! ### Cardinal-indexed formulation on $\mathcal{P}(\kappa)/I$ -/

/-- If $\mathcal{P}(\kappa)/I$ is complete and $I$ is not $\lambda$-saturated, then
$2^\lambda \le 2^\kappa$. -/
theorem two_pow_le_of_isQuotientComplete_of_not_isSaturated
    {κ lam : Cardinal.{u}} {I : Order.Ideal (Set κ.out)}
    (hcomp : I.IsQuotientComplete) (hnsat : ¬ I.IsSaturated lam) :
    (2 : Cardinal.{u}) ^ lam ≤ 2 ^ κ := by
  have h := hcomp.two_pow_le_of_not_isSaturated hnsat
  rwa [Cardinal.mk_out] at h

/-- If $\mathcal{P}(\kappa)/I$ is complete, then $I$ is $2^\kappa$-saturated. -/
theorem isSaturated_two_pow_of_isQuotientComplete
    {κ : Cardinal.{u}} {I : Order.Ideal (Set κ.out)}
    (hcomp : I.IsQuotientComplete) : I.IsSaturated ((2 : Cardinal.{u}) ^ κ) := by
  simpa [Cardinal.mk_out] using hcomp.isSaturated_two_pow

/-- If $\mathcal{P}(\kappa)/I$ is complete and $2^\kappa < 2^{\kappa^+}$, then $I$ is
$\kappa^+$-saturated. -/
theorem isSaturated_succ_of_isQuotientComplete_of_two_pow_lt
    {κ : Cardinal.{u}} {I : Order.Ideal (Set κ.out)}
    (hcomp : I.IsQuotientComplete)
    (hlt : (2 : Cardinal.{u}) ^ κ < 2 ^ Order.succ κ) :
    I.IsSaturated (Order.succ κ) := by
  have hlt' : (2 : Cardinal.{u}) ^ #κ.out < 2 ^ Order.succ #κ.out := by
    simpa [Cardinal.mk_out] using hlt
  simpa [Cardinal.mk_out] using hcomp.isSaturated_succ_of_two_pow_lt hlt'

/-- Kanamori's saturation theorem for complete quotients $\mathcal{P}(\kappa)/I$:
if $\mathcal{P}(\kappa)/I$ is complete, then (1) $2^\lambda \le 2^\kappa$ whenever $I$ is not
$\lambda$-saturated, (2) $I$ is $2^\kappa$-saturated, and (3) if $2^\kappa < 2^{\kappa^+}$, then
$I$ is $\kappa^+$-saturated. -/
theorem ideal_saturation_of_isQuotientComplete
    {κ : Cardinal.{u}} {I : Order.Ideal (Set κ.out)}
    (hcomp : I.IsQuotientComplete) :
    (∀ lam : Cardinal.{u}, ¬ I.IsSaturated lam → (2 : Cardinal.{u}) ^ lam ≤ 2 ^ κ) ∧
    I.IsSaturated ((2 : Cardinal.{u}) ^ κ) ∧
    ((2 : Cardinal.{u}) ^ κ < 2 ^ Order.succ κ → I.IsSaturated (Order.succ κ)) :=
  ⟨fun _ hnsat ↦ two_pow_le_of_isQuotientComplete_of_not_isSaturated hcomp hnsat,
    isSaturated_two_pow_of_isQuotientComplete hcomp,
    isSaturated_succ_of_isQuotientComplete_of_two_pow_lt hcomp⟩

end Cardinal
