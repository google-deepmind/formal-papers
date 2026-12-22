module

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import PaperLib.Order.Lattice.DoubleStoneAlgebra
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.Closure

/-!
# Varlet's Chain Characterization and Discrete Duality for Regular Double Stone Algebras

This module develops extremal prime filters (`pfilterMax`, `pfilterMin`) on double Stone algebras,
RDSA posets (`IsRDSAOrder`, partial orders whose connected components are chains of length at
most two), Varlet's characterization of regular double Stone algebras via prime filter chains,
discrete Stone-type duality between regular double Stone algebras and RDSA posets, and canonical
finite separating models.

## Main declarations

- `DoubleStoneAlgebra.pfilterMax`, `DoubleStoneAlgebra.pfilterMin`, `IsRDSAOrder`,
  `RegularDoubleStoneAlgebra.isRDSAOrder_primeFilter`,
  `RegularDoubleStoneAlgebra.ofIsRDSAOrderPrimeFilter`: extremal prime filters and Varlet's
  characterization of regularity via prime filter chains of length at most two.
- `UpperSet.pcomplSet`, `UpperSet.dpcomplSet`, `UpperSet.pcomplSet_eq_compl_lowerClosure`,
  `UpperSet.dpcomplSet_eq_compl_upperClosure`, `UpperSet.instRegularDoubleStoneAlgebra`: complex
  regular double Stone algebra of upper sets on an RDSA poset.
- `RegularDoubleStoneAlgebra.stoneDoubleStoneHom`,
  `RegularDoubleStoneAlgebra.stoneDoubleStoneHom_injective`,
  `IsRDSAOrder.principalPrimeFilterEmbedding`: discrete duality embeddings for regular double
  Stone algebras and RDSA posets.
- `Bool.instRegularDoubleStoneAlgebra`, `KleeneThreeChain.instRegularDoubleStoneAlgebra`,
  `FourElementChain`, `DoubleStoneAlgebra.exists_doubleStoneAlgebra_not_regular`,
  `RegularDoubleStoneAlgebra.exists_nontrivial_non_boolean`: positive and negative separating
  models.

## References

* Ivo Düntsch, Ewa Orłowska, *Discrete dualities for some algebras from rough sets*,
  arXiv:2601.05843 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Extremal prime filters and Varlet's prime-filter chain theorem -/

namespace DoubleStoneAlgebra

section PrimeFilters

variable {L : Type*} [DoubleStoneAlgebra L]

/-- The unique maximal prime filter $F^* = \{a \in L \mid a^{**} \in F\}$ above a prime filter
$F$ of a double Stone algebra. -/
def pfilterMax (F : ModalAlgebra.PrimeFilter L) : ModalAlgebra.PrimeFilter L where
  val :=
    { dual :=
        { carrier := OrderDual.ofDual ⁻¹' {a : L | pcompl (pcompl a) ∈ F.val}
          lower' := fun {a b} hab ha ↦
            F.val.mem_of_le (pcompl_pcompl_mono (OrderDual.ofDual_le_ofDual.mpr hab)) ha
          nonempty' :=
            ⟨OrderDual.toDual ⊤, by
              change pcompl (pcompl (⊤ : L)) ∈ F.val
              rw [pcompl_top, pcompl_bot]
              exact F.val.top_mem⟩
          directed' := fun a ha b hb ↦ by
            refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
            change pcompl (pcompl (OrderDual.ofDual a ⊓ OrderDual.ofDual b)) ∈ F.val
            rw [pcompl_pcompl_inf]
            exact F.val.inf_mem ha hb } }
  property := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun x y hxy hx hy ↦ hx (F.val.mem_of_le (pcompl_pcompl_mono hxy) hy), ?_, ?_⟩
    · refine ⟨⊥, ?_⟩
      change ¬ pcompl (pcompl (⊥ : L)) ∈ F.val
      rw [pcompl_bot, pcompl_top]
      exact F.val.bot_notMem
    · intro x hx y hy
      refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
      change ¬ pcompl (pcompl (x ⊔ y)) ∈ F.val
      rw [pcompl_pcompl_sup, Order.PFilter.sup_mem_iff]
      push Not
      exact ⟨hx, hy⟩

/-- Membership characterization for `DoubleStoneAlgebra.pfilterMax F`. -/
@[simp, grind =]
lemma mem_pfilterMax_iff {F : ModalAlgebra.PrimeFilter L} {a : L} :
    a ∈ (pfilterMax F).val ↔ pcompl (pcompl a) ∈ F.val := Iff.rfl

/-- The unique minimal prime filter $F^+ = \{a \in L \mid a^{++} \in F\}$ below a prime filter
$F$ of a double Stone algebra. -/
def pfilterMin (F : ModalAlgebra.PrimeFilter L) : ModalAlgebra.PrimeFilter L where
  val :=
    { dual :=
        { carrier := OrderDual.ofDual ⁻¹' {a : L | dpcompl (dpcompl a) ∈ F.val}
          lower' := fun {a b} hab ha ↦
            F.val.mem_of_le (dpcompl_dpcompl_mono (OrderDual.ofDual_le_ofDual.mpr hab)) ha
          nonempty' :=
            ⟨OrderDual.toDual ⊤, by
              change dpcompl (dpcompl (⊤ : L)) ∈ F.val
              rw [dpcompl_top, dpcompl_bot]
              exact F.val.top_mem⟩
          directed' := fun a ha b hb ↦ by
            refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
            change dpcompl (dpcompl (OrderDual.ofDual a ⊓ OrderDual.ofDual b)) ∈ F.val
            rw [dpcompl_dpcompl_inf]
            exact F.val.inf_mem ha hb } }
  property := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun x y hxy hx hy ↦ hx (F.val.mem_of_le (dpcompl_dpcompl_mono hxy) hy), ?_, ?_⟩
    · refine ⟨⊥, ?_⟩
      change ¬ dpcompl (dpcompl (⊥ : L)) ∈ F.val
      rw [dpcompl_bot, dpcompl_top]
      exact F.val.bot_notMem
    · intro x hx y hy
      refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
      change ¬ dpcompl (dpcompl (x ⊔ y)) ∈ F.val
      rw [dpcompl_dpcompl_sup, Order.PFilter.sup_mem_iff]
      push Not
      exact ⟨hx, hy⟩

/-- Membership characterization for `DoubleStoneAlgebra.pfilterMin F`. -/
@[simp, grind =]
lemma mem_pfilterMin_iff {F : ModalAlgebra.PrimeFilter L} {a : L} :
    a ∈ (pfilterMin F).val ↔ dpcompl (dpcompl a) ∈ F.val := Iff.rfl

/-- Every prime filter is contained in `DoubleStoneAlgebra.pfilterMax F`. -/
theorem le_pfilterMax (F : ModalAlgebra.PrimeFilter L) : F ≤ pfilterMax F :=
  fun a ha ↦ F.val.mem_of_le (le_pcompl_pcompl a) ha

/-- `DoubleStoneAlgebra.pfilterMin F` is contained in `F`. -/
theorem pfilterMin_le (F : ModalAlgebra.PrimeFilter L) : pfilterMin F ≤ F :=
  fun a ha ↦ F.val.mem_of_le (dpcompl_dpcompl_le a) ha

/-- Every prime filter `G` containing `F` is contained in `DoubleStoneAlgebra.pfilterMax F`. -/
theorem le_pfilterMax_of_le {F G : ModalAlgebra.PrimeFilter L} (hFG : F ≤ G) :
    G ≤ pfilterMax F := by
  intro a haG
  rw [mem_pfilterMax_iff]
  have htop : pcompl a ⊔ pcompl (pcompl a) ∈ F.val := by
    rw [pcompl_sup_pcompl_pcompl]
    exact F.val.top_mem
  rcases Order.PFilter.sup_mem_iff.mp htop with hpa | hppa
  · have hbot : a ⊓ pcompl a ∈ G.val := G.val.inf_mem haG (hFG hpa)
    rw [inf_pcompl_eq_bot] at hbot
    exact False.elim (G.val.bot_notMem hbot)
  · exact hppa

/-- Every prime filter `G` contained in `F` contains `DoubleStoneAlgebra.pfilterMin F`. -/
theorem pfilterMin_le_of_le {F G : ModalAlgebra.PrimeFilter L} (hGF : G ≤ F) :
    pfilterMin F ≤ G := by
  intro a haF
  rw [mem_pfilterMin_iff] at haF
  have hdpa : dpcompl a ∉ F.val := by
    intro hdpa
    have hbot : dpcompl a ⊓ dpcompl (dpcompl a) ∈ F.val := F.val.inf_mem hdpa haF
    rw [dpcompl_inf_dpcompl_dpcompl] at hbot
    exact F.val.bot_notMem hbot
  have htop : a ⊔ dpcompl a ∈ G.val := by
    rw [sup_dpcompl_eq_top]
    exact G.val.top_mem
  rcases Order.PFilter.sup_mem_iff.mp htop with ha | hdpaG
  · exact ha
  · exact False.elim (hdpa (hGF hdpaG))

/-- `DoubleStoneAlgebra.pfilterMax F` is maximal among prime filters of `L`. -/
theorem isMax_pfilterMax (F : ModalAlgebra.PrimeFilter L) : IsMax (pfilterMax F) :=
  fun _ hle ↦ (le_pfilterMax_of_le (le_pfilterMax F |>.trans hle))

/-- `DoubleStoneAlgebra.pfilterMin F` is minimal among prime filters of `L`. -/
theorem isMin_pfilterMin (F : ModalAlgebra.PrimeFilter L) : IsMin (pfilterMin F) :=
  fun _ hle ↦ (pfilterMin_le_of_le (hle.trans (pfilterMin_le F)))

end PrimeFilters

end DoubleStoneAlgebra

/-- An **RDSA poset** (`IsRDSAOrder X`) is a partial order whose connected components are chains of
length at most two (every element is minimal or maximal, and every non-maximal or non-minimal
element has a unique strict upper or lower neighbor). -/
class IsRDSAOrder (X : Type*) [PartialOrder X] : Prop where
  /-- Every chain in `X` has at most two elements. -/
  eq_or_eq_of_le_of_le : ∀ {x y z : X}, x ≤ y → y ≤ z → x = y ∨ y = z
  /-- Every non-maximal element has a unique strict upper cover. -/
  eq_of_lt_of_lt : ∀ {x y₁ y₂ : X}, x < y₁ → x < y₂ → y₁ = y₂
  /-- Every non-minimal element has a unique strict lower predecessor. -/
  eq_of_lt_of_lt' : ∀ {x₁ x₂ y : X}, x₁ < y → x₂ < y → x₁ = x₂

namespace IsRDSAOrder

section Properties

variable {X : Type*} [PartialOrder X] [IsRDSAOrder X]

/-- Two-point chain dichotomy: either `x` is maximal (`x ≤ y → x = y`), or `y` is the unique
element strictly above `x`. -/
theorem chain_le_two (x y : X) : (x ≤ y → x = y) ∨ (∀ z : X, x < z → z = y) := by
  by_cases hxy : x ≤ y → x = y
  · exact Or.inl hxy
  · push Not at hxy
    exact Or.inr fun z hxz ↦ eq_of_lt_of_lt hxz (lt_of_le_of_ne hxy.1 hxy.2)

/-- Every element of an RDSA poset lies above at least one minimal element. -/
theorem exists_min_le (x : X) : ∃ m : X, IsMin m ∧ m ≤ x := by
  by_cases hmin : IsMin x
  · exact ⟨x, hmin, le_rfl⟩
  · simp only [IsMin, not_forall] at hmin
    obtain ⟨m, hmx, hxm⟩ := hmin
    refine ⟨m, fun z hzm ↦ ?_, hmx⟩
    rcases eq_or_eq_of_le_of_le hzm hmx with rfl | rfl
    · exact le_rfl
    · exact False.elim (hxm le_rfl)

/-- Every element of an RDSA poset lies below at least one maximal element. -/
theorem exists_max_ge (x : X) : ∃ M : X, IsMax M ∧ x ≤ M := by
  by_cases hmax : IsMax x
  · exact ⟨x, hmax, le_rfl⟩
  · simp only [IsMax, not_forall] at hmax
    obtain ⟨M, hxM, hMx⟩ := hmax
    refine ⟨M, fun z hMz ↦ ?_, hxM⟩
    rcases eq_or_eq_of_le_of_le hxM hMz with rfl | rfl
    · exact False.elim (hMx le_rfl)
    · exact le_rfl

/-- Chosen minimal element below `x` in an RDSA poset. -/
noncomputable def minPt (x : X) : X := (exists_min_le x).choose

/-- Chosen maximal element above `x` in an RDSA poset. -/
noncomputable def maxPt (x : X) : X := (exists_max_ge x).choose

/-- `IsRDSAOrder.minPt x` is minimal in `X`. -/
lemma isMin_minPt (x : X) : IsMin (minPt x) := (exists_min_le x).choose_spec.1

/-- `IsRDSAOrder.minPt x` lies below `x`. -/
lemma minPt_le (x : X) : minPt x ≤ x := (exists_min_le x).choose_spec.2

/-- `IsRDSAOrder.maxPt x` is maximal in `X`. -/
lemma isMax_maxPt (x : X) : IsMax (maxPt x) := (exists_max_ge x).choose_spec.1

/-- `IsRDSAOrder.maxPt x` lies above `x`. -/
lemma le_maxPt (x : X) : x ≤ maxPt x := (exists_max_ge x).choose_spec.2

end Properties

variable (X : Type*) [PartialOrder X]

/-- The set of minimal elements of a partial order `X`. -/
def minSet : Set X := {x : X | IsMin x}

/-- The set of maximal elements of a partial order `X`. -/
def maxSet : Set X := {x : X | IsMax x}

/-- Membership characterization for `IsRDSAOrder.minSet`. -/
@[simp, grind =] lemma mem_minSet_iff {x : X} : x ∈ minSet X ↔ IsMin x := Iff.rfl

/-- Membership characterization for `IsRDSAOrder.maxSet`. -/
@[simp, grind =] lemma mem_maxSet_iff {x : X} : x ∈ maxSet X ↔ IsMax x := Iff.rfl

end IsRDSAOrder

namespace RegularDoubleStoneAlgebra

private theorem primeFilter_chain_le_two {L : Type*} [RegularDoubleStoneAlgebra L]
    {F G H : ModalAlgebra.PrimeFilter L} (hFG : F ≤ G) (hGH : G ≤ H) : F = G ∨ G = H := by
  by_contra hnot
  push Not at hnot
  have ha : ∃ a : L, a ∈ G.val ∧ a ∉ F.val := by
    by_contra hall
    push Not at hall
    exact hnot.1 (le_antisymm hFG hall)
  have hb : ∃ b : L, b ∈ H.val ∧ b ∉ G.val := by
    by_contra hall
    push Not at hall
    exact hnot.2 (le_antisymm hGH hall)
  obtain ⟨a, haG, haF⟩ := ha
  obtain ⟨b, hbH, hbG⟩ := hb
  have htop_a : a ⊔ DoubleStoneAlgebra.dpcompl a ∈ F.val := by
    rw [DoubleStoneAlgebra.sup_dpcompl_eq_top]
    exact F.val.top_mem
  have hdpaF : DoubleStoneAlgebra.dpcompl a ∈ F.val :=
    (Order.PFilter.sup_mem_iff.mp htop_a).resolve_left haF
  have hadpaG : a ⊓ DoubleStoneAlgebra.dpcompl a ∈ G.val := G.val.inf_mem haG (hFG hdpaF)
  have hbpbG : b ⊔ DoubleStoneAlgebra.pcompl b ∈ G.val :=
    G.val.mem_of_le (inf_dpcompl_le_sup_pcompl a b) hadpaG
  have hpbG : DoubleStoneAlgebra.pcompl b ∈ G.val :=
    (Order.PFilter.sup_mem_iff.mp hbpbG).resolve_left hbG
  have hbotH : b ⊓ DoubleStoneAlgebra.pcompl b ∈ H.val := H.val.inf_mem hbH (hGH hpbG)
  rw [DoubleStoneAlgebra.inf_pcompl_eq_bot] at hbotH
  exact H.val.bot_notMem hbotH

/-- Varlet's theorem (forward direction): the prime filter poset of any regular double Stone
algebra is an `IsRDSAOrder` (all chains have length at most two). -/
instance isRDSAOrder_primeFilter (L : Type*) [RegularDoubleStoneAlgebra L] :
    IsRDSAOrder (ModalAlgebra.PrimeFilter L) where
  eq_or_eq_of_le_of_le := primeFilter_chain_le_two
  eq_of_lt_of_lt {F G₁ G₂} h₁ h₂ := by
    have hmax₁ : G₁ = DoubleStoneAlgebra.pfilterMax F := by
      rcases primeFilter_chain_le_two h₁.le (DoubleStoneAlgebra.le_pfilterMax_of_le h₁.le) with
        heq | heq
      · exact False.elim (h₁.ne heq)
      · exact heq
    have hmax₂ : G₂ = DoubleStoneAlgebra.pfilterMax F := by
      rcases primeFilter_chain_le_two h₂.le (DoubleStoneAlgebra.le_pfilterMax_of_le h₂.le) with
        heq | heq
      · exact False.elim (h₂.ne heq)
      · exact heq
    exact hmax₁.trans hmax₂.symm
  eq_of_lt_of_lt' {F₁ F₂ G} h₁ h₂ := by
    have hmin₁ : F₁ = DoubleStoneAlgebra.pfilterMin G := by
      rcases primeFilter_chain_le_two (DoubleStoneAlgebra.pfilterMin_le_of_le h₁.le) h₁.le with
        heq | heq
      · exact heq.symm
      · exact False.elim (h₁.ne heq)
    have hmin₂ : F₂ = DoubleStoneAlgebra.pfilterMin G := by
      rcases primeFilter_chain_le_two (DoubleStoneAlgebra.pfilterMin_le_of_le h₂.le) h₂.le with
        heq | heq
      · exact heq.symm
      · exact False.elim (h₂.ne heq)
    exact hmin₁.trans hmin₂.symm

/-- Varlet's theorem (converse direction): any double Stone algebra whose prime filter poset
has chains of length at most two is a `RegularDoubleStoneAlgebra`. -/
@[instance_reducible]
def ofIsRDSAOrderPrimeFilter {L : Type*} [DoubleStoneAlgebra L]
    (h : IsRDSAOrder (ModalAlgebra.PrimeFilter L)) : RegularDoubleStoneAlgebra L :=
  ofVarlet fun a b ↦ by
    by_contra hnot
    obtain ⟨G₀, hG₀, hadpa, hbpb⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
    let G : ModalAlgebra.PrimeFilter L := ⟨G₀, hG₀⟩
    have haG : a ∈ G.val := G.val.mem_of_le inf_le_left hadpa
    have hdpaG : DoubleStoneAlgebra.dpcompl a ∈ G.val := G.val.mem_of_le inf_le_right hadpa
    have hbG : b ∉ G.val := fun hb ↦ hbpb (G.val.mem_of_le le_sup_left hb)
    have hpbG : DoubleStoneAlgebra.pcompl b ∉ G.val :=
        fun hpb ↦ hbpb (G.val.mem_of_le le_sup_right hpb)
    have hFG : DoubleStoneAlgebra.pfilterMin G ≠ G := by
      intro heq
      have hddpa : DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl a) ∈ G.val := by
        rw [← DoubleStoneAlgebra.mem_pfilterMin_iff, heq]
        exact haG
      have hbot : DoubleStoneAlgebra.dpcompl a ⊓
          DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl a) ∈ G.val :=
              G.val.inf_mem hdpaG hddpa
      rw [DoubleStoneAlgebra.dpcompl_inf_dpcompl_dpcompl] at hbot
      exact G.val.bot_notMem hbot
    have hGH : G ≠ DoubleStoneAlgebra.pfilterMax G := by
      intro heq
      have htop : DoubleStoneAlgebra.pcompl b ⊔
          DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl b) ∈ G.val := by
        rw [DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl]
        exact G.val.top_mem
      have hppb : DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl b) ∈ G.val :=
        (Order.PFilter.sup_mem_iff.mp htop).resolve_left hpbG
      have hb_max : b ∈ (DoubleStoneAlgebra.pfilterMax G).val := hppb
      rw [← heq] at hb_max
      exact hbG hb_max
    rcases h.eq_or_eq_of_le_of_le (DoubleStoneAlgebra.pfilterMin_le G)
      (DoubleStoneAlgebra.le_pfilterMax G) with heq | heq
    · exact hFG heq
    · exact hGH heq

end RegularDoubleStoneAlgebra

/-! ### Discrete duality for regular double Stone algebras and RDSA posets -/

namespace UpperSet

section Operators

variable {X : Type*} [Preorder X]

/-- Pointwise pseudocomplement of an upper set $Y \subseteq X$:
$Y^* = \{y \in X \mid \forall z \ge y,\; z \notin Y\}$. -/
def pcomplSet (Y : Set X) : Set X := {y | ∀ z, y ≤ z → z ∉ Y}

/-- Definitional unfolding of `UpperSet.pcomplSet`. -/
lemma pcomplSet_def (Y : Set X) : pcomplSet Y = {y | ∀ z, y ≤ z → z ∉ Y} := rfl

/-- Membership characterization for `UpperSet.pcomplSet`. -/
@[simp, grind =] lemma mem_pcomplSet_iff {Y : Set X} {y : X} :
    y ∈ pcomplSet Y ↔ ∀ z, y ≤ z → z ∉ Y := Iff.rfl

/-- Pointwise dual pseudocomplement of an upper set $Y \subseteq X$:
$Y^+ = \{y \in X \mid \exists z \le y,\; z \notin Y\}$. -/
def dpcomplSet (Y : Set X) : Set X := {y | ∃ z ≤ y, z ∉ Y}

/-- Definitional unfolding of `UpperSet.dpcomplSet`. -/
lemma dpcomplSet_def (Y : Set X) : dpcomplSet Y = {y | ∃ z ≤ y, z ∉ Y} := rfl

/-- Membership characterization for `UpperSet.dpcomplSet`. -/
@[simp, grind =] lemma mem_dpcomplSet_iff {Y : Set X} {y : X} :
    y ∈ dpcomplSet Y ↔ ∃ z ≤ y, z ∉ Y := Iff.rfl

/-- `UpperSet.pcomplSet Y` is always an upper set on any preorder `X`. -/
lemma isUpperSet_pcomplSet (Y : Set X) : IsUpperSet (pcomplSet Y) :=
  fun _ _ hxy hy z hyz ↦ hy z (hxy.trans hyz)

/-- `UpperSet.dpcomplSet Y` is always an upper set on any preorder `X`. -/
lemma isUpperSet_dpcomplSet (Y : Set X) : IsUpperSet (dpcomplSet Y) :=
  fun _ _ hxy ⟨z, hzy, hzY⟩ ↦ ⟨z, hzy.trans hxy, hzY⟩

end Operators

section RDSAUpperSets

variable {X : Type*} [PartialOrder X] [IsRDSAOrder X]

/-- On an RDSA poset, the pseudocomplement `pcomplSet Y` of an upper set `Y` coincides with the
complement of the lower closure of `IsRDSAOrder.maxSet X ∩ Y`. -/
theorem pcomplSet_eq_compl_lowerClosure {Y : Set X} (hY : IsUpperSet Y) :
    pcomplSet Y = (lowerClosure (IsRDSAOrder.maxSet X ∩ Y) : Set X)ᶜ := by
  ext y
  simp only [mem_pcomplSet_iff, Set.mem_compl_iff, SetLike.mem_coe, mem_lowerClosure,
    Set.mem_inter_iff, IsRDSAOrder.mem_maxSet_iff, not_exists]
  refine ⟨fun h z ⟨⟨hzmax, hzY⟩, hyz⟩ ↦ h z hyz hzY, fun h z hyz hzY ↦ ?_⟩
  obtain ⟨m, hmmax, hzm⟩ := IsRDSAOrder.exists_max_ge z
  exact h m ⟨⟨hmmax, hY hzm hzY⟩, hyz.trans hzm⟩

/-- On an RDSA poset, the dual pseudocomplement `dpcomplSet Y` of an upper set `Y` coincides with
the complement of the upper closure of `IsRDSAOrder.minSet X ∩ Y`. -/
theorem dpcomplSet_eq_compl_upperClosure {Y : Set X} (hY : IsUpperSet Y) :
    dpcomplSet Y = (upperClosure (IsRDSAOrder.minSet X ∩ Y) : Set X)ᶜ := by
  ext y
  simp only [mem_dpcomplSet_iff, Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure,
    Set.mem_inter_iff, IsRDSAOrder.mem_minSet_iff, not_exists]
  refine ⟨fun ⟨z, hzy, hzY⟩ m ⟨⟨hmmin, hmY⟩, hmy⟩ ↦ hzY (hY ?_ hmY), fun h ↦ ?_⟩
  · by_cases hmy_eq : m = y
    · exact hmmin (hmy_eq ▸ hzy)
    · by_cases hzy_eq : z = y
      · exact hzy_eq ▸ hmy
      · exact (IsRDSAOrder.eq_of_lt_of_lt' (lt_of_le_of_ne hmy hmy_eq)
          (lt_of_le_of_ne hzy hzy_eq)).le
  · obtain ⟨m, hmmin, hmy⟩ := IsRDSAOrder.exists_min_le y
    exact ⟨m, hmy, fun hmY ↦ h m ⟨⟨hmmin, hmY⟩, hmy⟩⟩

/-- The lattice `(UpperSet X)ᵒᵈ` of upper sets of an RDSA poset `X` ordered by set inclusion is a
`RegularDoubleStoneAlgebra` with `pcompl Y = {y | ∀ z, y ≤ z → z ∉ Y}` and
`dpcompl Y = {y | ∃ z ≤ y, z ∉ Y}`. -/
instance instRegularDoubleStoneAlgebra : RegularDoubleStoneAlgebra (UpperSet X)ᵒᵈ where
  pcompl Y :=
    OrderDual.toDual
      ⟨pcomplSet ((OrderDual.ofDual Y : UpperSet X) : Set X), isUpperSet_pcomplSet _⟩
  dpcompl Y :=
    OrderDual.toDual
      ⟨dpcomplSet ((OrderDual.ofDual Y : UpperSet X) : Set X), isUpperSet_dpcomplSet _⟩
  le_pcompl_iff Y Z := by
    let S (W : (UpperSet X)ᵒᵈ) : Set X := ((OrderDual.ofDual W : UpperSet X) : Set X)
    have hrhs : (Z ⊓ Y = ⊥) ↔ S Z ∩ S Y = ∅ := by
      rw [← OrderDual.ofDual_inj]; exact SetLike.coe_set_eq.symm
    change S Z ⊆ pcomplSet (S Y) ↔ Z ⊓ Y = ⊥
    rw [hrhs, Set.eq_empty_iff_forall_notMem]
    refine ⟨fun h x hx ↦ h hx.1 x le_rfl hx.2, fun h y hy z hyz hzY ↦ ?_⟩
    exact h z ⟨(OrderDual.ofDual Z : UpperSet X).upper hyz hy, hzY⟩
  dpcompl_le_iff Y Z := by
    let S (W : (UpperSet X)ᵒᵈ) : Set X := ((OrderDual.ofDual W : UpperSet X) : Set X)
    have hrhs : (Z ⊔ Y = ⊤) ↔ S Z ∪ S Y = Set.univ := by
      rw [← OrderDual.ofDual_inj]; exact SetLike.coe_set_eq.symm
    change dpcomplSet (S Y) ⊆ S Z ↔ Z ⊔ Y = ⊤
    rw [hrhs, Set.eq_univ_iff_forall]
    refine ⟨fun h x ↦ ?_, fun h y ⟨z, hzy, hzY⟩ ↦ ?_⟩
    · by_cases hxY : x ∈ S Y
      · exact Or.inr hxY
      · exact Or.inl (h ⟨x, le_rfl, hxY⟩)
    · rcases h z with hzZ | hzY'
      · exact (OrderDual.ofDual Z : UpperSet X).upper hzy hzZ
      · exact False.elim (hzY hzY')
  pcompl_sup_pcompl_pcompl Y := by
    apply OrderDual.ofDual.injective; ext y
    let SY : Set X := ((OrderDual.ofDual Y : UpperSet X) : Set X)
    change y ∈ pcomplSet SY ∪ pcomplSet (pcomplSet SY) ↔ True
    refine iff_true_intro ?_
    by_cases hy : ∀ z, y ≤ z → z ∉ SY
    · exact Or.inl hy
    · push Not at hy
      obtain ⟨z₀, hyz₀, hz₀Y⟩ := hy
      refine Or.inr fun z hyz hzp ↦ ?_
      rcases IsRDSAOrder.chain_le_two y z₀ with hmax | huniq
      · exact hzp z le_rfl ((OrderDual.ofDual Y : UpperSet X).upper (hmax hyz₀ ▸ hyz) hz₀Y)
      · have hzz₀ : z = z₀ := huniq z (lt_of_le_of_ne hyz fun h ↦ by
          subst h; exact hzp z₀ hyz₀ hz₀Y)
        exact hzp z₀ (hzz₀ ▸ le_rfl) hz₀Y
  dpcompl_inf_dpcompl_dpcompl Y := by
    apply OrderDual.ofDual.injective; ext y
    let SY : Set X := ((OrderDual.ofDual Y : UpperSet X) : Set X)
    change y ∈ dpcomplSet SY ∩ dpcomplSet (dpcomplSet SY) ↔ False
    refine iff_false_intro ?_
    rintro ⟨⟨z₁, hz₁y, hz₁Y⟩, ⟨z₂, hz₂y, hz₂dp⟩⟩
    have hz₂_all : ∀ w ≤ z₂, w ∈ SY := fun w hwz₂ ↦ by_contra fun hwY ↦ hz₂dp ⟨w, hwz₂, hwY⟩
    by_cases hz₁y_eq : z₁ = y
    · subst hz₁y_eq
      exact hz₁Y ((OrderDual.ofDual Y : UpperSet X).upper hz₂y (hz₂_all z₂ le_rfl))
    · have hz₁z₂ : z₁ ≤ z₂ := by
        by_cases hz₂y_eq : z₂ = y
        · exact hz₂y_eq ▸ hz₁y
        · exact (IsRDSAOrder.eq_of_lt_of_lt' (lt_of_le_of_ne hz₁y hz₁y_eq)
            (lt_of_le_of_ne hz₂y hz₂y_eq)).le
      exact hz₁Y (hz₂_all z₁ hz₁z₂)
  pcompl_eq_and_dpcompl_eq_imp_eq {Y₁ Y₂} hp hdp := by
    let S (W : (UpperSet X)ᵒᵈ) : Set X := ((OrderDual.ofDual W : UpperSet X) : Set X)
    have hp' : ∀ y : X, (∀ z, y ≤ z → z ∉ S Y₁) ↔ (∀ z, y ≤ z → z ∉ S Y₂) := fun y ↦
      Set.ext_iff.mp (congrArg S hp) y
    have hdp' : ∀ y : X, (∃ z ≤ y, z ∉ S Y₁) ↔ (∃ z ≤ y, z ∉ S Y₂) := fun y ↦
      Set.ext_iff.mp (congrArg S hdp) y
    have hsub : ∀ A B : (UpperSet X)ᵒᵈ,
        (∀ y : X, (∀ z, y ≤ z → z ∉ S A) ↔ (∀ z, y ≤ z → z ∉ S B)) →
        (∀ y : X, (∃ z ≤ y, z ∉ S A) ↔ (∃ z ≤ y, z ∉ S B)) → S A ⊆ S B := by
      intro A B hpAB hdpAB x hxA
      by_cases hmin : IsMin x
      · by_contra hxB
        obtain ⟨z, hzx, hzA⟩ := (hdpAB x).mpr ⟨x, le_rfl, hxB⟩
        exact hzA ((OrderDual.ofDual A : UpperSet X).upper (hmin hzx) hxA)
      · simp only [IsMin, not_forall] at hmin
        obtain ⟨w, hwx, hxw⟩ := hmin
        have hmax : IsMax x := fun z hxz ↦ by
          rcases IsRDSAOrder.eq_or_eq_of_le_of_le hwx hxz with rfl | rfl
          · exact False.elim (hxw le_rfl)
          · exact le_rfl
        have hnotB : ¬ ∀ z, x ≤ z → z ∉ S B := fun hall ↦ (hpAB x).mpr hall x le_rfl hxA
        push Not at hnotB
        obtain ⟨z, hxz, hzB⟩ := hnotB
        exact (OrderDual.ofDual B : UpperSet X).upper (hmax hxz) hzB
    apply OrderDual.ofDual.injective
    exact UpperSet.ext (Set.Subset.antisymm (hsub Y₁ Y₂ hp' hdp')
      (hsub Y₂ Y₁ (fun y ↦ (hp' y).symm) (fun y ↦ (hdp' y).symm)))

/-- Carrier set of `DoubleStoneAlgebra.pcompl Y` in `(UpperSet X)ᵒᵈ`. -/
@[simp, grind =] lemma coe_ofDual_pcompl (Y : (UpperSet X)ᵒᵈ) :
    ((OrderDual.ofDual (DoubleStoneAlgebra.pcompl (L := (UpperSet X)ᵒᵈ) Y) : UpperSet X) :
      Set X) = pcomplSet ((OrderDual.ofDual Y : UpperSet X) : Set X) :=
  rfl

/-- Carrier set of `DoubleStoneAlgebra.dpcompl Y` in `(UpperSet X)ᵒᵈ`. -/
@[simp, grind =] lemma coe_ofDual_dpcompl (Y : (UpperSet X)ᵒᵈ) :
    ((OrderDual.ofDual (DoubleStoneAlgebra.dpcompl (L := (UpperSet X)ᵒᵈ) Y) : UpperSet X) :
      Set X) = dpcomplSet ((OrderDual.ofDual Y : UpperSet X) : Set X) :=
  rfl

end RDSAUpperSets

end UpperSet

namespace RegularDoubleStoneAlgebra

section StoneDuality

variable (L : Type*) [RegularDoubleStoneAlgebra L]

/-- Stone representation homomorphism embedding a regular double Stone algebra $L$ into the
upper-set RDSA `(UpperSet (ModalAlgebra.PrimeFilter L))ᵒᵈ` via $a \mapsto \{P \mid a \in P\}$. -/
def stoneDoubleStoneHom : DoubleStoneHom L (UpperSet (ModalAlgebra.PrimeFilter L))ᵒᵈ where
  toFun a :=
    OrderDual.toDual
      ⟨{P : ModalAlgebra.PrimeFilter L | a ∈ P.val}, fun _ _ hPQ haP ↦ hPQ haP⟩
  map_sup' a b := by
    apply OrderDual.ofDual.injective
    ext P
    exact Order.PFilter.sup_mem_iff
  map_inf' a b := by
    apply OrderDual.ofDual.injective
    ext P
    exact P.val.inf_mem_iff
  map_top' := by
    apply OrderDual.ofDual.injective
    ext P
    exact iff_true_intro P.val.top_mem
  map_bot' := by
    apply OrderDual.ofDual.injective
    ext P
    exact iff_false_intro P.val.bot_notMem
  map_pcompl' a := by
    apply OrderDual.ofDual.injective
    ext P
    change DoubleStoneAlgebra.pcompl a ∈ P.val ↔
      ∀ Q : ModalAlgebra.PrimeFilter L, P ≤ Q → a ∉ Q.val
    refine ⟨fun hpa Q hPQ haQ ↦ ?_, fun h ↦ ?_⟩
    · have hbot : a ⊓ DoubleStoneAlgebra.pcompl a ∈ Q.val := Q.val.inf_mem haQ (hPQ hpa)
      rw [DoubleStoneAlgebra.inf_pcompl_eq_bot] at hbot
      exact Q.val.bot_notMem hbot
    · have ha_max : a ∉ (DoubleStoneAlgebra.pfilterMax P).val :=
        h (DoubleStoneAlgebra.pfilterMax P) (DoubleStoneAlgebra.le_pfilterMax P)
      rw [DoubleStoneAlgebra.mem_pfilterMax_iff] at ha_max
      have htop : DoubleStoneAlgebra.pcompl a ⊔
          DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a) ∈ P.val := by
        rw [DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl]
        exact P.val.top_mem
      exact (Order.PFilter.sup_mem_iff.mp htop).resolve_right ha_max
  map_dpcompl' a := by
    apply OrderDual.ofDual.injective
    ext P
    change DoubleStoneAlgebra.dpcompl a ∈ P.val ↔
      ∃ Q : ModalAlgebra.PrimeFilter L, Q ≤ P ∧ a ∉ Q.val
    refine ⟨fun hdpa ↦ ?_, fun ⟨Q, hQP, haQ⟩ ↦ ?_⟩
    · refine ⟨DoubleStoneAlgebra.pfilterMin P, DoubleStoneAlgebra.pfilterMin_le P, fun ha_min ↦ ?_⟩
      rw [DoubleStoneAlgebra.mem_pfilterMin_iff] at ha_min
      have hbot : DoubleStoneAlgebra.dpcompl a ⊓
          DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl a) ∈ P.val :=
              P.val.inf_mem hdpa ha_min
      rw [DoubleStoneAlgebra.dpcompl_inf_dpcompl_dpcompl] at hbot
      exact P.val.bot_notMem hbot
    · have htop : a ⊔ DoubleStoneAlgebra.dpcompl a ∈ Q.val := by
        rw [DoubleStoneAlgebra.sup_dpcompl_eq_top]
        exact Q.val.top_mem
      exact hQP ((Order.PFilter.sup_mem_iff.mp htop).resolve_left haQ)

variable {L}

/-- Membership characterization for `RegularDoubleStoneAlgebra.stoneDoubleStoneHom L a`. -/
@[simp, grind =]
lemma mem_ofDual_stoneDoubleStoneHom_iff {a : L} {P : ModalAlgebra.PrimeFilter L} :
    P ∈ (OrderDual.ofDual (stoneDoubleStoneHom L a) : UpperSet (ModalAlgebra.PrimeFilter L)) ↔
      a ∈ P.val := Iff.rfl

/-- `RegularDoubleStoneAlgebra.stoneDoubleStoneHom L` preserves and reflects the lattice
order. -/
@[simp, grind =]
theorem stoneDoubleStoneHom_le_iff {a b : L} :
    stoneDoubleStoneHom L a ≤ stoneDoubleStoneHom L b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab P haP ↦ P.val.mem_of_le hab haP⟩
  by_contra hnot
  obtain ⟨P₀, hP₀, haP, hbP⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact hbP (@hab ⟨P₀, hP₀⟩ haP)

variable (L) in
/-- Stone representation theorem for regular double Stone algebras:
`stoneDoubleStoneHom L` is an injective double Stone homomorphism into
`(UpperSet (ModalAlgebra.PrimeFilter L))ᵒᵈ`. -/
theorem stoneDoubleStoneHom_injective : Function.Injective (stoneDoubleStoneHom L) :=
  fun _ _ h ↦ le_antisymm (stoneDoubleStoneHom_le_iff.mp h.le) (stoneDoubleStoneHom_le_iff.mp h.ge)

end StoneDuality

end RegularDoubleStoneAlgebra

namespace IsRDSAOrder

/-- Canonical order embedding of a partial order `X` into `ModalAlgebra.PrimeFilter (UpperSet X)ᵒᵈ`
sending $x \in X$ to the principal prime filter $\{A \mid x \in A\}$. -/
def principalPrimeFilterEmbedding (X : Type*) [PartialOrder X] :
    X ↪o ModalAlgebra.PrimeFilter (UpperSet X)ᵒᵈ where
  toFun x :=
    { val :=
        { dual :=
            { carrier :=
                OrderDual.ofDual ⁻¹' {A : (UpperSet X)ᵒᵈ | x ∈ (OrderDual.ofDual A : UpperSet X)}
              lower' := fun {A B} hAB hA ↦ (OrderDual.ofDual_le_ofDual.mpr hAB) hA
              nonempty' := ⟨OrderDual.toDual ⊤, trivial⟩
              directed' := fun A hA B hB ↦
                ⟨A ⊔ B, ⟨hA, hB⟩, le_sup_left, le_sup_right⟩ } }
      property := by
        rw [Order.PFilter.isPrime_iff]
        refine ⟨fun A B hAB hA hB ↦ hA (hAB hB), ⟨⊥, id⟩, ?_⟩
        intro A hA B hB
        refine ⟨A ⊔ B, ?_, le_sup_left, le_sup_right⟩
        change ¬ x ∈ (OrderDual.ofDual (A ⊔ B) : UpperSet X)
        intro hab
        rcases hab with ha | hb
        · exact hA ha
        · exact hB hb }
  inj' x y hxy := by
    have hle : ∀ u v : X,
        (∀ A : (UpperSet X)ᵒᵈ, x ∈ (OrderDual.ofDual A : UpperSet X) →
          y ∈ (OrderDual.ofDual A : UpperSet X)) → x ≤ y := by
      intro _ _ huv
      exact huv (OrderDual.toDual (UpperSet.Ici x)) le_rfl
    have hle' : ∀ u v : X,
        (∀ A : (UpperSet X)ᵒᵈ, y ∈ (OrderDual.ofDual A : UpperSet X) →
          x ∈ (OrderDual.ofDual A : UpperSet X)) → y ≤ x := by
      intro _ _ huv
      exact huv (OrderDual.toDual (UpperSet.Ici y)) le_rfl
    exact le_antisymm (hle x y fun A hA ↦ hxy.le hA) (hle' x y fun A hA ↦ hxy.ge hA)
  map_rel_iff' {x y} := by
    refine ⟨fun hxy ↦ ?_, fun hxy A hA ↦ (OrderDual.ofDual A : UpperSet X).upper hxy hA⟩
    exact @hxy (OrderDual.toDual (UpperSet.Ici x)) le_rfl

/-- Membership characterization for `IsRDSAOrder.principalPrimeFilterEmbedding`. -/
@[simp, grind =]
lemma mem_principalPrimeFilterEmbedding_iff {X : Type*} [PartialOrder X] {x : X}
    {A : (UpperSet X)ᵒᵈ} :
    A ∈ (principalPrimeFilterEmbedding X x).val ↔ x ∈ (OrderDual.ofDual A : UpperSet X) := Iff.rfl

end IsRDSAOrder

/-! ### Nontrivial positive and negative separating models -/

section SeparatingWitnesses

/-- The two-element Boolean algebra `Bool` is a regular double Stone algebra with
$a^* = a^+ = \neg a$. -/
instance Bool.instRegularDoubleStoneAlgebra : RegularDoubleStoneAlgebra Bool where
  pcompl x := !x
  dpcompl x := !x
  le_pcompl_iff a b := by cases a <;> cases b <;> decide
  dpcompl_le_iff a b := by cases a <;> cases b <;> decide
  pcompl_sup_pcompl_pcompl a := by cases a <;> decide
  dpcompl_inf_dpcompl_dpcompl a := by cases a <;> decide
  pcompl_eq_and_dpcompl_eq_imp_eq {a b} := by cases a <;> cases b <;> decide

/-- Pseudocomplement on `KleeneThreeChain` ($\mathcal{L}_3 = \{0 < m < 1\}$):
$0^* = 1$ and $m^* = 1^* = 0$. -/
def KleeneThreeChain.pcompl : KleeneThreeChain → KleeneThreeChain
  | .bot => .top
  | .mid => .bot
  | .top => .bot

/-- Dual pseudocomplement on `KleeneThreeChain` ($\mathcal{L}_3 = \{0 < m < 1\}$):
$0^+ = m^+ = 1$ and $1^+ = 0$. -/
def KleeneThreeChain.dpcompl : KleeneThreeChain → KleeneThreeChain
  | .bot => .top
  | .mid => .top
  | .top => .bot

/-- The three-element Kleene chain `KleeneThreeChain` is a regular double Stone algebra that is
not a Boolean algebra (`KleeneThreeChain.isEmpty_booleanAlgebra`). -/
instance KleeneThreeChain.instRegularDoubleStoneAlgebra :
    RegularDoubleStoneAlgebra KleeneThreeChain where
  pcompl := KleeneThreeChain.pcompl
  dpcompl := KleeneThreeChain.dpcompl
  le_pcompl_iff a b := by cases a <;> cases b <;> decide
  dpcompl_le_iff a b := by cases a <;> cases b <;> decide
  pcompl_sup_pcompl_pcompl a := by cases a <;> decide
  dpcompl_inf_dpcompl_dpcompl a := by cases a <;> decide
  pcompl_eq_and_dpcompl_eq_imp_eq {a b} := by cases a <;> cases b <;> decide

/-- Nontrivial regular double Stone algebra witness that admits no `BooleanAlgebra` structure. -/
theorem RegularDoubleStoneAlgebra.exists_nontrivial_non_boolean :
    ∃ (L : Type) (_ : Nontrivial L) (_ : RegularDoubleStoneAlgebra L),
      IsEmpty (BooleanAlgebra L) :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, KleeneThreeChain.isEmpty_booleanAlgebra⟩

/-- The four-element chain $\mathcal{L}_4 = \{0 < m_1 < m_2 < 1\}$, which forms a double Stone
algebra that fails Moisil's regularity axiom since $m_1^* = m_2^* = 0$ and $m_1^+ = m_2^+ = 1$. -/
inductive FourElementChain : Type
  /-- Bottom element $0$ of $\mathcal{L}_4$. -/
  | bot : FourElementChain
  /-- Lower interior element $m_1$ of $\mathcal{L}_4$. -/
  | mid₁ : FourElementChain
  /-- Upper interior element $m_2$ of $\mathcal{L}_4$. -/
  | mid₂ : FourElementChain
  /-- Top element $1$ of $\mathcal{L}_4$. -/
  | top : FourElementChain
  deriving DecidableEq

namespace FourElementChain

/-- Numerical rank embedding `FourElementChain` into `ℕ` (`0, 1, 2, 3`). -/
def toNat : FourElementChain → ℕ
  | .bot => 0
  | .mid₁ => 1
  | .mid₂ => 2
  | .top => 3

/-- The numerical ranking `FourElementChain.toNat` is injective. -/
lemma toNat_injective : Function.Injective toNat := by
  intro x y
  cases x <;> cases y <;> decide

/-- Join operation on `FourElementChain`. -/
def sup : FourElementChain → FourElementChain → FourElementChain
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .mid₁, .mid₁ => .mid₁
  | .mid₁, .mid₂ => .mid₂
  | .mid₂, .mid₁ => .mid₂
  | .mid₂, .mid₂ => .mid₂

/-- Meet operation on `FourElementChain`. -/
def inf : FourElementChain → FourElementChain → FourElementChain
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .mid₁, .mid₁ => .mid₁
  | .mid₁, .mid₂ => .mid₁
  | .mid₂, .mid₁ => .mid₁
  | .mid₂, .mid₂ => .mid₂

/-- Pseudocomplement on `FourElementChain`: $0^* = 1$ and $m_1^* = m_2^* = 1^* = 0$. -/
def pcompl : FourElementChain → FourElementChain
  | .bot => .top
  | .mid₁ => .bot
  | .mid₂ => .bot
  | .top => .bot

/-- Dual pseudocomplement on `FourElementChain`: $0^+ = m_1^+ = m_2^+ = 1$ and $1^+ = 0$. -/
def dpcompl : FourElementChain → FourElementChain
  | .bot => .top
  | .mid₁ => .top
  | .mid₂ => .top
  | .top => .bot

/-- Linear order on `FourElementChain` induced by $0 < m_1 < m_2 < 1$. -/
instance instLinearOrder : LinearOrder FourElementChain where
  le x y := toNat x ≤ toNat y
  lt x y := toNat x < toNat y
  le_refl x := Nat.le_refl (toNat x)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide
  le_antisymm x y h₁ h₂ := toNat_injective (Nat.le_antisymm h₁ h₂)
  le_total x y := Nat.le_total (toNat x) (toNat y)
  toDecidableLE x y := Nat.decLe (toNat x) (toNat y)
  toDecidableEq := inferInstance
  toDecidableLT x y := Nat.decLt (toNat x) (toNat y)
  max := sup
  min := inf
  max_def x y := by cases x <;> cases y <;> rfl
  min_def x y := by cases x <;> cases y <;> rfl

/-- Bounded order on `FourElementChain`. -/
instance instBoundedOrder : BoundedOrder FourElementChain where
  top := .top
  bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- `FourElementChain` is a nontrivial carrier. -/
instance instNontrivial : Nontrivial FourElementChain :=
  ⟨⟨.bot, .top, by decide⟩⟩

/-- Default inhabitant `FourElementChain.bot`. -/
instance instInhabited : Inhabited FourElementChain := ⟨.bot⟩

/-- Finite enumeration of `FourElementChain`. -/
instance instFintype : Fintype FourElementChain where
  elems := {.bot, .mid₁, .mid₂, .top}
  complete x := by cases x <;> simp

/-- `FourElementChain` is a double Stone algebra. -/
instance instDoubleStoneAlgebra : DoubleStoneAlgebra FourElementChain where
  pcompl := pcompl
  dpcompl := dpcompl
  le_pcompl_iff a b := by cases a <;> cases b <;> decide
  dpcompl_le_iff a b := by cases a <;> cases b <;> decide
  pcompl_sup_pcompl_pcompl a := by cases a <;> decide
  dpcompl_inf_dpcompl_dpcompl a := by cases a <;> decide

/-- `FourElementChain` with its linear chain order cannot carry a `RegularDoubleStoneAlgebra`
structure, since `mid₁ ≠ mid₂` while `pcompl mid₁ = pcompl mid₂` and
`dpcompl mid₁ = dpcompl mid₂`. -/
theorem not_regular (h : RegularDoubleStoneAlgebra FourElementChain)
    (hlat : h.toDistribLattice = FourElementChain.instDoubleStoneAlgebra.toDistribLattice) :
    False := by
  have hd : h.toDoubleStoneAlgebra = FourElementChain.instDoubleStoneAlgebra :=
    DoubleStoneAlgebra.ext hlat
  have hp : @DoubleStoneAlgebra.pcompl FourElementChain h.toDoubleStoneAlgebra .mid₁ =
      @DoubleStoneAlgebra.pcompl FourElementChain h.toDoubleStoneAlgebra .mid₂ := by
    rw [hd]; rfl
  have hdp : @DoubleStoneAlgebra.dpcompl FourElementChain h.toDoubleStoneAlgebra .mid₁ =
      @DoubleStoneAlgebra.dpcompl FourElementChain h.toDoubleStoneAlgebra .mid₂ := by
    rw [hd]; rfl
  cases @RegularDoubleStoneAlgebra.pcompl_eq_and_dpcompl_eq_imp_eq FourElementChain h
    .mid₁ .mid₂ hp hdp

end FourElementChain

/-- Nontrivial separating witness: there exists a nontrivial double Stone algebra whose underlying
distributive lattice admits no compatible `RegularDoubleStoneAlgebra` structure. -/
theorem DoubleStoneAlgebra.exists_doubleStoneAlgebra_not_regular :
    ∃ (L : Type) (_ : Nontrivial L) (inst : DoubleStoneAlgebra L),
      ∀ h : RegularDoubleStoneAlgebra L, h.toDistribLattice ≠ inst.toDistribLattice :=
  ⟨FourElementChain, inferInstance, FourElementChain.instDoubleStoneAlgebra,
    fun h hlat ↦ FourElementChain.not_regular h hlat⟩

end SeparatingWitnesses
