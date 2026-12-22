module

public import PaperLib.Algebra.Coalgebra.Comodule.End
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Essential and Closed Subcomodules, Closures, and Continuous Comodules

Lattice-theoretic theory of essential subcomodules, relative essential extensions, closed
subcomodules, closures, closed complements, and the CS/quasi-continuous/continuous hierarchy for
right comodules over coalgebras, with strict separation witnesses over `ℤ`.

## Main declarations

* `TauCeti.Subcomodule.IsEssential`, `TauCeti.Subcomodule.IsEssentialIn`,
  `TauCeti.Subcomodule.IsClosed`, `TauCeti.Subcomodule.IsClosureOf`,
  `TauCeti.Subcomodule.IsSummand`: essential, relative-essential, closed, closure, and summand
  predicates on subcomodules.
* `TauCeti.Subcomodule.subcomoduleOrderIso`, `TauCeti.Subcomodule.isEssentialIn_iff_comap_subtype`,
  `TauCeti.Subcomodule.IsEssentialIn.trans`, `TauCeti.Subcomodule.exists_isClosureOf`,
  `TauCeti.Subcomodule.exists_isClosed_disjoint_and_isEssential_sup`,
  `TauCeti.Subcomodule.exists_isClosed_pair_of_disjoint`: restriction order-isomorphism,
  transitivity, Zorn closures, closed complements, and Tuganbaev's closed enlargement theorem.
* `TauCeti.Subcomodule.instIsModularLattice`, `TauCeti.Subcomodule.isSummand_comap_subtype_iff`,
  `TauCeti.Subcomodule.IsSummand.isClosed`: modularity, relative summands, and closedness.
* `TauCeti.Comodule.HasCM1`, `TauCeti.Comodule.HasCM2`, `TauCeti.Comodule.HasCM3`,
  `TauCeti.Comodule.IsCSComodule`, `TauCeti.Comodule.IsQuasiContinuousComodule`,
  `TauCeti.Comodule.IsContinuousComodule`, `TauCeti.Comodule.IsUniformComodule`: extending,
  quasi-continuous, continuous, and uniform comodules, `isCSComodule_iff_forall_isClosed_isSummand`,
  equivalence invariance, summand permanence, and
  `IsQuasiContinuousComodule.exists_isIdempotentElem_extends`.
* `TauCeti.Subcomodule.selfCoalgOrderIso`, `TauCeti.Comodule.isContinuousComodule_rat`,
  `TauCeti.Comodule.not_isCompletelyReducible_rat`,
  `TauCeti.Comodule.isQuasiContinuousComodule_int`, `TauCeti.Comodule.not_isContinuousComodule_int`,
  `TauCeti.Comodule.isCSComodule_zmod2_prod_zmod4`,
  `TauCeti.Comodule.not_isQuasiContinuousComodule_zmod2_prod_zmod4`,
  `TauCeti.Comodule.not_isCSComodule_zmod2_prod_zmod8`: self-coalgebra identification and strict
  hierarchy separations over `ℤ`.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

/-! ### 1. Essential, Closed, Closure, Summand, and Uniform Predicates -/

namespace TauCeti.Subcomodule

section PredicatesSemiring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- A subcomodule `N` of `M` is **essential** in `M` when every nonzero subcomodule `L` of `M`
satisfies `L.toSubmodule ⊓ N.toSubmodule ≠ ⊥`. -/
def IsEssential (N : Subcomodule R C M) : Prop :=
  ∀ L : Subcomodule R C M, L ≠ ⊥ → (L.toSubmodule ⊓ N.toSubmodule) ≠ ⊥

theorem isEssential_def (N : Subcomodule R C M) :
    N.IsEssential = (∀ L : Subcomodule R C M, L ≠ ⊥ → (L.toSubmodule ⊓ N.toSubmodule) ≠ ⊥) := rfl

@[grind =] theorem isEssential_iff {N : Subcomodule R C M} :
    N.IsEssential ↔ ∀ L : Subcomodule R C M, L ≠ ⊥ → (L.toSubmodule ⊓ N.toSubmodule) ≠ ⊥ := Iff.rfl

theorem isEssential_iff_eq_bot {N : Subcomodule R C M} :
    N.IsEssential ↔ ∀ L : Subcomodule R C M, L.toSubmodule ⊓ N.toSubmodule = ⊥ → L = ⊥ :=
  ⟨fun h L hLN ↦ by_contra fun hL ↦ h L hL hLN, fun h L hL hLN ↦ hL (h L hLN)⟩

@[simp] theorem isEssential_top : (⊤ : Subcomodule R C M).IsEssential := fun L hL ↦ by
  rwa [top_toSubmodule, inf_top_eq, ne_eq, toSubmodule_eq_bot]

@[simp] theorem isEssential_bot_iff : (⊥ : Subcomodule R C M).IsEssential ↔ Subsingleton M := by
  rw [isEssential_iff_eq_bot]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun hSub L _ ↦ ext fun m ↦ ?_⟩
  · have htop : (⊤ : Subcomodule R C M) = ⊥ := h ⊤ (by simp)
    exact (mem_bot.mp (htop ▸ mem_top x)).trans (mem_bot.mp (htop ▸ mem_top y)).symm
  · rw [mem_bot]; exact ⟨fun _ ↦ hSub.elim m 0, fun hm ↦ hm ▸ zero_mem L⟩

/-- Any subcomodule containing an essential subcomodule is itself essential. -/
theorem IsEssential.mono {K N : Subcomodule R C M} (hK : K.IsEssential) (hKN : K ≤ N) :
    N.IsEssential :=
  isEssential_iff_eq_bot.mpr fun L hLN ↦ isEssential_iff_eq_bot.mp hK L
    (le_bot_iff.mp (hLN ▸ inf_le_inf_left L.toSubmodule (toSubmodule_le_toSubmodule.mpr hKN)))

/-- A subcomodule `K` is **relatively essential** in `N` inside `M` when `K ≤ N` and every nonzero
subcomodule `L ≤ N` satisfies `L.toSubmodule ⊓ K.toSubmodule ≠ ⊥`. -/
def IsEssentialIn (K N : Subcomodule R C M) : Prop :=
  K ≤ N ∧ ∀ L : Subcomodule R C M, L ≤ N → L ≠ ⊥ → (L.toSubmodule ⊓ K.toSubmodule) ≠ ⊥

theorem isEssentialIn_def (K N : Subcomodule R C M) : K.IsEssentialIn N =
    (K ≤ N ∧ ∀ L : Subcomodule R C M, L ≤ N → L ≠ ⊥ → (L.toSubmodule ⊓ K.toSubmodule) ≠ ⊥) := rfl

@[grind =] theorem isEssentialIn_iff {K N : Subcomodule R C M} : K.IsEssentialIn N ↔
    K ≤ N ∧ ∀ L : Subcomodule R C M, L ≤ N → L ≠ ⊥ → (L.toSubmodule ⊓ K.toSubmodule) ≠ ⊥ := Iff.rfl

theorem isEssentialIn_iff_eq_bot {K N : Subcomodule R C M} : K.IsEssentialIn N ↔
    K ≤ N ∧ ∀ L : Subcomodule R C M, L ≤ N → L.toSubmodule ⊓ K.toSubmodule = ⊥ → L = ⊥ :=
  ⟨fun ⟨hle, h⟩ ↦ ⟨hle, fun L hLN hLK ↦ by_contra fun hL ↦ h L hLN hL hLK⟩,
   fun ⟨hle, h⟩ ↦ ⟨hle, fun L hLN hL hLK ↦ hL (h L hLN hLK)⟩⟩

@[simp] theorem isEssentialIn_self (N : Subcomodule R C M) : N.IsEssentialIn N :=
  ⟨le_rfl, fun L hLN hL ↦ by
    rwa [inf_of_le_left (toSubmodule_le_toSubmodule.mpr hLN), ne_eq, toSubmodule_eq_bot]⟩

@[simp] theorem isEssentialIn_top_iff {K : Subcomodule R C M} : K.IsEssentialIn ⊤ ↔ K.IsEssential :=
  ⟨fun h L hL ↦ h.2 L le_top hL, fun h ↦ ⟨le_top, fun L _ hL ↦ h L hL⟩⟩

@[simp] theorem bot_isEssentialIn_iff {N : Subcomodule R C M} :
    (⊥ : Subcomodule R C M).IsEssentialIn N ↔ N = ⊥ :=
  ⟨fun h ↦ by_contra fun hN ↦ h.2 N le_rfl hN (by simp), fun h ↦ h ▸ isEssentialIn_self N⟩

/-- Upward monotonicity of `IsEssentialIn` in the smaller subcomodule. -/
theorem IsEssentialIn.mono_left {K₁ K₂ N : Subcomodule R C M}
    (h : K₁.IsEssentialIn N) (h12 : K₁ ≤ K₂) (h2N : K₂ ≤ N) : K₂.IsEssentialIn N :=
  isEssentialIn_iff_eq_bot.mpr ⟨h2N, fun L hLN hLK₂ ↦ (isEssentialIn_iff_eq_bot.mp h).2 L hLN
    (le_bot_iff.mp (hLK₂ ▸ inf_le_inf_left L.toSubmodule (toSubmodule_le_toSubmodule.mpr h12)))⟩

/-- Downward restriction of `IsEssentialIn` to an intermediate subcomodule. -/
theorem IsEssentialIn.mono_right {K N₁ N₂ : Subcomodule R C M}
    (h : K.IsEssentialIn N₂) (hK1 : K ≤ N₁) (h12 : N₁ ≤ N₂) : K.IsEssentialIn N₁ :=
  ⟨hK1, fun L hLN₁ hL ↦ h.2 L (hLN₁.trans h12) hL⟩

/-- A subcomodule `N` is **closed** in `M` if it admits no proper relative essential extension. -/
def IsClosed (N : Subcomodule R C M) : Prop := ∀ N' : Subcomodule R C M, N.IsEssentialIn N' → N = N'

theorem isClosed_def (N : Subcomodule R C M) :
    N.IsClosed = (∀ N' : Subcomodule R C M, N.IsEssentialIn N' → N = N') := rfl

@[grind =] theorem isClosed_iff {N : Subcomodule R C M} :
    N.IsClosed ↔ ∀ N' : Subcomodule R C M, N.IsEssentialIn N' → N = N' := Iff.rfl

@[simp] theorem isClosed_bot : (⊥ : Subcomodule R C M).IsClosed :=
  fun _ h ↦ (bot_isEssentialIn_iff.mp h).symm

@[simp] theorem isClosed_top : (⊤ : Subcomodule R C M).IsClosed := fun _ h ↦ (top_unique h.1).symm

/-- `N'` is a **closure** of `N` in `M` when `N'` is closed in `M` and `N.IsEssentialIn N'`. -/
def IsClosureOf (N' N : Subcomodule R C M) : Prop := N'.IsClosed ∧ N.IsEssentialIn N'

theorem isClosureOf_def (N' N : Subcomodule R C M) :
    N'.IsClosureOf N = (N'.IsClosed ∧ N.IsEssentialIn N') := rfl

@[simp, grind =] theorem isClosureOf_iff {N' N : Subcomodule R C M} :
    N'.IsClosureOf N ↔ N'.IsClosed ∧ N.IsEssentialIn N' := Iff.rfl

/-- A subcomodule `K` of `M` is an internal **direct summand** of `M` when there exists a
subcomodule `K'` whose underlying submodule is complementary to `K.toSubmodule`. -/
def IsSummand (K : Subcomodule R C M) : Prop :=
  ∃ K' : Subcomodule R C M, IsCompl K.toSubmodule K'.toSubmodule

theorem isSummand_def (K : Subcomodule R C M) :
    K.IsSummand = (∃ K' : Subcomodule R C M, IsCompl K.toSubmodule K'.toSubmodule) := rfl

@[grind =] theorem isSummand_iff {K : Subcomodule R C M} :
    K.IsSummand ↔ ∃ K' : Subcomodule R C M, IsCompl K.toSubmodule K'.toSubmodule := Iff.rfl

@[simp] theorem isSummand_bot : (⊥ : Subcomodule R C M).IsSummand :=
  ⟨⊤, by simpa only [bot_toSubmodule, top_toSubmodule] using isCompl_bot_top⟩

@[simp] theorem isSummand_top : (⊤ : Subcomodule R C M).IsSummand :=
  ⟨⊥, by simpa only [top_toSubmodule, bot_toSubmodule] using isCompl_top_bot⟩

end PredicatesSemiring
end TauCeti.Subcomodule

namespace TauCeti.Comodule

section UniformSemiring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

variable (R C M) in
/-- A right `C`-comodule `M` is **uniform** when `M` is nontrivial and every nonzero subcomodule
of `M` is essential in `M`. -/
class IsUniformComodule : Prop where
  /-- A uniform comodule is nontrivial. -/
  nontrivial : Nontrivial M
  /-- Every nonzero subcomodule of a uniform comodule is essential. -/
  isEssential_of_ne_bot : ∀ A : Subcomodule R C M, A ≠ ⊥ → A.IsEssential

@[grind =] theorem isUniformComodule_iff :
    IsUniformComodule R C M ↔ Nontrivial M ∧ ∀ A : Subcomodule R C M, A ≠ ⊥ → A.IsEssential :=
  ⟨fun h ↦ ⟨h.nontrivial, h.isEssential_of_ne_bot⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

variable (R C M) in
theorem isUniformComodule_def :
    IsUniformComodule R C M = (Nontrivial M ∧ ∀ A : Subcomodule R C M, A ≠ ⊥ → A.IsEssential) :=
  propext isUniformComodule_iff

/-- A uniform comodule is indecomposable: its only direct summands are `⊥` and `⊤`. -/
theorem IsUniformComodule.eq_bot_or_eq_top_of_isSummand [hU : IsUniformComodule R C M]
    {K : Subcomodule R C M} (hK : K.IsSummand) : K = ⊥ ∨ K = ⊤ := by
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · obtain ⟨K', hKK'⟩ := hK
    have hK'bot : K' = ⊥ := by_contra fun hK' ↦ hU.isEssential_of_ne_bot K hbot K' hK'
      (inf_comm K.toSubmodule K'.toSubmodule ▸ hKK'.inf_eq_bot)
    have hsup := hKK'.sup_eq_top
    rw [hK'bot, Subcomodule.bot_toSubmodule, sup_bot_eq, Subcomodule.toSubmodule_eq_top] at hsup
    exact Or.inr hsup

end UniformSemiring
end TauCeti.Comodule

/-! ### 2. Restriction Order-Isomorphism, Closures, and Closed Complements -/

namespace TauCeti.Subcomodule

section FlatLatticeMonoid
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

theorem isEssential_iff_inf_eq_bot {N : Subcomodule R C M} :
    N.IsEssential ↔ ∀ L : Subcomodule R C M, L ⊓ N = ⊥ → L = ⊥ := by
  simp only [isEssential_iff_eq_bot, ← toSubmodule_eq_bot, inf_toSubmodule]

private theorem isEssentialIn_iff_inf_ne_bot {K N : Subcomodule R C M} :
    K.IsEssentialIn N ↔ K ≤ N ∧ ∀ L : Subcomodule R C M, L ≤ N → L ≠ ⊥ → L ⊓ K ≠ ⊥ := by
  simp only [isEssentialIn_iff, ne_eq, ← toSubmodule_eq_bot, inf_toSubmodule]

theorem isEssentialIn_iff_inf_eq_bot {K N : Subcomodule R C M} :
    K.IsEssentialIn N ↔ K ≤ N ∧ ∀ L : Subcomodule R C M, L ≤ N → L ⊓ K = ⊥ → L = ⊥ := by
  simp only [isEssentialIn_iff_eq_bot, ← toSubmodule_eq_bot, inf_toSubmodule]

@[simp] theorem comap_inf {P : Type x} [AddCommMonoid P] [Module R P] [Comodule R C P]
    (A B : Subcomodule R C P) (f : Comodule.Hom R C M P) :
    (A ⊓ B).comap f = A.comap f ⊓ B.comap f := rfl

/-- Mapping any subcomodule of `N` along `N.subtype` lands inside `N`. -/
theorem map_subtype_le (N : Subcomodule R C M) (L' : Subcomodule R C N) : L'.map N.subtype ≤ N :=
  map_le_iff.mpr fun x _ ↦ by rw [subtype_apply]; exact x.property

@[simp] theorem comap_map_subtype (N : Subcomodule R C M) (L' : Subcomodule R C N) :
    (L'.map N.subtype).comap N.subtype = L' := by
  ext x; simp only [mem_comap, mem_map, subtype_apply]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

@[simp] theorem map_comap_subtype_of_le {L N : Subcomodule R C M} (hLN : L ≤ N) :
    (L.comap N.subtype).map N.subtype = L := by
  ext m; simp only [mem_map, mem_comap, subtype_apply]
  exact ⟨fun ⟨x, hxL, hxm⟩ ↦ hxm ▸ hxL, fun hm ↦ ⟨⟨m, hLN hm⟩, hm, rfl⟩⟩

@[simp] theorem comap_subtype_self (N : Subcomodule R C M) : N.comap N.subtype = ⊤ := by
  ext x; simp [x.property]

@[simp] theorem comap_subtype_eq_bot_iff {L N : Subcomodule R C M} (hLN : L ≤ N) :
    L.comap N.subtype = ⊥ ↔ L = ⊥ :=
  ⟨fun h ↦ by rw [← map_comap_subtype_of_le hLN, h, map_bot],
   fun h ↦ eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr (Subtype.ext (mem_bot.mp
     (by simpa only [h, mem_comap, subtype_apply] using hx)))⟩

@[simp] theorem map_subtype_eq_bot_iff (N : Subcomodule R C M) (L' : Subcomodule R C N) :
    L'.map N.subtype = ⊥ ↔ L' = ⊥ :=
  ⟨fun h ↦ by rw [← comap_map_subtype N L', h, comap_subtype_eq_bot_iff bot_le],
   fun h ↦ by rw [h, map_bot]⟩

/-- The canonical order-isomorphism between subcomodules of an induced subcomodule `N` and
subcomodules of `M` contained in `N`. -/
noncomputable def subcomoduleOrderIso (N : Subcomodule R C M) :
    Subcomodule R C N ≃o {L : Subcomodule R C M // L ≤ N} where
  toFun L' := ⟨L'.map N.subtype, map_subtype_le N L'⟩
  invFun L := L.val.comap N.subtype
  left_inv := comap_map_subtype N
  right_inv L := Subtype.ext (map_comap_subtype_of_le L.property)
  map_rel_iff' {A B} := ⟨fun h x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_map.mp (h (mem_map_of_mem N.subtype hx))
    exact Subtype.ext (by simpa only [subtype_apply] using hxy) ▸ hy, map_mono N.subtype⟩

@[simp, grind =] theorem subcomoduleOrderIso_apply (N : Subcomodule R C M)
    (L' : Subcomodule R C N) :
    subcomoduleOrderIso N L' = ⟨L'.map N.subtype, map_subtype_le N L'⟩ := rfl

@[simp, grind =] theorem subcomoduleOrderIso_symm_apply (N : Subcomodule R C M)
    (L : {L : Subcomodule R C M // L ≤ N}) :
    (subcomoduleOrderIso N).symm L = L.val.comap N.subtype := rfl

private theorem map_subtype_inf (N : Subcomodule R C M) (A B : Subcomodule R C N) :
    (A ⊓ B).map N.subtype = A.map N.subtype ⊓ B.map N.subtype := by
  ext m; simp only [mem_map, mem_inf, subtype_apply]
  exact ⟨fun ⟨x, ⟨hxA, hxB⟩, hxm⟩ ↦ ⟨⟨x, hxA, hxm⟩, ⟨x, hxB, hxm⟩⟩,
    fun ⟨⟨x, hxA, hxm⟩, ⟨y, hyB, hym⟩⟩ ↦ ⟨x, ⟨hxA, Subtype.ext (hxm.trans hym.symm) ▸ hyB⟩, hxm⟩⟩

/-- For `K ≤ N`, relative essentiality `K.IsEssentialIn N` inside `M` coincides with intrinsic
essentiality of `K.comap N.subtype` in `N`. -/
theorem isEssentialIn_iff_comap_subtype {K N : Subcomodule R C M} (hKN : K ≤ N) :
    K.IsEssentialIn N ↔ (K.comap N.subtype).IsEssential := by
  rw [isEssentialIn_iff_inf_eq_bot, isEssential_iff_inf_eq_bot]
  refine ⟨fun ⟨_, h⟩ L' hL' ↦ ?_, fun h ↦ ⟨hKN, fun L hLN hLK ↦ ?_⟩⟩
  · have hmap : L'.map N.subtype ⊓ K = ⊥ := by
      rw [← map_comap_subtype_of_le hKN, ← map_subtype_inf, hL', map_bot]
    exact (map_subtype_eq_bot_iff N L').mp (h (L'.map N.subtype) (map_subtype_le N L') hmap)
  · refine (comap_subtype_eq_bot_iff hLN).mp (h (L.comap N.subtype) ?_)
    rw [← comap_inf, hLK, comap_subtype_eq_bot_iff bot_le]

private theorem isEssentialIn_comap_subtype_iff {A B E : Subcomodule R C M}
    (hAE : A ≤ E) (hBE : B ≤ E) :
    (A.comap E.subtype).IsEssentialIn (B.comap E.subtype) ↔ A.IsEssentialIn B := by
  rw [isEssentialIn_iff_inf_eq_bot, isEssentialIn_iff_inf_eq_bot]
  have hle : A.comap E.subtype ≤ B.comap E.subtype ↔ A ≤ B :=
    (subcomoduleOrderIso E).symm.le_iff_le (x := ⟨A, hAE⟩) (y := ⟨B, hBE⟩)
  rw [hle]
  refine and_congr_right fun _ ↦ ⟨fun h L hLB hLA ↦ ?_, fun h L' hL'B hL'A ↦ ?_⟩
  · refine (comap_subtype_eq_bot_iff (hLB.trans hBE)).mp
      (h (L.comap E.subtype) (comap_mono E.subtype hLB) ?_)
    rw [← comap_inf, hLA, comap_subtype_eq_bot_iff bot_le]
  · have hLE : L'.map E.subtype ≤ B := by
      simpa only [map_comap_subtype_of_le hBE] using map_mono E.subtype hL'B
    have hinf : L'.map E.subtype ⊓ A = ⊥ := by
      rw [← map_comap_subtype_of_le hAE, ← map_subtype_inf, hL'A, map_bot]
    exact (map_subtype_eq_bot_iff E L').mp (h (L'.map E.subtype) hLE hinf)

theorem isClosed_iff_forall_comap_subtype {N : Subcomodule R C M} :
    N.IsClosed ↔ ∀ N' : Subcomodule R C M, N ≤ N' → (N.comap N'.subtype).IsEssential → N = N' :=
  ⟨fun h N' hle hess ↦ h N' ((isEssentialIn_iff_comap_subtype hle).mpr hess),
   fun h N' hNN' ↦ h N' hNN'.1 ((isEssentialIn_iff_comap_subtype hNN'.1).mp hNN')⟩

/-- Transitivity of relative essential extensions across `K ≤ N ≤ P`. -/
theorem IsEssentialIn.trans {K N P : Subcomodule R C M}
    (hKN : K.IsEssentialIn N) (hNP : N.IsEssentialIn P) : K.IsEssentialIn P := by
  rw [isEssentialIn_iff_inf_eq_bot] at hKN hNP ⊢
  refine ⟨hKN.1.trans hNP.1, fun L hLP hLK ↦ hNP.2 L hLP (hKN.2 (L ⊓ N) inf_le_right ?_)⟩
  rwa [inf_assoc, inf_of_le_right hKN.1]

/-- Tower characterization of relative essentiality for `K ≤ N ≤ P`. -/
theorem isEssentialIn_iff_isEssentialIn_and_isEssentialIn {K N P : Subcomodule R C M}
    (hKN : K ≤ N) (hNP : N ≤ P) : K.IsEssentialIn P ↔ K.IsEssentialIn N ∧ N.IsEssentialIn P :=
  ⟨fun h ↦ ⟨h.mono_right hKN hNP, h.mono_left hKN hNP⟩, fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩

/-- For `K ≤ N`, `K` is essential in `M` iff `K.IsEssentialIn N` and `N.IsEssential`. -/
theorem isEssential_iff_isEssentialIn_and_isEssential {K N : Subcomodule R C M} (hKN : K ≤ N) :
    K.IsEssential ↔ K.IsEssentialIn N ∧ N.IsEssential := by
  rw [← isEssentialIn_top_iff (K := K), ← isEssentialIn_top_iff (K := N),
    isEssentialIn_iff_isEssentialIn_and_isEssentialIn hKN le_top]

theorem isEssential_iff_comap_subtype_and_isEssential {K N : Subcomodule R C M} (hKN : K ≤ N) :
    K.IsEssential ↔ (K.comap N.subtype).IsEssential ∧ N.IsEssential := by
  rw [isEssential_iff_isEssentialIn_and_isEssential hKN, isEssentialIn_iff_comap_subtype hKN]

/-- Relative essentiality is preserved by suprema of nonempty directed families of subcomodules. -/
theorem isEssentialIn_sSup_of_directedOn {N : Subcomodule R C M}
    {c : Set (Subcomodule R C M)} (hne : c.Nonempty) (hc : DirectedOn (· ≤ ·) c)
    (h : ∀ H ∈ c, N.IsEssentialIn H) : N.IsEssentialIn (sSup c) := by
  obtain ⟨H₀, hH₀⟩ := hne
  rw [isEssentialIn_iff_inf_ne_bot]
  refine ⟨(h H₀ hH₀).1.trans (le_sSup hH₀), fun L hLs hL0 ↦ ?_⟩
  obtain ⟨x, hxL, hx0⟩ := ne_bot_iff.mp hL0
  obtain ⟨H, hHc, hxH⟩ := (mem_sSup_of_directedOn ⟨H₀, hH₀⟩ hc).mp (hLs hxL)
  have hLHN : (L ⊓ H) ⊓ N ≠ ⊥ := (isEssentialIn_iff_inf_ne_bot.mp (h H hHc)).2 (L ⊓ H) inf_le_right
    (ne_bot_iff.mpr ⟨x, mem_inf.mpr ⟨hxL, hxH⟩, hx0⟩)
  exact fun hLN ↦ hLHN (le_bot_iff.mp (hLN ▸ inf_le_inf_right N inf_le_left))

/-- **Existence of closures**: every subcomodule `N` of `M` over a flat coalgebra admits at least
one closure `H` in `M`. -/
theorem exists_isClosureOf (N : Subcomodule R C M) : ∃ H : Subcomodule R C M, H.IsClosureOf N := by
  obtain ⟨H, -, hH⟩ := zorn_le_nonempty₀ {H : Subcomodule R C M | N.IsEssentialIn H}
    (fun c hcS hc y hy ↦
      ⟨sSup c, isEssentialIn_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn fun P hP ↦ hcS hP,
        fun _ hz ↦ le_sSup hz⟩) N (isEssentialIn_self N)
  exact ⟨H, fun K hHK ↦ hH.eq_of_le (hH.prop.trans hHK) hHK.1, hH.prop⟩

end FlatLatticeMonoid

section ClosedComplementsGroup
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- **Existence of closed complements containing a disjoint subcomodule**: for any disjoint
subcomodules `G` and `N`, there exists a closed subcomodule `H` containing `N` and disjoint from
`G` such that `(G ⊔ H).IsEssential` and `G ⊓ K ≠ ⊥` whenever `H < K`. -/
theorem exists_isClosed_disjoint_and_isEssential_sup {G N : Subcomodule R C M}
    (hGN : Disjoint G N) :
    ∃ H : Subcomodule R C M, N ≤ H ∧ Disjoint G H ∧ H.IsClosed ∧ (G ⊔ H).IsEssential ∧
      ∀ K : Subcomodule R C M, H < K → G ⊓ K ≠ ⊥ := by
  obtain ⟨H, -, hH⟩ := zorn_le_nonempty₀ {H : Subcomodule R C M | N ≤ H ∧ Disjoint G H}
    (fun c hcS hc y hy ↦ ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy),
      disjoint_iff.mpr (eq_bot_iff.mpr fun m hm ↦ by
        obtain ⟨hmG, hmS⟩ := mem_inf.mp hm
        obtain ⟨P, hPc, hmP⟩ := (mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).mp hmS
        exact disjoint_iff.mp (hcS hPc).2 ▸ mem_inf.mpr ⟨hmG, hmP⟩)⟩,
      fun _ hz ↦ le_sSup hz⟩) N ⟨le_rfl, hGN⟩
  have hMax (K : Subcomodule R C M) (hHK : H < K) : G ⊓ K ≠ ⊥ := fun hGK ↦
    hHK.ne (hH.eq_of_le ⟨hH.prop.1.trans hHK.le, disjoint_iff.mpr hGK⟩ hHK.le)
  have hClosed : H.IsClosed := fun K hHK ↦ by_contra fun hne ↦ by
    have hGKH : (G ⊓ K) ⊓ H ≠ ⊥ := (isEssentialIn_iff_inf_ne_bot.mp hHK).2 (G ⊓ K) inf_le_right
      (hMax K (lt_of_le_of_ne hHK.1 hne))
    exact hGKH (le_bot_iff.mp (disjoint_iff.mp hH.prop.2 ▸ inf_le_inf_right H inf_le_left))
  refine ⟨H, hH.prop.1, hH.prop.2, hClosed, isEssential_iff_inf_eq_bot.mpr fun X hX ↦ ?_, hMax⟩
  have hdisj : Disjoint G (H ⊔ X) := disjoint_iff.mpr (eq_bot_iff.mpr fun m hm ↦ by
    obtain ⟨hmG, hmHX⟩ := mem_inf.mp hm
    obtain ⟨y, hyH, x, hxX, rfl⟩ := mem_sup.mp hmHX
    have hx0 : x = 0 := mem_bot.mp (hX ▸ mem_inf.mpr ⟨hxX,
      (add_sub_cancel_left y x) ▸ sub_mem (le_def.mp le_sup_left hmG) (le_def.mp le_sup_right hyH)⟩)
    rw [hx0, add_zero] at hmG ⊢
    exact disjoint_iff.mp hH.prop.2 ▸ mem_inf.mpr ⟨hmG, hyH⟩)
  have hHX : H = H ⊔ X := hH.eq_of_le ⟨hH.prop.1.trans le_sup_left, hdisj⟩ le_sup_left
  rwa [inf_of_le_left (le_sup_right.trans (hHX.symm.le.trans le_sup_right))] at hX

/-- **Tuganbaev's closed enlargement theorem**: any pair of disjoint subcomodules `N₁, N₂` of `M`
can be enlarged to disjoint closed subcomodules `M₁, M₂` with `(M₁ ⊔ M₂).IsEssential` and
`M₁ ⊓ K ≠ ⊥` whenever `M₂ < K`. -/
theorem exists_isClosed_pair_of_disjoint {N₁ N₂ : Subcomodule R C M} (hN : Disjoint N₁ N₂) :
    ∃ M₁ M₂ : Subcomodule R C M, M₁.IsClosed ∧ M₂.IsClosed ∧ N₁ ≤ M₁ ∧ N₂ ≤ M₂ ∧
      Disjoint M₁ M₂ ∧ (M₁ ⊔ M₂).IsEssential ∧
      ∀ K : Subcomodule R C M, M₂ < K → M₁ ⊓ K ≠ ⊥ := by
  obtain ⟨M₂, hN₂M₂, hN₁M₂, hM₂Closed, hEssN₁M₂, hMaxM₂⟩ :=
    exists_isClosed_disjoint_and_isEssential_sup hN
  obtain ⟨M₁, hM₁Closed, hN₁M₁⟩ := exists_isClosureOf N₁
  have hDisjM₁M₂ : Disjoint M₁ M₂ := disjoint_iff.mpr <|
    (isEssentialIn_iff_inf_eq_bot.mp hN₁M₁).2 (M₁ ⊓ M₂) inf_le_left <| by
      rw [inf_assoc, inf_comm M₂ N₁, ← inf_assoc, inf_of_le_right hN₁M₁.1, disjoint_iff.mp hN₁M₂]
  exact ⟨M₁, M₂, hM₁Closed, hM₂Closed, hN₁M₁.1, hN₂M₂, hDisjM₁M₂,
    hEssN₁M₂.mono (sup_le_sup_right hN₁M₁.1 M₂),
    fun K hM₂K hM₁K ↦ hMaxM₂ K hM₂K (le_bot_iff.mp (hM₁K ▸ inf_le_inf_right K hN₁M₁.1))⟩

end ClosedComplementsGroup

/-! ### 3. Modular Splitting, Extending/Continuous Hierarchy, and Idempotent Lifting -/

section ModularAndSummands
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

theorem isSummand_iff_exists_isCompl {K : Subcomodule R C M} :
    K.IsSummand ↔ ∃ K' : Subcomodule R C M, IsCompl K K' := by
  simp only [isSummand_iff, isCompl_toSubmodule]

/-- Over a flat coalgebra, `K` is a direct summand iff `K` is the range of an idempotent
endomorphism in `Comodule.End R C M`. -/
theorem isSummand_iff_exists_isIdempotentElem {K : Subcomodule R C M} :
    K.IsSummand ↔ ∃ e : Comodule.End R C M, IsIdempotentElem e ∧ e.range = K :=
  ⟨fun ⟨K', hKK'⟩ ↦ ⟨K.projection K' hKK', K.isIdempotentElem_projection K' hKK',
    K.range_projection_eq K' hKK'⟩,
   fun ⟨e, he, hrange⟩ ↦
    isSummand_iff_exists_isCompl.mpr ⟨e.ker, hrange ▸ (Comodule.End.isCompl_ker_range he).symm⟩⟩

/-- Over a commutative ring and a flat coalgebra, `Subcomodule R C M` is a modular lattice. -/
instance instIsModularLattice : IsModularLattice (Subcomodule R C M) where
  sup_inf_le_assoc_of_le {A} B {D} hAD := by
    rw [← toSubmodule_le_toSubmodule, inf_toSubmodule, sup_toSubmodule, sup_toSubmodule,
      inf_toSubmodule]
    exact sup_inf_le_assoc_of_le B.toSubmodule (toSubmodule_le_toSubmodule.mpr hAD)

/-- Modular decomposition: if `IsCompl E E'` and `E' ≤ H`, then `H` decomposes internally as
`(H ⊓ E) ⊔ E'` with `Disjoint (H ⊓ E) E'`. -/
theorem inf_sup_eq_of_isCompl {E E' H : Subcomodule R C M} (hEE' : IsCompl E E') (hE'H : E' ≤ H) :
    Disjoint (H ⊓ E) E' ∧ (H ⊓ E) ⊔ E' = H :=
  ⟨hEE'.disjoint.mono_left inf_le_right, by
    rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le E hE'H, sup_comm, hEE'.codisjoint.eq_top,
      top_inf_eq]⟩

private theorem isCompl_sup_right_of_isCompl {A B K L : Subcomodule R C M}
    (hAB : Disjoint A B) (hSup : A ⊔ B = K) (hKL : IsCompl K L) : IsCompl A (B ⊔ L) := by
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun m hm ↦ ?_),
    codisjoint_iff.mpr (by rw [← sup_assoc, hSup, hKL.codisjoint.eq_top])⟩
  obtain ⟨hmA, hmBL⟩ := mem_inf.mp hm
  obtain ⟨b, hbB, l, hlL, rfl⟩ := mem_sup.mp hmBL
  have hAK : A ≤ K := hSup ▸ le_sup_left
  have hBK : B ≤ K := hSup ▸ le_sup_right
  have hl0 : l = 0 := mem_bot.mp (disjoint_iff.mp hKL.disjoint ▸
    mem_inf.mpr ⟨(add_sub_cancel_left b l) ▸ sub_mem (hAK hmA) (hBK hbB), hlL⟩)
  rw [hl0, add_zero] at hmA ⊢
  exact disjoint_iff.mp hAB ▸ mem_inf.mpr ⟨hmA, hbB⟩

private theorem isCompl_comap_subtype_iff {A B E : Subcomodule R C M} (hAE : A ≤ E) (hBE : B ≤ E) :
    IsCompl (A.comap E.subtype) (B.comap E.subtype) ↔ Disjoint A B ∧ A ⊔ B = E := by
  rw [isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, ← comap_inf,
    comap_subtype_eq_bot_iff (inf_le_left.trans hAE)]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ le_antisymm (sup_le hAE hBE) fun m hm ↦ ?_,
    fun h ↦ eq_top_iff.mpr fun z _ ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp
      (h ▸ mem_top (⟨m, hm⟩ : E) : (⟨m, hm⟩ : E) ∈ A.comap E.subtype ⊔ B.comap E.subtype)
    exact mem_sup.mpr ⟨a.val, by simpa only [mem_comap, subtype_apply] using ha,
      b.val, by simpa only [mem_comap, subtype_apply] using hb, congrArg Subtype.val hab⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp (h.symm ▸ z.property : (z : M) ∈ A ⊔ B)
    exact mem_sup.mpr ⟨⟨a, hAE ha⟩, by simpa only [mem_comap, subtype_apply] using ha,
      ⟨b, hBE hb⟩, by simpa only [mem_comap, subtype_apply] using hb, Subtype.ext hab⟩

/-- If `E` is a direct summand of `M` and `S ≤ E`, then `S.comap E.subtype` is a direct summand of
`E` if and only if `S` is a direct summand of `M`. -/
theorem isSummand_comap_subtype_iff {S E : Subcomodule R C M} (hE : E.IsSummand) (hSE : S ≤ E) :
    (S.comap E.subtype).IsSummand ↔ S.IsSummand := by
  rw [isSummand_iff_exists_isCompl, isSummand_iff_exists_isCompl]
  obtain ⟨E', hEE'⟩ := isSummand_iff_exists_isCompl.mp hE
  refine ⟨fun ⟨L', hSL'⟩ ↦ ?_, fun ⟨T, hST⟩ ↦ ?_⟩
  · have hSL : Disjoint S (L'.map E.subtype) ∧ S ⊔ L'.map E.subtype = E := by
      rwa [← isCompl_comap_subtype_iff hSE (map_subtype_le E L'), comap_map_subtype]
    exact ⟨L'.map E.subtype ⊔ E', isCompl_sup_right_of_isCompl hSL.1 hSL.2 hEE'⟩
  · refine ⟨(E ⊓ T).comap E.subtype, (isCompl_comap_subtype_iff hSE inf_le_left).mpr
      ⟨hST.disjoint.mono_right inf_le_right, ?_⟩⟩
    rw [inf_comm, ← sup_inf_assoc_of_le T hSE, hST.codisjoint.eq_top, top_inf_eq]

/-- Every direct summand of `M` over a flat coalgebra is closed in `M`. -/
theorem IsSummand.isClosed {K : Subcomodule R C M} (hK : K.IsSummand) : K.IsClosed := by
  obtain ⟨K', hKK'⟩ := isSummand_iff_exists_isCompl.mp hK
  intro H hKH
  have hmod : (H ⊓ K') ⊔ K = H := (inf_sup_eq_of_isCompl hKK'.symm hKH.1).2
  have hbot : H ⊓ K' = ⊥ := (isEssentialIn_iff_inf_eq_bot.mp hKH).2 (H ⊓ K') inf_le_left
    (le_bot_iff.mp (disjoint_iff.mp hKK'.symm.disjoint ▸ inf_le_inf_right K inf_le_right))
  rwa [hbot, bot_sup_eq] at hmod

private noncomputable def equivMapOfInjective {N : Type x} [AddCommGroup N] [Module R N]
    [Comodule R C N] (A : Subcomodule R C M) {f : Comodule.Hom R C M N}
    (hf : Function.Injective f) : Comodule.Equiv R C A (A.map f) :=
  Comodule.Equiv.ofBijective
    ((f.comp A.subtype).codRestrict (A.map f) fun a ↦
      mem_map.mpr ⟨a.val, a.property, by simp only [Comodule.Hom.comp_apply, subtype_apply]⟩)
    ⟨fun x y hxy ↦ Subtype.ext (hf (by
        simpa only [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, subtype_apply] using
          congrArg Subtype.val hxy)),
      fun b ↦ let ⟨a, ha, hab⟩ := mem_map.mp b.property
        ⟨⟨a, ha⟩, Subtype.ext (by
          simpa only [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, subtype_apply] using
            hab)⟩⟩

end ModularAndSummands
end TauCeti.Subcomodule

namespace TauCeti.Comodule

section ConditionsSemiring
variable (R : Type u) (C : Type v) (M : Type w) [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Condition `(CM₁)`: every subcomodule `A` of `M` is relatively essential in some direct summand
`K` of `M`. -/
def HasCM1 : Prop :=
  ∀ A : Subcomodule R C M, ∃ K : Subcomodule R C M, K.IsSummand ∧ A.IsEssentialIn K

theorem hasCM1_def : HasCM1 R C M =
    (∀ A : Subcomodule R C M, ∃ K : Subcomodule R C M, K.IsSummand ∧ A.IsEssentialIn K) := rfl

@[grind =] theorem hasCM1_iff : HasCM1 R C M ↔
    ∀ A : Subcomodule R C M, ∃ K : Subcomodule R C M, K.IsSummand ∧ A.IsEssentialIn K := Iff.rfl

/-- Condition `(CM₃)`: for any disjoint direct summands `N₁, N₂` of `M`, their join `N₁ ⊔ N₂` is a
direct summand of `M`. -/
def HasCM3 : Prop :=
  ∀ N₁ N₂ : Subcomodule R C M, N₁.IsSummand → N₂.IsSummand → Disjoint N₁ N₂ → (N₁ ⊔ N₂).IsSummand

theorem hasCM3_def : HasCM3 R C M = (∀ N₁ N₂ : Subcomodule R C M,
    N₁.IsSummand → N₂.IsSummand → Disjoint N₁ N₂ → (N₁ ⊔ N₂).IsSummand) := rfl

@[grind =] theorem hasCM3_iff : HasCM3 R C M ↔ ∀ N₁ N₂ : Subcomodule R C M,
    N₁.IsSummand → N₂.IsSummand → Disjoint N₁ N₂ → (N₁ ⊔ N₂).IsSummand := Iff.rfl

/-- A right `C`-comodule `M` is **CS** (or **extending**) if it satisfies condition `(CM₁)`. -/
class IsCSComodule : Prop where
  /-- Every subcomodule of `M` is relatively essential in a direct summand of `M`. -/
  hasCM1 : HasCM1 R C M

@[grind =] theorem isCSComodule_iff : IsCSComodule R C M ↔ HasCM1 R C M :=
  ⟨fun h ↦ h.hasCM1, fun h ↦ ⟨h⟩⟩

theorem isCSComodule_def : IsCSComodule R C M = HasCM1 R C M := propext (isCSComodule_iff R C M)

/-- A right `C`-comodule `M` is **quasi-continuous** if it satisfies `(CM₁)` and `(CM₃)`. -/
class IsQuasiContinuousComodule : Prop extends IsCSComodule R C M where
  /-- Binary internal direct sums of disjoint direct summands remain direct summands. -/
  hasCM3 : HasCM3 R C M

@[grind =] theorem isQuasiContinuousComodule_iff :
    IsQuasiContinuousComodule R C M ↔ HasCM1 R C M ∧ HasCM3 R C M :=
  ⟨fun h ↦ ⟨h.hasCM1, h.hasCM3⟩, fun ⟨h1, h3⟩ ↦ { hasCM1 := h1, hasCM3 := h3 }⟩

theorem isQuasiContinuousComodule_def :
    IsQuasiContinuousComodule R C M = (HasCM1 R C M ∧ HasCM3 R C M) :=
  propext (isQuasiContinuousComodule_iff R C M)

/-- Condition `(CM₂)` over a flat coalgebra: every subcomodule `A` isomorphic as a right
`C`-comodule to a direct summand `K` of `M` is itself a direct summand of `M`. -/
def HasCM2 [Module.Flat R C] : Prop :=
  ∀ A K : Subcomodule R C M, K.IsSummand → Nonempty (Equiv R C A K) → A.IsSummand

theorem hasCM2_def [Module.Flat R C] : HasCM2 R C M =
    (∀ A K : Subcomodule R C M, K.IsSummand → Nonempty (Equiv R C A K) → A.IsSummand) := rfl

@[grind =] theorem hasCM2_iff [Module.Flat R C] : HasCM2 R C M ↔
    ∀ A K : Subcomodule R C M, K.IsSummand → Nonempty (Equiv R C A K) → A.IsSummand := Iff.rfl

/-- A right `C`-comodule `M` over a flat coalgebra is **continuous** if it satisfies `(CM₁)` and
`(CM₂)`. -/
class IsContinuousComodule [Module.Flat R C] : Prop extends IsCSComodule R C M where
  /-- Every subcomodule isomorphic to a direct summand of `M` is a direct summand of `M`. -/
  hasCM2 : HasCM2 R C M

@[grind =] theorem isContinuousComodule_iff [Module.Flat R C] :
    IsContinuousComodule R C M ↔ HasCM1 R C M ∧ HasCM2 R C M :=
  ⟨fun h ↦ ⟨h.hasCM1, h.hasCM2⟩, fun ⟨h1, h2⟩ ↦ { hasCM1 := h1, hasCM2 := h2 }⟩

theorem isContinuousComodule_def [Module.Flat R C] :
    IsContinuousComodule R C M = (HasCM1 R C M ∧ HasCM2 R C M) :=
  propext (isContinuousComodule_iff R C M)

end ConditionsSemiring

section UniformSemisimpleOrderIso
variable {R : Type u} {C : Type v} {M : Type w} {N : Type x} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- Every uniform right comodule is quasi-continuous, and in particular CS (extending). -/
theorem IsUniformComodule.isQuasiContinuousComodule [hU : IsUniformComodule R C M] :
    IsQuasiContinuousComodule R C M where
  hasCM1 A := by
    by_cases hA : A = ⊥
    · subst hA; exact ⟨⊥, Subcomodule.isSummand_bot, Subcomodule.isEssentialIn_self ⊥⟩
    · exact ⟨⊤, Subcomodule.isSummand_top,
        Subcomodule.isEssentialIn_top_iff.mpr (hU.isEssential_of_ne_bot A hA)⟩
  hasCM3 N₁ N₂ hN₁ hN₂ _ := by
    rcases hU.eq_bot_or_eq_top_of_isSummand hN₁ with rfl | rfl
    · simpa only [bot_sup_eq] using hN₂
    · simp only [top_sup_eq, Subcomodule.isSummand_top]

/-- Every uniform right comodule is CS (extending). -/
theorem IsUniformComodule.isCSComodule [IsUniformComodule R C M] : IsCSComodule R C M :=
  IsUniformComodule.isQuasiContinuousComodule.toIsCSComodule

/-- **Semisimple implies continuous**: every completely reducible right comodule over a flat
coalgebra is continuous. -/
theorem IsCompletelyReducible.isContinuousComodule [Module.Flat R C]
    (h : IsCompletelyReducible R C M) : IsContinuousComodule R C M where
  hasCM1 A := ⟨A, h.exists_isCompl A, Subcomodule.isEssentialIn_self A⟩
  hasCM2 A _ _ _ := h.exists_isCompl A

/-- Order-isomorphism on subcomodule lattices induced by `Comodule.Equiv`. -/
def Equiv.subcomoduleOrderIso (e : Equiv R C M N) : Subcomodule R C M ≃o Subcomodule R C N :=
  Subcomodule.mapOrderIso e.toHom e.symm.toHom e.symm_comp_toHom e.toHom_comp_symm

@[simp] theorem Equiv.subcomoduleOrderIso_apply (e : Equiv R C M N) (A : Subcomodule R C M) :
    e.subcomoduleOrderIso A = A.map e.toHom :=
  Subcomodule.mapOrderIso_apply e.toHom e.symm.toHom e.symm_comp_toHom e.toHom_comp_symm A

@[simp] theorem Equiv.subcomoduleOrderIso_symm_apply (e : Equiv R C M N) (B : Subcomodule R C N) :
    e.subcomoduleOrderIso.symm B = B.map e.symm.toHom :=
  Subcomodule.mapOrderIso_symm_apply e.toHom e.symm.toHom e.symm_comp_toHom e.toHom_comp_symm B

end UniformSemisimpleOrderIso

section ProjectionHelper
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup M] [Module R M] [Comodule R C M]

private theorem projection_add_projection_symm {A B : Subcomodule R C M}
    (h : IsCompl A.toSubmodule B.toSubmodule) (m : M) :
    A.projection B h m + B.projection A h.symm m = m := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (h.sup_eq_top ▸ Submodule.mem_top : m ∈ A.toSubmodule ⊔ B.toSubmodule)
  rw [map_add, map_add, A.projection_apply_of_mem_left h ha, A.projection_apply_of_mem_right h hb,
    B.projection_apply_of_mem_right h.symm ha, B.projection_apply_of_mem_left h.symm hb,
    add_zero, zero_add]

end ProjectionHelper

section HierarchyAndPermanence
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- **Closed-summand characterization of CS comodules**: over a flat coalgebra, `M` is CS
(extending) if and only if every closed subcomodule of `M` is a direct summand of `M`. -/
theorem isCSComodule_iff_forall_isClosed_isSummand :
    IsCSComodule R C M ↔ ∀ N : Subcomodule R C M, N.IsClosed → N.IsSummand := by
  rw [isCSComodule_iff]
  exact ⟨fun h N hN ↦ let ⟨K, hK_sum, hNK_ess⟩ := h N; (hN K hNK_ess).symm ▸ hK_sum,
    fun h A ↦ let ⟨K, hK_closed, hAK_ess⟩ := Subcomodule.exists_isClosureOf A
      ⟨K, h K hK_closed, hAK_ess⟩⟩

/-- Over a flat coalgebra, condition `(CM₂)` implies condition `(CM₃)`. -/
theorem HasCM2.hasCM3 (h : HasCM2 R C M) : HasCM3 R C M := by
  intro N₁ N₂ hN₁ hN₂ hdisj
  obtain ⟨N₁', hCompl₁⟩ := hN₁
  have hComplL : IsCompl N₁ N₁' := Subcomodule.isCompl_toSubmodule.mp hCompl₁
  let π₁ : End R C M := N₁.projection N₁' hCompl₁
  let π₁' : End R C M := N₁'.projection N₁ hCompl₁.symm
  set P : Subcomodule R C M := N₂.map π₁'
  have hPN₁' : P ≤ N₁' :=
    Subcomodule.map_le_iff.mpr fun y _ ↦ N₁'.projection_apply_mem hCompl₁.symm y
  let φ : Hom R C N₂ P := (π₁'.comp N₂.subtype).codRestrict P fun y ↦
    Subcomodule.mem_map.mpr ⟨y.val, y.property, by simp only [Hom.comp_apply,
        Subcomodule.subtype_apply]⟩
  have hφ_bij : Function.Bijective φ := ⟨fun x y hxy ↦ Subtype.ext <| by
      have hsub0 : π₁' ((x : M) - (y : M)) = 0 := by
        rw [map_sub, sub_eq_zero]
        simpa only [φ, Hom.codRestrict_apply, Hom.comp_apply, Subcomodule.subtype_apply] using
          congrArg Subtype.val hxy
      have hmem₁ : (x : M) - (y : M) ∈ N₁ := by
        rw [← N₁'.ker_projection_eq N₁ hCompl₁.symm, Hom.mem_ker]; exact hsub0
      exact sub_eq_zero.mp (Subcomodule.mem_bot.mp (disjoint_iff.mp hdisj ▸
        Subcomodule.mem_inf.mpr ⟨hmem₁, sub_mem x.property y.property⟩)),
    fun p ↦ let ⟨y, hyN₂, hyp⟩ := Subcomodule.mem_map.mp p.property
      ⟨⟨y, hyN₂⟩, Subtype.ext (by
        simpa only [φ, Hom.codRestrict_apply, Hom.comp_apply, Subcomodule.subtype_apply] using
          hyp)⟩⟩
  obtain ⟨Q'', hPQ''⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp
    ((Subcomodule.isSummand_comap_subtype_iff ⟨N₁, hCompl₁.symm⟩ hPN₁').mpr
      (h P N₂ hN₂ ⟨(Equiv.ofBijective φ hφ_bij).symm⟩))
  set Q' : Subcomodule R C M := Q''.map N₁'.subtype
  have hPQ' : Disjoint P Q' ∧ P ⊔ Q' = N₁' := by
    rwa [← Subcomodule.isCompl_comap_subtype_iff hPN₁' (Subcomodule.map_subtype_le N₁' Q''),
      Subcomodule.comap_map_subtype]
  have hSupEq : N₁ ⊔ N₂ = N₁ ⊔ P := le_antisymm
    (sup_le le_sup_left fun y hy ↦ by
      rw [← projection_add_projection_symm hCompl₁ y]
      exact add_mem (Subcomodule.le_def.mp le_sup_left (N₁.projection_apply_mem hCompl₁ y))
        (Subcomodule.le_def.mp le_sup_right (Subcomodule.mem_map_of_mem π₁' hy)))
    (sup_le le_sup_left (Subcomodule.map_le_iff.mpr fun y hy ↦ by
      rw [eq_sub_of_add_eq' (projection_add_projection_symm hCompl₁ y)]
      exact sub_mem (Subcomodule.le_def.mp le_sup_right hy)
        (Subcomodule.le_def.mp le_sup_left (N₁.projection_apply_mem hCompl₁ y))))
  refine Subcomodule.isSummand_iff_exists_isCompl.mpr ⟨Q', ?_⟩
  rw [hSupEq, sup_comm]
  exact (Subcomodule.isCompl_sup_right_of_isCompl hPQ'.1.symm (sup_comm Q' P ▸ hPQ'.2)
    hComplL.symm).symm

/-- **Continuous implies quasi-continuous**: every continuous right comodule over a flat coalgebra
is quasi-continuous. -/
instance IsContinuousComodule.toIsQuasiContinuousComodule [h : IsContinuousComodule R C M] :
    IsQuasiContinuousComodule R C M where
  hasCM1 := h.hasCM1; hasCM3 := h.hasCM2.hasCM3

theorem IsContinuousComodule.isQuasiContinuousComodule [IsContinuousComodule R C M] :
    IsQuasiContinuousComodule R C M := inferInstance

section EquivInvariance
variable {N : Type x} [AddCommGroup N] [Module R N] [Comodule R C N]

private theorem Equiv.isEssentialIn_map (e : Equiv R C M N) {A B : Subcomodule R C M}
    (h : A.IsEssentialIn B) :
    (e.subcomoduleOrderIso A).IsEssentialIn (e.subcomoduleOrderIso B) := by
  rw [Subcomodule.isEssentialIn_iff_inf_eq_bot] at h ⊢
  refine ⟨e.subcomoduleOrderIso.monotone h.1, fun L' hL'B hL'A ↦ ?_⟩
  refine e.subcomoduleOrderIso.symm.injective ?_
  rw [map_bot]
  refine h.2 (e.subcomoduleOrderIso.symm L') (by
    simpa only [OrderIso.symm_apply_apply] using e.subcomoduleOrderIso.symm.monotone hL'B) ?_
  have hinf := congrArg e.subcomoduleOrderIso.symm hL'A
  rwa [e.subcomoduleOrderIso.symm.map_inf, OrderIso.symm_apply_apply, map_bot] at hinf

private theorem Equiv.isSummand_map (e : Equiv R C M N) {K : Subcomodule R C M}
    (hK : K.IsSummand) : (e.subcomoduleOrderIso K).IsSummand := by
  obtain ⟨K', hK'⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp hK
  exact Subcomodule.isSummand_iff_exists_isCompl.mpr
    ⟨e.subcomoduleOrderIso K', e.subcomoduleOrderIso.isCompl_iff.mp hK'⟩

private theorem Equiv.isCSComodule (e : Equiv R C M N) [hM : IsCSComodule R C M] :
    IsCSComodule R C N := ⟨fun B ↦ by
  have hsymm : e.symm.subcomoduleOrderIso B = e.subcomoduleOrderIso.symm B := by simp
  obtain ⟨K, hK_sum, hBK⟩ := hM.hasCM1 (e.symm.subcomoduleOrderIso B)
  refine ⟨e.subcomoduleOrderIso K, e.isSummand_map hK_sum, ?_⟩
  simpa only [hsymm, OrderIso.apply_symm_apply] using e.isEssentialIn_map hBK⟩

/-- Right comodule equivalences preserve and reflect `IsCSComodule`. -/
theorem Equiv.isCSComodule_iff (e : Equiv R C M N) : IsCSComodule R C M ↔ IsCSComodule R C N :=
  ⟨fun _ ↦ e.isCSComodule, fun _ ↦ e.symm.isCSComodule⟩

private theorem Equiv.isQuasiContinuousComodule (e : Equiv R C M N)
    [hM : IsQuasiContinuousComodule R C M] : IsQuasiContinuousComodule R C N where
  toIsCSComodule := e.isCSComodule
  hasCM3 N₁ N₂ hN₁ hN₂ hdisj := by
    have hd : Disjoint (e.symm.subcomoduleOrderIso N₁) (e.symm.subcomoduleOrderIso N₂) := by
      rw [disjoint_iff, ← e.symm.subcomoduleOrderIso.map_inf, disjoint_iff.mp hdisj, map_bot]
    have hsup := e.isSummand_map (hM.hasCM3 _ _ (e.symm.isSummand_map hN₁)
      (e.symm.isSummand_map hN₂) hd)
    have h1 : e.subcomoduleOrderIso (e.symm.subcomoduleOrderIso N₁) = N₁ := by
      simpa using e.subcomoduleOrderIso.apply_symm_apply N₁
    have h2 : e.subcomoduleOrderIso (e.symm.subcomoduleOrderIso N₂) = N₂ := by
      simpa using e.subcomoduleOrderIso.apply_symm_apply N₂
    rwa [map_sup, h1, h2] at hsup

/-- Right comodule equivalences preserve and reflect `IsQuasiContinuousComodule`. -/
theorem Equiv.isQuasiContinuousComodule_iff (e : Equiv R C M N) :
    IsQuasiContinuousComodule R C M ↔ IsQuasiContinuousComodule R C N :=
  ⟨fun _ ↦ e.isQuasiContinuousComodule, fun _ ↦ e.symm.isQuasiContinuousComodule⟩

private theorem Equiv.isContinuousComodule (e : Equiv R C M N)
    [hM : IsContinuousComodule R C M] : IsContinuousComodule R C N where
  toIsCSComodule := e.isCSComodule
  hasCM2 A K hK := fun ⟨eAK⟩ ↦ by
    have hinj : Function.Injective e.symm.toHom := fun x y h ↦
      EquivLike.injective e.symm (by simpa only [toHom_apply] using h)
    let eA := (Subcomodule.equivMapOfInjective A hinj).symm
    let eK := Subcomodule.equivMapOfInjective K hinj
    have hK' : (K.map e.symm.toHom).IsSummand := by
      simpa only [Equiv.subcomoduleOrderIso_apply] using e.symm.isSummand_map hK
    have hA' := e.isSummand_map (hM.hasCM2 _ _ hK' ⟨eA.trans (eAK.trans eK)⟩)
    have h1 : e.subcomoduleOrderIso (A.map e.symm.toHom) = A := by
      simpa using e.subcomoduleOrderIso.apply_symm_apply A
    rwa [h1] at hA'

/-- Right comodule equivalences preserve and reflect `IsContinuousComodule`. -/
theorem Equiv.isContinuousComodule_iff (e : Equiv R C M N) :
    IsContinuousComodule R C M ↔ IsContinuousComodule R C N :=
  ⟨fun _ ↦ e.isContinuousComodule, fun _ ↦ e.symm.isContinuousComodule⟩

end EquivInvariance

/-- Direct-summand permanence of `(CM₁)` (`IsCSComodule`). -/
theorem IsCSComodule.of_isSummand [hM : IsCSComodule R C M] {E : Subcomodule R C M}
    (hE : E.IsSummand) : IsCSComodule R C E := ⟨fun A' ↦ by
  set A : Subcomodule R C M := A'.map E.subtype
  have hAE : A ≤ E := Subcomodule.map_subtype_le E A'
  obtain ⟨E', hEE'⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp hE
  obtain ⟨K, hK_sum, hAE'_ess⟩ := hM.hasCM1 (A ⊔ E')
  have hK₀_mod := Subcomodule.inf_sup_eq_of_isCompl hEE' (le_sup_right.trans hAE'_ess.1)
  obtain ⟨L, hKL⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp hK_sum
  have hK₀_sum_M : (K ⊓ E).IsSummand := Subcomodule.isSummand_iff_exists_isCompl.mpr
    ⟨E' ⊔ L, Subcomodule.isCompl_sup_right_of_isCompl hK₀_mod.1 hK₀_mod.2 hKL⟩
  refine ⟨(K ⊓ E).comap E.subtype,
    (Subcomodule.isSummand_comap_subtype_iff hE inf_le_right).mpr hK₀_sum_M, ?_⟩
  rw [← Subcomodule.comap_map_subtype E A']
  refine (Subcomodule.isEssentialIn_comap_subtype_iff hAE inf_le_right).mpr
    (Subcomodule.isEssentialIn_iff_inf_eq_bot.mpr ⟨le_inf (le_sup_left.trans hAE'_ess.1) hAE,
      fun X hXK₀ hXA ↦ (Subcomodule.isEssentialIn_iff_inf_eq_bot.mp hAE'_ess).2 X
        (hXK₀.trans inf_le_left) (eq_bot_iff.mpr fun x hx ↦ ?_)⟩)
  obtain ⟨hxX, hxAE'⟩ := Subcomodule.mem_inf.mp hx
  obtain ⟨a, haA, e', he'E', rfl⟩ := Subcomodule.mem_sup.mp hxAE'
  have he'0 : e' = 0 := Subcomodule.mem_bot.mp (disjoint_iff.mp hEE'.disjoint ▸
    Subcomodule.mem_inf.mpr ⟨(add_sub_cancel_left a e') ▸ sub_mem (hXK₀ hxX).2 (hAE haA), he'E'⟩)
  rw [he'0, add_zero] at hxX ⊢
  exact hXA ▸ Subcomodule.mem_inf.mpr ⟨hxX, haA⟩⟩

/-- Direct-summand permanence of `IsQuasiContinuousComodule`. -/
theorem IsQuasiContinuousComodule.of_isSummand [hM : IsQuasiContinuousComodule R C M]
    {E : Subcomodule R C M} (hE : E.IsSummand) : IsQuasiContinuousComodule R C E where
  toIsCSComodule := IsCSComodule.of_isSummand hE
  hasCM3 N₁' N₂' hN₁' hN₂' hdisj' := by
    have hN₁E := Subcomodule.map_subtype_le E N₁'
    have hN₂E := Subcomodule.map_subtype_le E N₂'
    have hN₁ := (Subcomodule.isSummand_comap_subtype_iff hE hN₁E).mp
      (by rwa [Subcomodule.comap_map_subtype])
    have hN₂ := (Subcomodule.isSummand_comap_subtype_iff hE hN₂E).mp
      (by rwa [Subcomodule.comap_map_subtype])
    have hdisj : Disjoint (N₁'.map E.subtype) (N₂'.map E.subtype) := by
      rw [disjoint_iff, ← Subcomodule.map_subtype_inf, disjoint_iff.mp hdisj', Subcomodule.map_bot]
    have hsup' := (Subcomodule.isSummand_comap_subtype_iff hE (sup_le hN₁E hN₂E)).mpr
      (hM.hasCM3 _ _ hN₁ hN₂ hdisj)
    rwa [← Subcomodule.map_sup, Subcomodule.comap_map_subtype] at hsup'

/-- Direct-summand permanence of `IsContinuousComodule`. -/
theorem IsContinuousComodule.of_isSummand [hM : IsContinuousComodule R C M]
    {E : Subcomodule R C M} (hE : E.IsSummand) : IsContinuousComodule R C E where
  toIsCSComodule := IsCSComodule.of_isSummand hE
  hasCM2 A' K' hK' := fun ⟨eAK⟩ ↦ by
    have hAE := Subcomodule.map_subtype_le E A'
    have hKE := Subcomodule.map_subtype_le E K'
    have hK := (Subcomodule.isSummand_comap_subtype_iff hE hKE).mp
      (by rwa [Subcomodule.comap_map_subtype])
    let eSub (S : Subcomodule R C E) :=
      Subcomodule.equivMapOfInjective S (f := E.subtype) fun x y h ↦
        Subtype.ext (by simpa only [Subcomodule.subtype_apply] using h)
    have hA := hM.hasCM2 _ _ hK ⟨(eSub A').symm.trans (eAK.trans (eSub K'))⟩
    have hA' := (Subcomodule.isSummand_comap_subtype_iff hE hAE).mpr hA
    rwa [Subcomodule.comap_map_subtype] at hA'

/-- **Idempotent extension on quasi-continuous comodules**: over a flat coalgebra, every idempotent
endomorphism `e : Comodule.End R C N` of a subcomodule `N` of a quasi-continuous right comodule `M`
extends to an idempotent endomorphism `e' : Comodule.End R C M`. -/
theorem IsQuasiContinuousComodule.exists_isIdempotentElem_extends
    [hM : IsQuasiContinuousComodule R C M] (N : Subcomodule R C M)
    {e : End R C N} (he : IsIdempotentElem e) :
    ∃ e' : End R C M, IsIdempotentElem e' ∧ ∀ n : N, e' (n : M) = (e n : M) := by
  have hPeirce : IsCompl e.ker e.range := End.isCompl_ker_range he
  have hDisjN : Disjoint (e.range.map N.subtype) (e.ker.map N.subtype) := by
    rw [disjoint_iff, ← Subcomodule.map_subtype_inf,
      disjoint_iff.mp hPeirce.symm.disjoint, Subcomodule.map_bot]
  obtain ⟨Q₁, Q₂, hQ₁Closed, hQ₂Closed, hN₁Q₁, hN₂Q₂, hDisjQ₁₂, -, -⟩ :=
    Subcomodule.exists_isClosed_pair_of_disjoint hDisjN
  have hCS := isCSComodule_iff_forall_isClosed_isSummand.mp hM.toIsCSComodule
  obtain ⟨Q₃, hQ₁₂₃⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp
    (hM.hasCM3 Q₁ Q₂ (hCS Q₁ hQ₁Closed) (hCS Q₂ hQ₂Closed) hDisjQ₁₂)
  have hComplSub := Subcomodule.isCompl_toSubmodule.mpr
    (Subcomodule.isCompl_sup_right_of_isCompl hDisjQ₁₂ rfl hQ₁₂₃)
  refine ⟨Q₁.projection (Q₂ ⊔ Q₃) hComplSub,
    Q₁.isIdempotentElem_projection (Q₂ ⊔ Q₃) hComplSub, fun n ↦ ?_⟩
  have hsplit : (n : M) = (e n : M) + ((1 - e) n : M) := by
    rw [End.sub_apply, End.one_apply, AddSubgroupClass.coe_sub, add_sub_cancel]
  have hen : (e n : M) ∈ Q₁ := hN₁Q₁ (Subcomodule.mem_map.mpr ⟨e n, Hom.mem_range_self e n,
    Subcomodule.subtype_apply N (e n)⟩)
  have h1en : ((1 - e) n : M) ∈ Q₂ ⊔ Q₃ := Subcomodule.le_def.mp le_sup_left (hN₂Q₂
    (Subcomodule.mem_map.mpr ⟨(1 - e) n, End.ker_eq_range_one_sub he ▸ Hom.mem_range_self (1 - e) n,
      Subcomodule.subtype_apply N ((1 - e) n)⟩))
  rw [hsplit, map_add, Q₁.projection_apply_of_mem_left hComplSub hen,
    Q₁.projection_apply_of_mem_right hComplSub h1en, add_zero]

/-- Morphism-composition form of `IsQuasiContinuousComodule.exists_isIdempotentElem_extends`. -/
theorem IsQuasiContinuousComodule.exists_isIdempotentElem_comp_subtype
    [IsQuasiContinuousComodule R C M] (N : Subcomodule R C M)
    {e : End R C N} (he : IsIdempotentElem e) :
    ∃ e' : End R C M, IsIdempotentElem e' ∧ e'.comp N.subtype = N.subtype.comp e := by
  obtain ⟨e', he', h_ext⟩ := exists_isIdempotentElem_extends N he
  refine ⟨e', he', Hom.ext fun n ↦ ?_⟩
  rw [Hom.comp_apply, Hom.comp_apply, Subcomodule.subtype_apply, Subcomodule.subtype_apply]
  exact h_ext n

end HierarchyAndPermanence
end TauCeti.Comodule

/-! ### 4. Self-Coalgebra Bridge and Strict Hierarchy Separations over `ℤ` -/

namespace TauCeti.Comodule

section SelfCoalgebra
variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Over the self-coalgebra `C = R`, right counitality forces every right `R`-comodule coaction on
`M` to be `m ↦ m ⊗ₜ 1`. -/
theorem coact_self_eq_tmul_one [Comodule R R M] (m : M) :
    coact (R := R) (C := R) (M := M) m = m ⊗ₜ[R] (1 : R) := by
  have h := lTensor_counit_coact (R := R) (C := R) (M := M) m
  have hcounit : (Coalgebra.counit : R →ₗ[R] R) = LinearMap.id := rfl
  rwa [hcounit, LinearMap.lTensor_id, LinearMap.id_apply] at h

/-- Every `R`-module admits at most one right comodule structure over `C = R`. -/
instance instSubsingletonSelfCoalgebra : Subsingleton (Comodule R R M) where
  allEq ρ₁ ρ₂ := Comodule.ext (LinearMap.ext fun m ↦ by
    rw [@coact_self_eq_tmul_one R M _ _ _ ρ₁ m, @coact_self_eq_tmul_one R M _ _ _ ρ₂ m])

/-- Over `C = R`, every `R`-linear map between right `R`-comodules is automatically colinear. -/
def Hom.ofSelfCoalg [Comodule R R M] [Comodule R R N] (f : M →ₗ[R] N) : Hom R R M N where
  toLinearMap := f; map_coact := LinearMap.ext fun m ↦ by simp [coact_self_eq_tmul_one]

@[simp, grind =] theorem Hom.ofSelfCoalg_apply [Comodule R R M] [Comodule R R N]
    (f : M →ₗ[R] N) (m : M) : Hom.ofSelfCoalg f m = f m := rfl

/-- Over `C = R`, every `R`-linear equivalence lifts to a right `R`-comodule equivalence. -/
def Equiv.ofSelfCoalg [Comodule R R M] [Comodule R R N] (e : M ≃ₗ[R] N) : Equiv R R M N where
  toLinearEquiv := e; map_coact' := (Hom.ofSelfCoalg e.toLinearMap).map_coact

@[simp, grind =] theorem Equiv.ofSelfCoalg_apply [Comodule R R M] [Comodule R R N]
    (e : M ≃ₗ[R] N) (m : M) : Equiv.ofSelfCoalg e m = e m := rfl

end SelfCoalgebra
end TauCeti.Comodule

namespace TauCeti.Subcomodule

section SelfCoalgebra
variable {R : Type u} {M : Type v} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [Comodule R R M]

/-- Over the self-coalgebra `C = R`, subcomodules of `M` are canonically order-isomorphic to
`R`-submodules of `M`. -/
def selfCoalgOrderIso : Subcomodule R R M ≃o Submodule R M where
  toFun A := A.toSubmodule
  invFun S := { carrier := S, coact_mem' := fun m hm ↦
    ⟨(⟨m, hm⟩ : S) ⊗ₜ[R] (1 : R), by simp [Comodule.coact_self_eq_tmul_one]⟩ }
  left_inv _ := ext fun _ ↦ Iff.rfl
  right_inv _ := rfl
  map_rel_iff' := toSubmodule_le_toSubmodule

@[simp, grind =] theorem selfCoalgOrderIso_apply (A : Subcomodule R R M) :
    selfCoalgOrderIso A = A.toSubmodule := rfl

@[simp, grind =] theorem selfCoalgOrderIso_symm_toSubmodule (S : Submodule R M) :
    ((selfCoalgOrderIso (R := R) (M := M)).symm S).toSubmodule = S := rfl

@[simp] theorem mem_selfCoalgOrderIso_symm {S : Submodule R M} {m : M} :
    m ∈ (selfCoalgOrderIso (R := R) (M := M)).symm S ↔ m ∈ S := Iff.rfl

/-- Over `C = R`, subcomodule essentiality agrees with `TauCeti.IsEssential` on submodules. -/
theorem isEssential_selfCoalg_iff {N : Subcomodule R R M} :
    N.IsEssential ↔ TauCeti.IsEssential N.toSubmodule := by
  rw [isEssential_iff_eq_bot, TauCeti.isEssential_iff]
  refine ⟨fun h K hNK ↦ ?_, fun h L hLN ↦ toSubmodule_eq_bot.mp
    (h L.toSubmodule (inf_comm N.toSubmodule L.toSubmodule ▸ hLN))⟩
  have hbot := h (selfCoalgOrderIso.symm K) (by
    rw [selfCoalgOrderIso_symm_toSubmodule, inf_comm]; exact hNK)
  simpa only [← toSubmodule_eq_bot, selfCoalgOrderIso_symm_toSubmodule] using hbot

theorem isSummand_selfCoalg_iff {N : Subcomodule R R M} :
    N.IsSummand ↔ ∃ Q : Submodule R M, IsCompl N.toSubmodule Q :=
  ⟨fun ⟨K', hK'⟩ ↦ ⟨K'.toSubmodule, hK'⟩, fun ⟨Q, hQ⟩ ↦ ⟨selfCoalgOrderIso.symm Q, hQ⟩⟩

end SelfCoalgebra
end TauCeti.Subcomodule

namespace TauCeti.Comodule

section RegularIntWitness

/-- `ℤ` equipped with its regular `ℤ`-comodule structure `Comodule.instSelf` is uniform. -/
theorem isUniformComodule_int : IsUniformComodule ℤ ℤ ℤ where
  nontrivial := inferInstance
  isEssential_of_ne_bot A hA := by
    rw [Subcomodule.isEssential_selfCoalg_iff, TauCeti.isEssential_iff]
    obtain ⟨a, haA, ha0⟩ := Subcomodule.ne_bot_iff.mp hA
    refine fun K hAK ↦ (Submodule.eq_bot_iff K).mpr fun b hbK ↦ ?_
    have h1 : b • a ∈ A.toSubmodule := A.toSubmodule.smul_mem b haA
    have h2 : a • b ∈ K := K.smul_mem a hbK
    rw [zsmul_eq_mul, Int.cast_id, mul_comm] at h1
    rw [zsmul_eq_mul, Int.cast_id] at h2
    have hmem : a * b ∈ A.toSubmodule ⊓ K := ⟨h1, h2⟩
    rw [hAK, Submodule.mem_bot] at hmem
    exact (mul_eq_zero.mp hmem).resolve_left ha0

/-- `ℤ` is a CS (extending) right `ℤ`-comodule. -/
theorem isCSComodule_int : IsCSComodule ℤ ℤ ℤ :=
  have _ : IsUniformComodule ℤ ℤ ℤ := isUniformComodule_int; IsUniformComodule.isCSComodule

/-- `ℤ` is a quasi-continuous right `ℤ`-comodule. -/
theorem isQuasiContinuousComodule_int : IsQuasiContinuousComodule ℤ ℤ ℤ :=
  have _ : IsUniformComodule ℤ ℤ ℤ := isUniformComodule_int
  IsUniformComodule.isQuasiContinuousComodule

/-- `ℤ` is **not** a continuous right `ℤ`-comodule: `2ℤ` is isomorphic to `ℤ` yet is not a direct
summand of `ℤ`. -/
theorem not_isContinuousComodule_int : ¬ IsContinuousComodule ℤ ℤ ℤ := by
  intro hCont
  let f2 : ℤ →ₗ[ℤ] ℤ := LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)
  have hf2_inj : Function.Injective f2 := fun x y hxy ↦ by
    change x • (2 : ℤ) = y • (2 : ℤ) at hxy
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id] at hxy; omega
  set A : Subcomodule ℤ ℤ ℤ := Subcomodule.selfCoalgOrderIso.symm (LinearMap.range f2)
  let eLin : ↥A ≃ₗ[ℤ] ↥(⊤ : Subcomodule ℤ ℤ ℤ) :=
    (LinearEquiv.ofInjective f2 hf2_inj).symm.trans (LinearEquiv.ofTop _ rfl).symm
  rcases isUniformComodule_int.eq_bot_or_eq_top_of_isSummand
      (hCont.hasCM2 A ⊤ Subcomodule.isSummand_top ⟨Equiv.ofSelfCoalg eLin⟩) with hbot | htop
  · have h2 : (2 : ℤ) ∈ A := Subcomodule.mem_selfCoalgOrderIso_symm.mpr ⟨1, one_smul ℤ 2⟩
    rw [hbot, Subcomodule.mem_bot] at h2; omega
  · obtain ⟨n, hn⟩ := Subcomodule.mem_selfCoalgOrderIso_symm.mp (htop ▸ Subcomodule.mem_top 1)
    change n • (2 : ℤ) = 1 at hn
    rw [zsmul_eq_mul, Int.cast_id] at hn; omega

end RegularIntWitness

section TrivialIntSeparations
attribute [local instance] Comodule.trivial

private theorem rat_den_zsmul (q : ℚ) : (q.den : ℤ) • q = (q.num : ℚ) := by
  have hdn : ((q.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  calc
    (q.den : ℤ) • q = ((q.den : ℕ) : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
      rw [zsmul_eq_mul, Int.cast_natCast]; congr 1; exact q.num_div_den.symm
    _ = (q.num : ℚ) := mul_div_cancel₀ (q.num : ℚ) hdn

/-- `ℚ` equipped with `Comodule.trivial` over `C = ℤ` is a uniform right `ℤ`-comodule. -/
theorem isUniformComodule_rat : IsUniformComodule ℤ ℤ ℚ where
  nontrivial := inferInstance
  isEssential_of_ne_bot A hA := by
    rw [Subcomodule.isEssential_selfCoalg_iff, TauCeti.isEssential_iff]
    obtain ⟨q, hqA, hq0⟩ := Subcomodule.ne_bot_iff.mp hA
    have hq_mem : (q.num : ℚ) ∈ A.toSubmodule :=
      rat_den_zsmul q ▸ A.toSubmodule.smul_mem (q.den : ℤ) hqA
    refine fun K hAK ↦ (Submodule.eq_bot_iff K).mpr fun x hxK ↦ by_contra fun hx0 ↦ ?_
    have hx_mem : (x.num : ℚ) ∈ K := rat_den_zsmul x ▸ K.smul_mem (x.den : ℤ) hxK
    have h1 : ((q.num * x.num : ℤ) : ℚ) ∈ A.toSubmodule := by
      rw [Int.cast_mul, mul_comm, ← zsmul_eq_mul]; exact A.toSubmodule.smul_mem x.num hq_mem
    have h2 : ((q.num * x.num : ℤ) : ℚ) ∈ K := by
      rw [Int.cast_mul, ← zsmul_eq_mul]; exact K.smul_mem q.num hx_mem
    have hprod : ((q.num * x.num : ℤ) : ℚ) ∈ A.toSubmodule ⊓ K := ⟨h1, h2⟩
    rw [hAK, Submodule.mem_bot, Int.cast_eq_zero] at hprod
    exact mul_ne_zero (Rat.num_ne_zero.mpr hq0) (Rat.num_ne_zero.mpr hx0) hprod

/-- `ℚ` is a continuous right `ℤ`-comodule. -/
theorem isContinuousComodule_rat : IsContinuousComodule ℤ ℤ ℚ := by
  have hUnif := isUniformComodule_rat
  refine { toIsCSComodule := hUnif.isCSComodule, hasCM2 := fun A K hK ⟨eAK⟩ ↦ ?_ }
  rcases hUnif.eq_bot_or_eq_top_of_isSummand hK with rfl | rfl
  · have hA_bot : A = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subcomodule.mem_bot.mpr <| by
      have h0 : eAK ⟨x, hx⟩ = 0 := Subtype.ext (Subcomodule.mem_bot.mp (eAK ⟨x, hx⟩).property)
      exact congrArg Subtype.val (EquivLike.injective eAK (h0.trans (map_zero eAK).symm))
    exact hA_bot ▸ Subcomodule.isSummand_bot
  · let f : ℚ ≃ₗ[ℤ] ↥A :=
      (LinearEquiv.ofTop (⊤ : Submodule ℤ ℚ) rfl).symm.trans eAK.symm.toLinearEquiv
    set r : ℚ := (f 1 : ℚ)
    have hr0 : r ≠ 0 := fun h0 ↦ one_ne_zero (f.injective (Subtype.ext (by
      simpa only [r, ZeroMemClass.coe_zero, map_zero] using h0)))
    have hf_apply (q : ℚ) : (f q : ℚ) = q * r := by
      have hdn : ((q.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      apply mul_left_cancel₀ (by exact_mod_cast q.den_ne_zero : ((q.den : ℤ) : ℚ) ≠ 0)
      have hq : (q.den : ℤ) • q = q.num • (1 : ℚ) := by rw [rat_den_zsmul, zsmul_eq_mul, mul_one]
      have hfq := congrArg (fun z : ↥A ↦ (z : ℚ)) (map_zsmul f (q.den : ℤ) q)
      rw [hq, congrArg (fun z : ↥A ↦ (z : ℚ)) (map_zsmul f q.num (1 : ℚ))] at hfq
      calc
        ((q.den : ℤ) : ℚ) * (f q : ℚ) = (q.den : ℤ) • (f q : ℚ) := (zsmul_eq_mul _ _).symm
        _ = (q.num : ℚ) * r := hfq.symm.trans (zsmul_eq_mul _ _)
        _ = ((q.den : ℕ) : ℚ) * (((q.num : ℚ) / (q.den : ℚ)) * r) := by
          rw [← mul_assoc, mul_div_cancel₀ (q.num : ℚ) hdn]
        _ = ((q.den : ℤ) : ℚ) * (q * r) := by rw [Int.cast_natCast, q.num_div_den]
    have hA_top : A = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      have hy : (f (y / r) : ℚ) = y := by rw [hf_apply, div_mul_cancel₀ y hr0]
      exact hy ▸ (f (y / r)).property
    exact hA_top ▸ Subcomodule.isSummand_top

/-- `ℚ` is **not** a completely reducible right `ℤ`-comodule. -/
theorem not_isCompletelyReducible_rat : ¬ IsCompletelyReducible ℤ ℤ ℚ := by
  intro hCR
  set Z : Subcomodule ℤ ℤ ℚ := Subcomodule.selfCoalgOrderIso.symm (Submodule.span ℤ {(1 : ℚ)})
  rcases isUniformComodule_rat.eq_bot_or_eq_top_of_isSummand (hCR.exists_isCompl Z) with hbot | htop
  · have h1 : (1 : ℚ) ∈ Z := Submodule.subset_span (Set.mem_singleton 1)
    rw [hbot, Subcomodule.mem_bot] at h1; exact one_ne_zero h1
  · obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp (htop ▸ Subcomodule.mem_top (1 / 2 : ℚ))
    rw [zsmul_eq_mul, mul_one] at hn
    have h2n : 2 * n = 1 := by exact_mod_cast (by rw [Int.cast_mul, Int.cast_ofNat, hn]; norm_num :
      ((2 * n : ℤ) : ℚ) = 1)
    omega

private theorem mem_span_of_four_zsmul_zero {G : Type*} [AddCommGroup G] {g x : G}
    (hg : (4 : ℤ) • g = 0) :
    x ∈ Submodule.span ℤ {g} ↔ x = 0 ∨ x = g ∨ x = (2 : ℤ) • g ∨ x = (3 : ℤ) • g := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hdiv : 4 * (a / 4) + a % 4 = a := by omega
    have hmod : a • g = (a % 4) • g := by
      conv_lhs => rw [← hdiv]
      rw [add_smul, mul_comm, mul_smul, hg, smul_zero, zero_add]
    rw [← ha, hmod]
    rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with h | h | h | h
    exacts [Or.inl (by rw [h, zero_smul]), Or.inr (Or.inl (by rw [h, one_smul])),
      Or.inr (Or.inr (Or.inl (by rw [h]))), Or.inr (Or.inr (Or.inr (by rw [h])))]
  · rcases h with rfl | hx | hx | hx
    exacts [⟨0, zero_smul ℤ g⟩, ⟨1, hx ▸ one_smul ℤ g⟩, ⟨2, hx.symm⟩, ⟨3, hx.symm⟩]

private theorem zcomb_contra {G : Type*} [AddCommGroup G] {S : Submodule ℤ G} {x y z : G}
    (a b : ℤ) (hz : z ∉ S) (hx : x ∈ S) (hy : y ∈ S) (h : a • x + b • y = z) : False :=
  hz (h ▸ S.add_mem (S.smul_mem a hx) (S.smul_mem b hy))

private theorem zmod24_cases (x : ZMod 2 × ZMod 4) :
    x = (0, 0) ∨ x = (0, 1) ∨ x = (0, 2) ∨ x = (0, 3) ∨
      x = (1, 0) ∨ x = (1, 1) ∨ x = (1, 2) ∨ x = (1, 3) := by
  rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private theorem zmod24_mem_span (g x : ZMod 2 × ZMod 4) :
    x ∈ Submodule.span ℤ {g} ↔ x = 0 ∨ x = g ∨ x = (2 : ℤ) • g ∨ x = (3 : ℤ) • g :=
  mem_span_of_four_zsmul_zero (by rcases zmod24_cases g with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem isCompl_span_zmod24 (g c : ZMod 2 × ZMod 4)
    (hdisj : ∀ x : ZMod 2 × ZMod 4,
      (x = 0 ∨ x = g ∨ x = (2 : ℤ) • g ∨ x = (3 : ℤ) • g) →
        (x = 0 ∨ x = c ∨ x = (2 : ℤ) • c ∨ x = (3 : ℤ) • c) → x = 0)
    (hsup : ∀ x : ZMod 2 × ZMod 4, ∃ a b : Fin 4, (a.val : ℤ) • g + (b.val : ℤ) • c = x) :
    IsCompl (Submodule.span ℤ {g}) (Submodule.span ℤ {c}) :=
  isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦
    hdisj x ((zmod24_mem_span g x).mp hx₁) ((zmod24_mem_span c x).mp hx₂),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ let ⟨a, b, hab⟩ := hsup x
      Submodule.mem_sup.mpr ⟨(a.val : ℤ) • g, Submodule.mem_span_singleton.mpr ⟨a.val, rfl⟩,
        (b.val : ℤ) • c, Submodule.mem_span_singleton.mpr ⟨b.val, rfl⟩, hab⟩)⟩

private theorem isCompl_zmod24_10_01 :
    IsCompl (Submodule.span ℤ {((1 : ZMod 2), (0 : ZMod 4))})
      (Submodule.span ℤ {((0 : ZMod 2), (1 : ZMod 4))}) :=
  isCompl_span_zmod24 (1, 0) (0, 1) (by decide) (by decide)

private theorem isCompl_zmod24_12_01 :
    IsCompl (Submodule.span ℤ {((1 : ZMod 2), (2 : ZMod 4))})
      (Submodule.span ℤ {((0 : ZMod 2), (1 : ZMod 4))}) :=
  isCompl_span_zmod24 (1, 2) (0, 1) (by decide) (by decide)

private theorem isCompl_zmod24_11_10 :
    IsCompl (Submodule.span ℤ {((1 : ZMod 2), (1 : ZMod 4))})
      (Submodule.span ℤ {((1 : ZMod 2), (0 : ZMod 4))}) :=
  isCompl_span_zmod24 (1, 1) (1, 0) (by decide) (by decide)

/-- `(ℤ/2ℤ) × (ℤ/4ℤ)` is a CS (extending) right `ℤ`-comodule. -/
theorem isCSComodule_zmod2_prod_zmod4 : IsCSComodule ℤ ℤ (ZMod 2 × ZMod 4) := ⟨fun A ↦ by
  have self_sum {g c : ZMod 2 × ZMod 4} (hc : IsCompl (Submodule.span ℤ {g}) (Submodule.span ℤ {c}))
      (hEq : A.toSubmodule = Submodule.span ℤ {g}) :
      ∃ K : Subcomodule ℤ ℤ (ZMod 2 × ZMod 4), K.IsSummand ∧ A.IsEssentialIn K :=
    ⟨A, Subcomodule.isSummand_selfCoalg_iff.mpr ⟨_, hEq ▸ hc⟩, Subcomodule.isEssentialIn_self A⟩
  have span_le {g : ZMod 2 × ZMod 4} (hg : g ∈ A.toSubmodule) :
      Submodule.span ℤ {g} ≤ A.toSubmodule :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)
  have mul2_odd {x : ZMod 2 × ZMod 4} (hx : x = (0, 1) ∨ x = (0, 3) ∨ x = (1, 1) ∨ x = (1, 3)) :
      (2 : ℤ) • x = (0, 2) := by rcases hx with rfl | rfl | rfl | rfl <;> decide
  by_cases h02 : ((0 : ZMod 2), (2 : ZMod 4)) ∈ A.toSubmodule
  · by_cases h01 : ((0 : ZMod 2), (1 : ZMod 4)) ∈ A.toSubmodule
    · by_cases h10 : ((1 : ZMod 2), (0 : ZMod 4)) ∈ A.toSubmodule
      · have htop : A = ⊤ := Subcomodule.toSubmodule_eq_top.mp (eq_top_iff.mpr fun x _ ↦
          sup_le (span_le h10) (span_le h01) (isCompl_zmod24_10_01.sup_eq_top ▸ Submodule.mem_top))
        subst htop; exact ⟨⊤, Subcomodule.isSummand_top, Subcomodule.isEssentialIn_self ⊤⟩
      · refine self_sum isCompl_zmod24_10_01.symm (le_antisymm (fun x hx ↦ ?_) (span_le h01))
        rw [zmod24_mem_span]
        rcases zmod24_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl (by decide))),
          Or.inr (Or.inr (Or.inr (by decide))), False.elim (h10 hx),
          False.elim (zcomb_contra 1 (-1) h10 hx h01 (by decide)),
          False.elim (zcomb_contra 1 (-1) h10 hx h02 (by decide)),
          False.elim (zcomb_contra 1 1 h10 hx h01 (by decide))]
    · by_cases h11 : ((1 : ZMod 2), (1 : ZMod 4)) ∈ A.toSubmodule
      · refine self_sum isCompl_zmod24_11_10 (le_antisymm (fun x hx ↦ ?_) (span_le h11))
        rw [zmod24_mem_span]
        rcases zmod24_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, False.elim (h01 hx), Or.inr (Or.inr (Or.inl (by decide))),
          False.elim (zcomb_contra (-1) 0 h01 hx h11 (by decide)),
          False.elim (zcomb_contra 1 (-1) h01 h11 hx (by decide)), Or.inr (Or.inl rfl),
          False.elim (zcomb_contra 1 (-1) h01 hx h11 (by decide)),
          Or.inr (Or.inr (Or.inr (by decide)))]
      · by_cases h10 : ((1 : ZMod 2), (0 : ZMod 4)) ∈ A.toSubmodule
        · refine ⟨⊤, Subcomodule.isSummand_top, ?_⟩
          rw [Subcomodule.isEssentialIn_top_iff, Subcomodule.isEssential_selfCoalg_iff,
            TauCeti.isEssential_iff_forall_exists_smul]
          intro x hx0
          rcases zmod24_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [False.elim (hx0 rfl), ⟨2, (mul2_odd (Or.inl rfl)).symm ▸ h02, by decide⟩,
            ⟨1, (one_smul ℤ ((0 : ZMod 2), (2 : ZMod 4))).symm ▸ h02, by decide⟩,
            ⟨2, (mul2_odd (Or.inr (Or.inl rfl))).symm ▸ h02, by decide⟩,
            ⟨1, (one_smul ℤ ((1 : ZMod 2), (0 : ZMod 4))).symm ▸ h10, by decide⟩,
            ⟨2, (mul2_odd (Or.inr (Or.inr (Or.inl rfl)))).symm ▸ h02, by decide⟩,
            ⟨1, (show (1 : ℤ) • ((1 : ZMod 2), (2 : ZMod 4)) = (1, 0) + (0, 2) by decide) ▸
              A.toSubmodule.add_mem h10 h02, by decide⟩,
            ⟨2, (mul2_odd (Or.inr (Or.inr (Or.inr rfl)))).symm ▸ h02, by decide⟩]
        · set C₁ : Subcomodule ℤ ℤ (ZMod 2 × ZMod 4) :=
            Subcomodule.selfCoalgOrderIso.symm (Submodule.span ℤ {(0, 1)})
          refine ⟨C₁, Subcomodule.isSummand_selfCoalg_iff.mpr ⟨_, isCompl_zmod24_10_01.symm⟩,
            fun x hx ↦ ?_, fun L hLC₁ hL0 hLA ↦ hL0 ?_⟩
          · change x ∈ Submodule.span ℤ {((0 : ZMod 2), (1 : ZMod 4))}
            rw [zmod24_mem_span]
            rcases zmod24_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            exacts [Or.inl rfl, False.elim (h01 hx), Or.inr (Or.inr (Or.inl (by decide))),
              False.elim (zcomb_contra (-1) 0 h01 hx h02 (by decide)),
              False.elim (h10 hx), False.elim (h11 hx),
              False.elim (zcomb_contra 1 (-1) h10 hx h02 (by decide)),
              False.elim (zcomb_contra (-1) 0 h11 hx h02 (by decide))]
          · obtain ⟨x, hxL, hx0⟩ := Subcomodule.ne_bot_iff.mp hL0
            have h02L : ((0 : ZMod 2), (2 : ZMod 4)) ∈ L.toSubmodule := by
              rcases (zmod24_mem_span (0, 1) x).mp (hLC₁ hxL) with rfl | rfl | h2 | h3
              · exact False.elim (hx0 rfl)
              · exact mul2_odd (Or.inl rfl) ▸ L.toSubmodule.smul_mem 2 hxL
              · exact (show (2 : ℤ) • ((0 : ZMod 2), (1 : ZMod 4)) = (0, 2) by decide) ▸ h2 ▸ hxL
              · have hx3 : x = (0, 3) :=
                  h3.trans (show (3 : ℤ) • ((0 : ZMod 2), (1 : ZMod 4)) = (0, 3) by decide)
                exact mul2_odd (Or.inr (Or.inl rfl)) ▸ hx3 ▸ L.toSubmodule.smul_mem 2 hxL
            have hmem : ((0 : ZMod 2), (2 : ZMod 4)) ∈ L.toSubmodule ⊓ A.toSubmodule := ⟨h02L, h02⟩
            rw [hLA, Submodule.mem_bot] at hmem; exact absurd hmem (by decide)
  · have hmem_cases {x : ZMod 2 × ZMod 4} (hx : x ∈ A.toSubmodule) :
        x = (0, 0) ∨ x = (1, 0) ∨ x = (1, 2) := by
      rcases zmod24_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, False.elim (h02 (mul2_odd (Or.inl rfl) ▸ A.toSubmodule.smul_mem 2 hx)),
        False.elim (h02 hx),
        False.elim (h02 (mul2_odd (Or.inr (Or.inl rfl)) ▸ A.toSubmodule.smul_mem 2 hx)),
        Or.inr (Or.inl rfl),
        False.elim (h02 (mul2_odd (Or.inr (Or.inr (Or.inl rfl))) ▸ A.toSubmodule.smul_mem 2 hx)),
        Or.inr (Or.inr rfl),
        False.elim (h02 (mul2_odd (Or.inr (Or.inr (Or.inr rfl))) ▸ A.toSubmodule.smul_mem 2 hx))]
    by_cases h10 : ((1 : ZMod 2), (0 : ZMod 4)) ∈ A.toSubmodule
    · refine self_sum isCompl_zmod24_10_01 (le_antisymm (fun x hx ↦ ?_) (span_le h10))
      rcases hmem_cases hx with rfl | rfl | rfl
      exacts [zero_mem _, Submodule.subset_span (Set.mem_singleton _),
        False.elim (zcomb_contra 1 (-1) h02 hx h10 (by decide))]
    · by_cases h12 : ((1 : ZMod 2), (2 : ZMod 4)) ∈ A.toSubmodule
      · refine self_sum isCompl_zmod24_12_01 (le_antisymm (fun x hx ↦ ?_) (span_le h12))
        rcases hmem_cases hx with rfl | rfl | rfl
        exacts [zero_mem _, False.elim (h10 hx), Submodule.subset_span (Set.mem_singleton _)]
      · have hbot : A = ⊥ := Subcomodule.toSubmodule_eq_bot.mp ((Submodule.eq_bot_iff _).mpr
          fun x hx ↦ by
            rcases hmem_cases hx with rfl | rfl | rfl
            exacts [rfl, False.elim (h10 hx), False.elim (h12 hx)])
        subst hbot; exact ⟨⊥, Subcomodule.isSummand_bot, Subcomodule.isEssentialIn_self ⊥⟩⟩

/-- `(ℤ/2ℤ) × (ℤ/4ℤ)` is **not** a quasi-continuous right `ℤ`-comodule: the disjoint summands
`⟨(1, 0)⟩` and `⟨(1, 2)⟩` sum to the socle, which is not a direct summand. -/
theorem not_isQuasiContinuousComodule_zmod2_prod_zmod4 :
    ¬ IsQuasiContinuousComodule ℤ ℤ (ZMod 2 × ZMod 4) := by
  intro hQC
  set S₁ : Submodule ℤ (ZMod 2 × ZMod 4) := Submodule.span ℤ {((1 : ZMod 2), (0 : ZMod 4))}
  set S₂ : Submodule ℤ (ZMod 2 × ZMod 4) := Submodule.span ℤ {((1 : ZMod 2), (2 : ZMod 4))}
  set N₁ : Subcomodule ℤ ℤ (ZMod 2 × ZMod 4) := Subcomodule.selfCoalgOrderIso.symm S₁
  set N₂ : Subcomodule ℤ ℤ (ZMod 2 × ZMod 4) := Subcomodule.selfCoalgOrderIso.symm S₂
  have hN₁ : N₁.IsSummand := Subcomodule.isSummand_selfCoalg_iff.mpr ⟨_, isCompl_zmod24_10_01⟩
  have hN₂ : N₂.IsSummand := Subcomodule.isSummand_selfCoalg_iff.mpr ⟨_, isCompl_zmod24_12_01⟩
  have hdisj : Disjoint N₁ N₂ := Subcomodule.disjoint_toSubmodule.mp <|
    Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦
      (show ∀ x : ZMod 2 × ZMod 4,
        (x = 0 ∨ x = (1, 0) ∨ x = (2 : ℤ) • (1, 0) ∨ x = (3 : ℤ) • (1, 0)) →
        (x = 0 ∨ x = (1, 2) ∨ x = (2 : ℤ) • (1, 2) ∨ x = (3 : ℤ) • (1, 2)) → x = 0 by decide) x
        ((zmod24_mem_span (1, 0) x).mp hx₁) ((zmod24_mem_span (1, 2) x).mp hx₂)
  obtain ⟨T, hT⟩ := Subcomodule.isSummand_selfCoalg_iff.mp (hQC.hasCM3 N₁ N₂ hN₁ hN₂ hdisj)
  rw [Subcomodule.sup_toSubmodule, Subcomodule.selfCoalgOrderIso_symm_toSubmodule,
    Subcomodule.selfCoalgOrderIso_symm_toSubmodule] at hT
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp
    (hT.sup_eq_top ▸ Submodule.mem_top : ((0 : ZMod 2), (1 : ZMod 4)) ∈ (S₁ ⊔ S₂) ⊔ T)
  have h2s : (2 : ℤ) • s = 0 := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [smul_add, smul_comm (2 : ℤ) a, smul_comm (2 : ℤ) b,
      show (2 : ℤ) • ((1 : ZMod 2), (0 : ZMod 4)) = 0 by decide,
      show (2 : ℤ) • ((1 : ZMod 2), (2 : ZMod 4)) = 0 by decide, smul_zero, smul_zero, add_zero]
  have h02_T : ((0 : ZMod 2), (2 : ZMod 4)) ∈ T := by
    have h2 := congrArg ((2 : ℤ) • ·) hst
    rw [smul_add, h2s, zero_add] at h2
    exact (h2.trans (show (2 : ℤ) • ((0 : ZMod 2), (1 : ZMod 4)) = (0, 2) by decide)) ▸
      T.smul_mem 2 ht
  have h02_S : ((0 : ZMod 2), (2 : ZMod 4)) ∈ S₁ ⊔ S₂ :=
    (show ((1 : ZMod 2), (0 : ZMod 4)) + (1, 2) = (0, 2) by decide) ▸
      add_mem (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  have hmem : ((0 : ZMod 2), (2 : ZMod 4)) ∈ (S₁ ⊔ S₂) ⊓ T := ⟨h02_S, h02_T⟩
  rw [hT.inf_eq_bot, Submodule.mem_bot] at hmem
  exact absurd hmem (by decide)

private theorem zmod28_dichotomy :
    ∀ x : ZMod 2 × ZMod 8,
      (∃ m : Fin 4, (m.val : ℤ) • ((1 : ZMod 2), (2 : ZMod 8)) = x) ∨
        ∃ m k : Fin 4, (m.val : ℤ) • ((1 : ZMod 2), (2 : ZMod 8)) - (k.val : ℤ) • x = (1, 0) :=
  by decide

/-- `(ℤ/2ℤ) × (ℤ/8ℤ)` is **not** a CS (extending) right `ℤ`-comodule: `⟨(1, 2)⟩` is closed yet is
not a direct summand. -/
theorem not_isCSComodule_zmod2_prod_zmod8 : ¬ IsCSComodule ℤ ℤ (ZMod 2 × ZMod 8) := by
  rw [isCSComodule_iff_forall_isClosed_isSummand]
  intro hCS
  set Hsub : Submodule ℤ (ZMod 2 × ZMod 8) := Submodule.span ℤ {((1 : ZMod 2), (2 : ZMod 8))}
  set H : Subcomodule ℤ ℤ (ZMod 2 × ZMod 8) := Subcomodule.selfCoalgOrderIso.symm Hsub
  have h12 : ((1 : ZMod 2), (2 : ZMod 8)) ∈ Hsub := Submodule.subset_span (Set.mem_singleton _)
  have h04 : ((0 : ZMod 2), (4 : ZMod 8)) ∈ Hsub :=
    (show (2 : ℤ) • ((1 : ZMod 2), (2 : ZMod 8)) = (0, 4) by decide) ▸ Hsub.smul_mem 2 h12
  have h10_disj : Submodule.span ℤ {((1 : ZMod 2), (0 : ZMod 8))} ⊓ Hsub = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x ⟨hx₁, hx₂⟩ ↦
      (show ∀ x : ZMod 2 × ZMod 8,
        (x = 0 ∨ x = (1, 0) ∨ x = (2 : ℤ) • (1, 0) ∨ x = (3 : ℤ) • (1, 0)) →
        (x = 0 ∨ x = (1, 2) ∨ x = (2 : ℤ) • (1, 2) ∨ x = (3 : ℤ) • (1, 2)) → x = 0 by decide) x
        ((mem_span_of_four_zsmul_zero (by decide)).mp hx₁)
        ((mem_span_of_four_zsmul_zero (by decide)).mp hx₂)
  have hClosed : H.IsClosed := fun K hHK ↦ by
    obtain ⟨hHK_le, hHK_ess⟩ := Subcomodule.isEssentialIn_iff_eq_bot.mp hHK
    have h10_not_mem : ((1 : ZMod 2), (0 : ZMod 8)) ∉ K.toSubmodule := fun h10K ↦ by
      set L₁₀ : Subcomodule ℤ ℤ (ZMod 2 × ZMod 8) :=
        Subcomodule.selfCoalgOrderIso.symm (Submodule.span ℤ {((1 : ZMod 2), (0 : ZMod 8))})
      have hL₁₀_bot : L₁₀ = ⊥ := hHK_ess L₁₀
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h10K)) h10_disj
      have hmem : ((1 : ZMod 2), (0 : ZMod 8)) ∈ L₁₀ := Submodule.subset_span (Set.mem_singleton _)
      rw [hL₁₀_bot, Subcomodule.mem_bot] at hmem; exact absurd hmem (by decide)
    refine le_antisymm hHK_le fun x hxK ↦ ?_
    rcases zmod28_dichotomy x with ⟨m, rfl⟩ | ⟨m, k, hmk⟩
    · exact Hsub.smul_mem (m.val : ℤ) h12
    · exact False.elim (zcomb_contra (m.val : ℤ) (-(k.val : ℤ)) h10_not_mem (hHK_le h12) hxK
        (by rwa [neg_smul, ← sub_eq_add_neg]))
  obtain ⟨T, hT⟩ := Subcomodule.isSummand_selfCoalg_iff.mp (hCS H hClosed)
  rw [Subcomodule.selfCoalgOrderIso_symm_toSubmodule] at hT
  obtain ⟨h, hhH, t, htT, hht⟩ := Submodule.mem_sup.mp
    (hT.sup_eq_top ▸ Submodule.mem_top : ((0 : ZMod 2), (1 : ZMod 8)) ∈ Hsub ⊔ T)
  have h4h : (4 : ℤ) • h = 0 := by
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hhH
    rw [smul_comm (4 : ℤ) k, show (4 : ℤ) • ((1 : ZMod 2), (2 : ZMod 8)) = 0 by decide, smul_zero]
  have h04_T : ((0 : ZMod 2), (4 : ZMod 8)) ∈ T := by
    have h4 := congrArg ((4 : ℤ) • ·) hht
    rw [smul_add, h4h, zero_add] at h4
    exact (h4.trans (show (4 : ℤ) • ((0 : ZMod 2), (1 : ZMod 8)) = (0, 4) by decide)) ▸
      T.smul_mem 4 htT
  have hmem : ((0 : ZMod 2), (4 : ZMod 8)) ∈ Hsub ⊓ T := ⟨h04, h04_T⟩
  rw [hT.inf_eq_bot, Submodule.mem_bot] at hmem
  exact absurd hmem (by decide)

end TrivialIntSeparations
end TauCeti.Comodule
