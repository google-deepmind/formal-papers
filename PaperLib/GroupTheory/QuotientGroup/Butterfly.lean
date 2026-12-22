module

public import Mathlib.Order.RelSeries
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Algebra.Group.Subgroup.ModularLaw

/-!
# Zassenhaus's Butterfly Lemma and Schreier's Subnormal Refinement Theorem

In an arbitrary group `G`, subgroup normality is not transitive and `Subgroup G` need not be
modular. Nevertheless, relative normality (`Subgroup.IsNormalStep`) interacts cleanly with
intersections and normalized joins: given `A' ⊴ A` and `B' ⊴ B`, the induced wings
`A' ⊔ (A ⊓ B') ⊴ A' ⊔ (A ⊓ B)` and `B' ⊔ (A' ⊓ B) ⊴ B' ⊔ (A ⊓ B)` have canonically isomorphic
factor groups via `(A ⊓ B) ⧸ ((A' ⊓ B) ⊔ (A ⊓ B'))`, yielding Schreier's refinement theorem.

## Main declarations

* `Subgroup.IsNormalStep`, `Subgroup.SubnormalSeries`: relative normal steps and subnormal series
  from `⊥` to `⊤` with `Factor`, `IsRefinement`, and `Equivalent`.
* `Subgroup.coe_sup_of_isNormalStep_left`, `Subgroup.isNormalStep_sup_inf_right`,
  `Subgroup.isNormalStep_sup_inf_left`, `Subgroup.isNormalStep_butterfly_spine`,
  `Subgroup.butterfly_inf_sup_eq`: butterfly pointwise joins, relative normality, and spine meet.
* `QuotientGroup.butterflySpineLeftMulEquiv`, `QuotientGroup.zassenhausButterflyMulEquiv`:
  Zassenhaus spine and symmetric butterfly group isomorphisms.
* `Subgroup.SubnormalSeries.exists_common_refinement`: **Schreier's refinement theorem**.
* `Subgroup.dihedralFourSubnormalSeries`, `Subgroup.not_normal_dihedralFourReflSubgroup`,
  `QuotientGroup.natCard_zassenhausButterfly_dihedralFour_left`: `DihedralGroup 4` witnesses.
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup
section NormalStep
variable {G : Type*} [Group G]

/-- A pair `(H, K)` of subgroups of `G` is a *normal step* (`H ⊴ K`) if `H ≤ K` and `H` viewed
inside `K` via `H.subgroupOf K` is normal in `K`. -/
def IsNormalStep (H K : Subgroup G) : Prop := H ≤ K ∧ (H.subgroupOf K).Normal

/-- Definitional characterization of `Subgroup.IsNormalStep`. -/
@[simp, grind =] theorem isNormalStep_iff {H K : Subgroup G} :
    IsNormalStep H K ↔ H ≤ K ∧ (H.subgroupOf K).Normal := Iff.rfl

/-- Underlying inclusion `H ≤ K` of `IsNormalStep H K`. -/
theorem IsNormalStep.le {H K : Subgroup G} (h : IsNormalStep H K) : H ≤ K := h.1

/-- Relative normality `(H.subgroupOf K).Normal` extracted from `IsNormalStep H K`. -/
theorem IsNormalStep.normal_subgroupOf {H K : Subgroup G} (h : IsNormalStep H K) :
    (H.subgroupOf K).Normal := h.2

/-- If `H ⊴ K`, then `K` normalizes `H` (`K ≤ normalizer H`). -/
theorem IsNormalStep.le_normalizer {H K : Subgroup G} (h : IsNormalStep H K) :
    K ≤ normalizer H := (normal_subgroupOf_iff_le_normalizer h.1).mp h.2

/-- `(H, K)` is a normal step if and only if `H ≤ K` and `K ≤ normalizer H`. -/
theorem isNormalStep_iff_le_normalizer {H K : Subgroup G} :
    IsNormalStep H K ↔ H ≤ K ∧ K ≤ normalizer H :=
  ⟨fun h ↦ ⟨h.1, h.le_normalizer⟩,
   fun ⟨hHK, hN⟩ ↦ ⟨hHK, (normal_subgroupOf_iff_le_normalizer hHK).mpr hN⟩⟩

/-- Elementwise conjugation characterization of `IsNormalStep H K`. -/
theorem isNormalStep_iff_forall_conj_mem {H K : Subgroup G} :
    IsNormalStep H K ↔ H ≤ K ∧ ∀ h ∈ H, ∀ k ∈ K, k * h * k⁻¹ ∈ H :=
  ⟨fun ⟨hHK, hN⟩ ↦ ⟨hHK, fun h hh k hk ↦ (normal_subgroupOf_iff hHK).mp hN h k hh hk⟩,
   fun ⟨hHK, hconj⟩ ↦ ⟨hHK, (normal_subgroupOf_iff hHK).mpr fun h k hh hk ↦ hconj h hh k hk⟩⟩

/-- Every subgroup is a normal step inside itself (`H ⊴ H`). -/
theorem isNormalStep_refl (H : Subgroup G) : IsNormalStep H H :=
  isNormalStep_iff_le_normalizer.mpr ⟨le_rfl, le_normalizer⟩

/-- The trivial subgroup `⊥` is a normal step in every subgroup `K ≤ G`. -/
theorem isNormalStep_bot (K : Subgroup G) : IsNormalStep (⊥ : Subgroup G) K :=
  ⟨bot_le, inferInstance⟩

/-- Any normal subgroup `H` of `G` contained in `K` forms a normal step `H ⊴ K`. -/
theorem Normal.isNormalStep {H K : Subgroup G} (hH : H.Normal) (hHK : H ≤ K) :
    IsNormalStep H K := ⟨hHK, @normal_subgroupOf G _ K H hH⟩

/-- A subgroup `H ≤ G` forms a normal step `H ⊴ ⊤` if and only if `H` is normal in `G`. -/
theorem isNormalStep_top_iff {H : Subgroup G} : IsNormalStep H ⊤ ↔ H.Normal := by
  rw [isNormalStep_iff_le_normalizer, top_le_iff, normalizer_eq_top_iff]
  exact and_iff_right le_top

/-- The join of two normal steps into a common overgroup `K` is again a normal step in `K`. -/
theorem IsNormalStep.sup {H₁ H₂ K : Subgroup G}
    (h₁ : IsNormalStep H₁ K) (h₂ : IsNormalStep H₂ K) : IsNormalStep (H₁ ⊔ H₂) K :=
  isNormalStep_iff_le_normalizer.mpr ⟨sup_le h₁.le h₂.le,
    (le_inf h₁.le_normalizer h₂.le_normalizer).trans (inf_normalizer_le_normalizer_sup H₁ H₂)⟩

end NormalStep
section SubnormalSeries

/-- A *subnormal series* from `⊥` to `⊤` in a group `G` is a finite chain of subgroups
`⊥ = H_0 ⊴ H_1 ⊴ ⋯ ⊴ H_m = ⊤` bundled over `RelSeries` (allowing repetitions). -/
@[ext]
structure SubnormalSeries (G : Type*) [Group G] where
  /-- The underlying `RelSeries` of normal steps in `Subgroup G`. -/
  toRelSeries : RelSeries {(H, K) : Subgroup G × Subgroup G | IsNormalStep H K}
  /-- The initial subgroup of the series is `⊥`. -/
  head_eq_bot : toRelSeries.head = ⊥
  /-- The terminal subgroup of the series is `⊤`. -/
  last_eq_top : toRelSeries.last = ⊤

namespace SubnormalSeries
variable {G : Type*} [Group G]

/-- Forgetful injection from `SubnormalSeries G` to its underlying `RelSeries`. -/
theorem toRelSeries_injective :
    Function.Injective (toRelSeries (G := G)) := fun _ _ h ↦ SubnormalSeries.ext h

/-- Two subnormal series are equal if and only if their underlying `RelSeries` are equal. -/
@[simp, grind =] theorem toRelSeries_inj {s₁ s₂ : SubnormalSeries G} :
    s₁.toRelSeries = s₂.toRelSeries ↔ s₁ = s₂ := toRelSeries_injective.eq_iff

/-- The number `m` of steps in a subnormal series `(H_0, H_1, …, H_m)`. -/
abbrev length (s : SubnormalSeries G) : ℕ := s.toRelSeries.length

/-- Indexing coercion of a subnormal series `s` to `Fin (s.length + 1) → Subgroup G`. -/
instance instCoeFun : CoeFun (SubnormalSeries G) (fun s ↦ Fin (s.length + 1) → Subgroup G) where
  coe s i := s.toRelSeries.toFun i

/-- Two subnormal series of equal length that agree at every index are equal. -/
theorem ext_of_length_eq {s₁ s₂ : SubnormalSeries G} (hlen : s₁.length = s₂.length)
    (hfun : ∀ i : Fin (s₁.length + 1), s₁ i = s₂ (Fin.cast (congrArg (· + 1) hlen) i)) :
    s₁ = s₂ := SubnormalSeries.ext <| RelSeries.ext hlen (funext hfun)

/-- The initial term `s 0` of any subnormal series `s` is `⊥`. -/
@[simp, grind =] theorem apply_zero (s : SubnormalSeries G) : s 0 = ⊥ := s.head_eq_bot

/-- The final term `s (Fin.last s.length)` of any subnormal series `s` is `⊤`. -/
@[simp, grind =] theorem apply_last (s : SubnormalSeries G) : s (Fin.last s.length) = ⊤ :=
  s.last_eq_top

/-- Each consecutive pair `(s i.castSucc, s i.succ)` of a subnormal series is a normal step. -/
theorem step (s : SubnormalSeries G) (i : Fin s.length) :
    IsNormalStep (s (Fin.castSucc i)) (s (Fin.succ i)) := s.toRelSeries.step i

/-- Automatic normality of `s i.castSucc` inside `s i.succ` for every step `i : Fin s.length`. -/
instance instNormalSubgroupOfStep (s : SubnormalSeries G) (i : Fin s.length) :
    ((s (Fin.castSucc i)).subgroupOf (s (Fin.succ i))).Normal := (s.step i).normal_subgroupOf

/-- A subnormal series is monotone with respect to subgroup inclusion. -/
theorem monotone (s : SubnormalSeries G) : Monotone s :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ (s.step i).le

/-- If `G` admits a subnormal series `s` of length `0`, then `G` is a subsingleton group. -/
theorem subsingleton_of_length_eq_zero {s : SubnormalSeries G} (hs : s.length = 0) :
    Subsingleton G := by
  have hbotTop : (⊥ : Subgroup G) = ⊤ :=
    s.apply_zero.symm.trans ((congrArg s (Fin.ext hs.symm)).trans s.apply_last)
  exact subsingleton_of_forall_eq 1 fun g ↦ mem_bot.mp (hbotTop.symm ▸ mem_top g)

/-- Every subnormal series of a nontrivial group has positive length. -/
theorem length_pos [Nontrivial G] (s : SubnormalSeries G) : 0 < s.length :=
  Nat.pos_of_ne_zero fun h0 ↦ not_subsingleton G (s.subsingleton_of_length_eq_zero h0)

/-- A subnormal series of length `0` exists in `G` if and only if `G` is a subsingleton group. -/
theorem exists_length_eq_zero_iff_subsingleton :
    (∃ s : SubnormalSeries G, s.length = 0) ↔ Subsingleton G :=
  ⟨fun ⟨s, hs⟩ ↦ s.subsingleton_of_length_eq_zero hs,
   fun hG ↦ ⟨⟨RelSeries.singleton _ ⊥, rfl, Subgroup.ext fun g ↦
     iff_of_true (mem_bot.mpr (@Subsingleton.elim G hG g 1)) (mem_top g)⟩, rfl⟩⟩

variable (G) in
/-- The canonical `1`-step subnormal series `⊥ ⊴ ⊤` of any group `G`. -/
def botTop : SubnormalSeries G :=
  ⟨⟨1, ![⊥, ⊤], fun i ↦ by fin_cases i; exact isNormalStep_bot ⊤⟩, rfl, rfl⟩

variable (G) in
/-- Definitional unfolding of `SubnormalSeries.botTop`. -/
theorem botTop_def :
    botTop G = ⟨⟨1, ![⊥, ⊤], fun i ↦ by fin_cases i; exact isNormalStep_bot ⊤⟩, rfl, rfl⟩ := rfl

/-- The canonical `⊥ ⊴ ⊤` subnormal series has length `1`. -/
@[simp, grind =] theorem length_botTop : (botTop G).length = 1 := rfl

variable (G) in
/-- Canonical `Inhabited` instance on `SubnormalSeries G` given by the `1`-step series `⊥ ⊴ ⊤`. -/
instance instInhabited : Inhabited (SubnormalSeries G) := ⟨botTop G⟩

/-- The `i`-th factor group `s (i.succ) / s (i.castSucc)` of a subnormal series `s`. -/
def Factor (s : SubnormalSeries G) (i : Fin s.length) : Type _ :=
  ↥(s (Fin.succ i)) ⧸ (s (Fin.castSucc i)).subgroupOf (s (Fin.succ i))

/-- Definitional unfolding of `SubnormalSeries.Factor`. -/
theorem factor_def (s : SubnormalSeries G) (i : Fin s.length) :
    s.Factor i = (↥(s (Fin.succ i)) ⧸ (s (Fin.castSucc i)).subgroupOf (s (Fin.succ i))) := rfl

/-- Canonical group structure on the `i`-th factor group `s.Factor i`. -/
instance instGroupFactor (s : SubnormalSeries G) (i : Fin s.length) : Group (s.Factor i) :=
  inferInstanceAs (Group (↥(s (Fin.succ i)) ⧸ (s (Fin.castSucc i)).subgroupOf (s (Fin.succ i))))

/-- A subnormal series `s'` *refines* `s` (`s.IsRefinement s'`) if `s` embeds into `s'` along a
strictly monotone index map `f : Fin (s.length + 1) → Fin (s'.length + 1)`. -/
def IsRefinement (s s' : SubnormalSeries G) : Prop :=
  ∃ f : Fin (s.length + 1) → Fin (s'.length + 1), StrictMono f ∧ ∀ i, s' (f i) = s i

/-- Definitional characterization of `SubnormalSeries.IsRefinement`. -/
@[simp, grind =] theorem isRefinement_iff {s s' : SubnormalSeries G} :
    s.IsRefinement s' ↔
      ∃ f : Fin (s.length + 1) → Fin (s'.length + 1), StrictMono f ∧ ∀ i, s' (f i) = s i :=
  Iff.rfl

/-- Every subnormal series refines itself via the identity index map. -/
theorem IsRefinement.refl (s : SubnormalSeries G) : s.IsRefinement s :=
  ⟨id, strictMono_id, fun _ ↦ rfl⟩

/-- Refinement of subnormal series is transitive. -/
theorem IsRefinement.trans {s₁ s₂ s₃ : SubnormalSeries G}
    (h₁₂ : s₁.IsRefinement s₂) (h₂₃ : s₂.IsRefinement s₃) : s₁.IsRefinement s₃ := by
  obtain ⟨f, hf, hfeq⟩ := h₁₂; obtain ⟨g, hg, hgeq⟩ := h₂₃
  exact ⟨g ∘ f, hg.comp hf, fun i ↦ (hgeq (f i)).trans (hfeq i)⟩

/-- If `s'` refines `s`, every subgroup appearing in `s` appears in `s'`. -/
theorem IsRefinement.range_subset {s s' : SubnormalSeries G} (h : s.IsRefinement s') :
    Set.range s ⊆ Set.range s' := by
  obtain ⟨f, _, hfeq⟩ := h; rintro _ ⟨i, rfl⟩; exact ⟨f i, hfeq i⟩

/-- If `s'` refines `s`, then `s.length ≤ s'.length`. -/
theorem IsRefinement.length_le {s s' : SubnormalSeries G} (h : s.IsRefinement s') :
    s.length ≤ s'.length := by
  obtain ⟨f, hf, _⟩ := h
  have hcard := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at hcard; omega

/-- Two subnormal series `s₁` and `s₂` are *equivalent* if there is a bijection between their step
indices pairing isomorphic factor groups. -/
def Equivalent (s₁ s₂ : SubnormalSeries G) : Prop :=
  ∃ σ : Fin s₁.length ≃ Fin s₂.length, ∀ i, Nonempty (s₁.Factor i ≃* s₂.Factor (σ i))

/-- Definitional characterization of `SubnormalSeries.Equivalent`. -/
@[simp, grind =] theorem equivalent_iff {s₁ s₂ : SubnormalSeries G} :
    s₁.Equivalent s₂ ↔
      ∃ σ : Fin s₁.length ≃ Fin s₂.length, ∀ i, Nonempty (s₁.Factor i ≃* s₂.Factor (σ i)) :=
  Iff.rfl

/-- Equivalence of subnormal series is reflexive. -/
theorem Equivalent.refl (s : SubnormalSeries G) : s.Equivalent s :=
  ⟨Equiv.refl (Fin s.length), fun i ↦ ⟨MulEquiv.refl (s.Factor i)⟩⟩

/-- Equivalence of subnormal series is symmetric. -/
theorem Equivalent.symm {s₁ s₂ : SubnormalSeries G} (h : s₁.Equivalent s₂) :
    s₂.Equivalent s₁ := by
  obtain ⟨σ, hφ⟩ := h
  exact ⟨σ.symm, fun j ↦ let ⟨e⟩ := hφ (σ.symm j); ⟨(σ.apply_symm_apply j ▸ e).symm⟩⟩

/-- Equivalence of subnormal series is transitive. -/
theorem Equivalent.trans {s₁ s₂ s₃ : SubnormalSeries G}
    (h₁₂ : s₁.Equivalent s₂) (h₂₃ : s₂.Equivalent s₃) : s₁.Equivalent s₃ := by
  obtain ⟨σ, hφ⟩ := h₁₂; obtain ⟨τ, hψ⟩ := h₂₃
  exact ⟨σ.trans τ, fun i ↦ let ⟨e₁⟩ := hφ i; let ⟨e₂⟩ := hψ (σ i); ⟨e₁.trans e₂⟩⟩

/-- Equivalent subnormal series have the same length. -/
theorem Equivalent.length_eq {s₁ s₂ : SubnormalSeries G} (h : s₁.Equivalent s₂) :
    s₁.length = s₂.length := by
  obtain ⟨σ, _⟩ := h; simpa only [Fintype.card_fin] using Fintype.card_congr σ

variable (G) in
/-- Bundled `Setoid` structure on `SubnormalSeries G` induced by `SubnormalSeries.Equivalent`. -/
instance instSetoid : Setoid (SubnormalSeries G) where
  r := Equivalent
  iseqv := ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- Setoid equivalence on `SubnormalSeries G` coincides with `SubnormalSeries.Equivalent`. -/
@[simp, grind =] theorem equiv_iff_equivalent {s₁ s₂ : SubnormalSeries G} :
    (s₁ ≈ s₂) ↔ s₁.Equivalent s₂ := Iff.rfl

end SubnormalSeries
end SubnormalSeries
section ButterflyNormality

variable {G : Type*} [Group G]

/-- If `A' ⊴ A`, every subgroup `C ≤ A` normalizes `A'`. -/
theorem IsNormalStep.le_normalizer_of_le {A' A C : Subgroup G}
    (hA : IsNormalStep A' A) (hC : C ≤ A) : C ≤ normalizer A' := hC.trans hA.le_normalizer

/-- If `A' ⊴ A` and `C ≤ A`, `A' ⊔ C` has underlying carrier `(A' : Set G) * (C : Set G)`. -/
theorem coe_sup_of_isNormalStep_left {A' A C : Subgroup G}
    (hA : IsNormalStep A' A) (hC : C ≤ A) :
    ((A' ⊔ C : Subgroup G) : Set G) = (A' : Set G) * (C : Set G) :=
  coe_mul_of_right_le_normalizer_left A' C (hA.le_normalizer_of_le hC)

/-- If `A' ⊴ A` and `C ≤ A`, `A' ⊔ C` also equals `(C : Set G) * (A' : Set G)`. -/
theorem coe_sup_eq_mul_comm_of_isNormalStep_left {A' A C : Subgroup G}
    (hA : IsNormalStep A' A) (hC : C ≤ A) :
    ((A' ⊔ C : Subgroup G) : Set G) = (C : Set G) * (A' : Set G) := by
  rw [coe_sup_of_isNormalStep_left hA hC,
    set_mul_normalizer_comm (C : Set G) A' (hA.le_normalizer_of_le hC)]

/-- Elementwise factorization in `A' ⊔ C` when `A' ⊴ A` and `C ≤ A`. -/
theorem mem_sup_of_isNormalStep_left {A' A C : Subgroup G}
    (hA : IsNormalStep A' A) (hC : C ≤ A) {g : G} :
    g ∈ A' ⊔ C ↔ ∃ a' ∈ A', ∃ c ∈ C, a' * c = g := by
  rw [← SetLike.mem_coe, coe_sup_of_isNormalStep_left hA hC, Set.mem_mul]; rfl

/-- Pointwise product carrier of `A' ⊔ (A ⊓ B)` when `A' ⊴ A`. -/
theorem coe_sup_inf_of_isNormalStep_left {A' A : Subgroup G}
    (hA : IsNormalStep A' A) (B : Subgroup G) :
    ((A' ⊔ (A ⊓ B) : Subgroup G) : Set G) = (A' : Set G) * ((A ⊓ B : Subgroup G) : Set G) :=
  coe_sup_of_isNormalStep_left hA inf_le_left

/-- Intersecting a normal step `A' ⊴ A` on the right with `B` yields `A' ⊓ B ⊴ A ⊓ B`. -/
theorem isNormalStep_inf_left {A' A : Subgroup G} (hA : IsNormalStep A' A) (B : Subgroup G) :
    IsNormalStep (A' ⊓ B) (A ⊓ B) :=
  have := hA.normal_subgroupOf; ⟨inf_le_inf_right B hA.le, inf_subgroupOf_inf_normal_of_left B⟩

/-- Intersecting a normal step `B' ⊴ B` on the left with `A` yields `A ⊓ B' ⊴ A ⊓ B`. -/
theorem isNormalStep_inf_right (A : Subgroup G) {B' B : Subgroup G} (hB : IsNormalStep B' B) :
    IsNormalStep (A ⊓ B') (A ⊓ B) :=
  have := hB.normal_subgroupOf; ⟨inf_le_inf_left A hB.le, inf_subgroupOf_inf_normal_of_right A B' B⟩

/-- Relative normality on the central Zassenhaus spine `(A' ⊓ B) ⊔ (A ⊓ B') ⊴ A ⊓ B`. -/
theorem isNormalStep_butterfly_spine {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    IsNormalStep ((A' ⊓ B) ⊔ (A ⊓ B')) (A ⊓ B) :=
  (isNormalStep_inf_left hA B).sup (isNormalStep_inf_right A hB)

/-- Relative normality of the left Zassenhaus butterfly wing `A' ⊔ (A ⊓ B') ⊴ A' ⊔ (A ⊓ B)`. -/
theorem isNormalStep_sup_inf_right {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    IsNormalStep (A' ⊔ (A ⊓ B')) (A' ⊔ (A ⊓ B)) := by
  rw [isNormalStep_iff_le_normalizer]
  refine ⟨sup_le_sup_left (inf_le_inf_left A hB.le) A',
    sup_le (le_sup_left.trans le_normalizer) ?_⟩
  exact (le_inf (inf_le_left.trans hA.le_normalizer)
    (isNormalStep_inf_right A hB).le_normalizer).trans
    (inf_normalizer_le_normalizer_sup A' (A ⊓ B'))

/-- Relative normality of the right Zassenhaus butterfly wing `B' ⊔ (A' ⊓ B) ⊴ B' ⊔ (A ⊓ B)`. -/
theorem isNormalStep_sup_inf_left {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    IsNormalStep (B' ⊔ (A' ⊓ B)) (B' ⊔ (A ⊓ B)) := by
  simpa only [inf_comm] using isNormalStep_sup_inf_right hB hA

/-- **Butterfly spine intersection identity**: `(A ⊓ B) ⊓ (A' ⊔ (A ⊓ B')) = (A' ⊓ B) ⊔ (A ⊓ B')`. -/
theorem butterfly_inf_sup_eq {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    (A ⊓ B) ⊓ (A' ⊔ (A ⊓ B')) = (A' ⊓ B) ⊔ (A ⊓ B') := by
  have hmod := inf_sup_assoc_of_le (K := A ⊓ B)
    (coe_sup_of_isNormalStep_left hA (inf_le_left : A ⊓ B' ≤ A)) (inf_le_inf_left A hB.le)
  have hinf : (A ⊓ B) ⊓ A' = A' ⊓ B := by rw [inf_right_comm, inf_eq_right.mpr hA.le]
  rw [← hmod, hinf]

end ButterflyNormality
end Subgroup

namespace QuotientGroup
section ZassenhausButterfly
open Subgroup

variable {G : Type*} [Group G]

private lemma quotientSubgroupOf_mk_mul_left_of_mem {K : Subgroup G} (N : Subgroup G)
    [(N.subgroupOf K).Normal] {u v : G} (huN : u ∈ N) (huK : u ∈ K) (hvK : v ∈ K)
    (huv : u * v ∈ K := K.mul_mem huK hvK) :
    (mk ⟨u * v, huv⟩ : ↥K ⧸ N.subgroupOf K) = mk ⟨v, hvK⟩ := by
  have hprod : (⟨u * v, huv⟩ : ↥K) = ⟨u, huK⟩ * ⟨v, hvK⟩ := rfl
  rw [hprod, mk_mul, (eq_one_iff (⟨u, huK⟩ : ↥K)).mpr huN, one_mul]

/-- The composite homomorphism from `A ⊓ B` onto `(A' ⊔ (A ⊓ B)) / (A' ⊔ (A ⊓ B'))`. -/
def butterflySpineHom {A' A B' B : Subgroup G} (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
    ↥(A ⊓ B) →* ↥(A' ⊔ (A ⊓ B)) ⧸ (A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)) :=
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  (mk' ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)))).comp (inclusion le_sup_right)

/-- Definitional unfolding of `QuotientGroup.butterflySpineHom`. -/
theorem butterflySpineHom_def {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    butterflySpineHom hA hB =
      have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
      (mk' ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)))).comp (inclusion le_sup_right) := rfl

/-- Evaluating `QuotientGroup.butterflySpineHom` on an element `x : A ⊓ B`. -/
@[simp, grind =] theorem butterflySpineHom_apply {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) (x : ↥(A ⊓ B)) :
    butterflySpineHom hA hB x = mk ⟨x.val, mem_sup_right x.property⟩ := rfl

/-- `QuotientGroup.butterflySpineHom` is surjective onto the left butterfly factor group. -/
theorem butterflySpineHom_surjective {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    Function.Surjective (butterflySpineHom hA hB) := by
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  refine fun q ↦ QuotientGroup.induction_on q fun ⟨w, hw⟩ ↦ ?_
  obtain ⟨a', ha', x, hx, rfl⟩ := (mem_sup_of_isNormalStep_left hA (inf_le_left : A ⊓ B ≤ A)).mp hw
  exact ⟨⟨x, hx⟩, (quotientSubgroupOf_mk_mul_left_of_mem (A' ⊔ (A ⊓ B'))
    (mem_sup_left ha') (mem_sup_left ha') (mem_sup_right hx) hw).symm⟩

/-- Kernel of `QuotientGroup.butterflySpineHom`: `((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B)`. -/
theorem ker_butterflySpineHom {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
    (butterflySpineHom hA hB).ker = ((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B) := by
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  ext ⟨x, hx⟩; change butterflySpineHom hA hB ⟨x, hx⟩ = 1 ↔ x ∈ (A' ⊓ B) ⊔ (A ⊓ B')
  rw [butterflySpineHom_apply, eq_one_iff, mem_subgroupOf, ← butterfly_inf_sup_eq hA hB]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- **Left Zassenhaus spine isomorphism**: canonical group isomorphism from
`(A ⊓ B) / ((A' ⊓ B) ⊔ (A ⊓ B'))` onto `(A' ⊔ (A ⊓ B)) / (A' ⊔ (A ⊓ B'))`. -/
noncomputable def butterflySpineLeftMulEquiv {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    have := (isNormalStep_butterfly_spine hA hB).normal_subgroupOf
    have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
    ↥(A ⊓ B) ⧸ ((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B) ≃*
      ↥(A' ⊔ (A ⊓ B)) ⧸ (A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)) :=
  have := (isNormalStep_butterfly_spine hA hB).normal_subgroupOf
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  liftEquiv _ (butterflySpineHom_surjective hA hB) (ker_butterflySpineHom hA hB).symm

/-- Evaluating `QuotientGroup.butterflySpineLeftMulEquiv` on a coset representative `x ∈ A ⊓ B`. -/
@[simp, grind =] theorem butterflySpineLeftMulEquiv_mk {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) {x : G} (hx : x ∈ A ⊓ B) :
    butterflySpineLeftMulEquiv hA hB (mk ⟨x, hx⟩) = mk ⟨x, mem_sup_right hx⟩ := rfl

/-- Evaluating `(QuotientGroup.butterflySpineLeftMulEquiv hA hB).symm` on a factored representative
`a' * x` (`a' ∈ A'`, `x ∈ A ⊓ B`). -/
@[simp] theorem butterflySpineLeftMulEquiv_symm_mk_mul {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B)
    {a' x : G} (ha' : a' ∈ A') (hx : x ∈ A ⊓ B)
    (hax : a' * x ∈ A' ⊔ (A ⊓ B) := mul_mem_sup ha' hx) :
    have := (isNormalStep_butterfly_spine hA hB).normal_subgroupOf
    have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
    (butterflySpineLeftMulEquiv hA hB).symm (mk ⟨a' * x, hax⟩) = mk ⟨x, hx⟩ := by
  have := (isNormalStep_butterfly_spine hA hB).normal_subgroupOf
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  apply (butterflySpineLeftMulEquiv hA hB).injective
  rw [MulEquiv.apply_symm_apply, butterflySpineLeftMulEquiv_mk]
  exact quotientSubgroupOf_mk_mul_left_of_mem (A' ⊔ (A ⊓ B')) (mem_sup_left ha')
    (mem_sup_left ha') (mem_sup_right hx) hax

/-- **Zassenhaus's Butterfly Lemma**: canonical group isomorphism
`(A' ⊔ (A ⊓ B)) / (A' ⊔ (A ⊓ B')) ≃* (B' ⊔ (A ⊓ B)) / (B' ⊔ (A' ⊓ B))` for `A' ⊴ A`, `B' ⊴ B`. -/
noncomputable def zassenhausButterflyMulEquiv {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
    have := (isNormalStep_sup_inf_left hA hB).normal_subgroupOf
    ↥(A' ⊔ (A ⊓ B)) ⧸ (A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)) ≃*
      ↥(B' ⊔ (A ⊓ B)) ⧸ (B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B)) :=
  have := (isNormalStep_butterfly_spine hA hB).normal_subgroupOf
  have := (isNormalStep_butterfly_spine hB hA).normal_subgroupOf
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  have := (isNormalStep_sup_inf_right hB hA).normal_subgroupOf
  have := (isNormalStep_sup_inf_left hA hB).normal_subgroupOf
  (((butterflySpineLeftMulEquiv hA hB).symm.trans
      (equivQuotientSubgroupOfOfEq (by ac_rfl) (inf_comm A B))).trans
    (butterflySpineLeftMulEquiv hB hA)).trans
    (equivQuotientSubgroupOfOfEq
      (congrArg (B' ⊔ ·) (inf_comm B A')) (congrArg (B' ⊔ ·) (inf_comm B A)))

/-- Definitional unfolding of `QuotientGroup.zassenhausButterflyMulEquiv`. -/
theorem zassenhausButterflyMulEquiv_def {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    zassenhausButterflyMulEquiv hA hB =
      have := (isNormalStep_butterfly_spine hA hB).normal_subgroupOf
      have := (isNormalStep_butterfly_spine hB hA).normal_subgroupOf
      have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
      have := (isNormalStep_sup_inf_right hB hA).normal_subgroupOf
      have := (isNormalStep_sup_inf_left hA hB).normal_subgroupOf
      (((butterflySpineLeftMulEquiv hA hB).symm.trans
          (equivQuotientSubgroupOfOfEq (by ac_rfl) (inf_comm A B))).trans
        (butterflySpineLeftMulEquiv hB hA)).trans
        (equivQuotientSubgroupOfOfEq
          (congrArg (B' ⊔ ·) (inf_comm B A')) (congrArg (B' ⊔ ·) (inf_comm B A))) := rfl

/-- `zassenhausButterflyMulEquiv` sends `mk ⟨a' * x, _⟩` (`a' ∈ A'`, `x ∈ A ⊓ B`) to
`mk ⟨b' * x, _⟩` for every `b' ∈ B'`. -/
theorem zassenhausButterflyMulEquiv_mk_mul {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) {a' b' x : G}
    (ha' : a' ∈ A') (hb' : b' ∈ B') (hx : x ∈ A ⊓ B)
    (hax : a' * x ∈ A' ⊔ (A ⊓ B) := mul_mem_sup ha' hx)
    (hbx : b' * x ∈ B' ⊔ (A ⊓ B) := mul_mem_sup hb' hx) :
    zassenhausButterflyMulEquiv hA hB (mk ⟨a' * x, hax⟩) = mk ⟨b' * x, hbx⟩ := by
  have := (isNormalStep_butterfly_spine hA hB).normal_subgroupOf
  have := (isNormalStep_butterfly_spine hB hA).normal_subgroupOf
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  have := (isNormalStep_sup_inf_right hB hA).normal_subgroupOf
  have := (isNormalStep_sup_inf_left hA hB).normal_subgroupOf
  have hxBA : x ∈ B ⊓ A := inf_comm A B ▸ hx
  rw [zassenhausButterflyMulEquiv_def]
  simp only [MulEquiv.trans_apply, butterflySpineLeftMulEquiv_symm_mk_mul hA hB ha' hx hax]
  have hmid :
      (equivQuotientSubgroupOfOfEq
        (show (A' ⊓ B) ⊔ (A ⊓ B') = (B' ⊓ A) ⊔ (B ⊓ A') by ac_rfl) (inf_comm A B)) (mk ⟨x, hx⟩) =
      mk ⟨x, hxBA⟩ := rfl
  rw [hmid, butterflySpineLeftMulEquiv_mk hB hA hxBA]
  change (mk (⟨x, mem_sup_right hx⟩ : ↥(B' ⊔ (A ⊓ B))) :
      ↥(B' ⊔ (A ⊓ B)) ⧸ (B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B))) = mk ⟨b' * x, hbx⟩
  exact (quotientSubgroupOf_mk_mul_left_of_mem (B' ⊔ (A' ⊓ B)) (mem_sup_left hb')
    (mem_sup_left hb') (mem_sup_right hx) hbx).symm

/-- On representatives `x ∈ A ⊓ B`, `zassenhausButterflyMulEquiv` preserves the coset of `x`. -/
@[simp, grind =] theorem zassenhausButterflyMulEquiv_mk_of_mem {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) {x : G} (hx : x ∈ A ⊓ B)
    (hxL : x ∈ A' ⊔ (A ⊓ B) := mem_sup_right hx)
    (hxR : x ∈ B' ⊔ (A ⊓ B) := mem_sup_right hx) :
    zassenhausButterflyMulEquiv hA hB (mk ⟨x, hxL⟩) = mk ⟨x, hxR⟩ := by
  simpa only [one_mul] using zassenhausButterflyMulEquiv_mk_mul hA hB (one_mem A') (one_mem B') hx
    (by simpa only [one_mul] using hxL) (by simpa only [one_mul] using hxR)

/-- **Symmetry of Zassenhaus's butterfly isomorphism**: `(zassenhausButterflyMulEquiv hA hB).symm`
coincides with `zassenhausButterflyMulEquiv hB hA` up to `inf_comm` transport. -/
theorem zassenhausButterflyMulEquiv_symm {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
    have := (isNormalStep_sup_inf_left hA hB).normal_subgroupOf
    have := (isNormalStep_sup_inf_right hB hA).normal_subgroupOf
    have := (isNormalStep_sup_inf_left hB hA).normal_subgroupOf
    (zassenhausButterflyMulEquiv hA hB).symm =
      ((equivQuotientSubgroupOfOfEq
          (congrArg (B' ⊔ ·) (inf_comm A' B)) (congrArg (B' ⊔ ·) (inf_comm A B))).trans
        (zassenhausButterflyMulEquiv hB hA)).trans
        (equivQuotientSubgroupOfOfEq
          (congrArg (A' ⊔ ·) (inf_comm B' A)) (congrArg (A' ⊔ ·) (inf_comm B A))) := by
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  have := (isNormalStep_sup_inf_left hA hB).normal_subgroupOf
  have := (isNormalStep_sup_inf_right hB hA).normal_subgroupOf
  have := (isNormalStep_sup_inf_left hB hA).normal_subgroupOf
  ext q; refine QuotientGroup.induction_on q fun ⟨w, hw⟩ ↦ ?_
  have hw' : w ∈ B' ⊔ (B ⊓ A) := by simpa only [inf_comm] using hw
  obtain ⟨b', hb', x, hxBA, rfl⟩ :=
    (mem_sup_of_isNormalStep_left hB (inf_le_left : B ⊓ A ≤ B)).mp hw'
  have hxAB : x ∈ A ⊓ B := inf_comm B A ▸ hxBA
  apply (zassenhausButterflyMulEquiv hA hB).injective
  rw [MulEquiv.apply_symm_apply]; simp only [MulEquiv.trans_apply]
  have hmid :
      (equivQuotientSubgroupOfOfEq
        (congrArg (B' ⊔ ·) (inf_comm A' B)) (congrArg (B' ⊔ ·) (inf_comm A B))) (mk ⟨b' * x, hw⟩) =
      mk ⟨b' * x, hw'⟩ := rfl
  have hrhs :
      (equivQuotientSubgroupOfOfEq
        (congrArg (A' ⊔ ·) (inf_comm B' A)) (congrArg (A' ⊔ ·) (inf_comm B A)))
        (zassenhausButterflyMulEquiv hB hA (mk ⟨b' * x, hw'⟩)) =
      mk ⟨1 * x, mul_mem_sup (one_mem A') hxAB⟩ := by
    rw [zassenhausButterflyMulEquiv_mk_mul hB hA hb' (one_mem A') hxBA hw']; rfl
  rw [hmid, hrhs, zassenhausButterflyMulEquiv_mk_mul hA hB (one_mem A') hb' hxAB _ hw]

/-- Cardinality equality between the left butterfly factor and the central spine quotient
(under Mathlib's `Nat.card = 0` convention for infinite quotients). -/
theorem natCard_butterflySpine_eq {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    Nat.card (↥(A' ⊔ (A ⊓ B)) ⧸ (A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B))) =
      Nat.card (↥(A ⊓ B) ⧸ ((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B)) := by
  have := (isNormalStep_butterfly_spine hA hB).normal_subgroupOf
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  exact (Nat.card_congr (butterflySpineLeftMulEquiv hA hB).toEquiv).symm

/-- Cardinality equality between the two Zassenhaus butterfly factor groups
(under Mathlib's `Nat.card = 0` convention for infinite quotients). -/
theorem natCard_zassenhausButterfly_eq {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    Nat.card (↥(A' ⊔ (A ⊓ B)) ⧸ (A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B))) =
      Nat.card (↥(B' ⊔ (A ⊓ B)) ⧸ (B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B))) := by
  have := (isNormalStep_sup_inf_right hA hB).normal_subgroupOf
  have := (isNormalStep_sup_inf_left hA hB).normal_subgroupOf
  exact Nat.card_congr (zassenhausButterflyMulEquiv hA hB).toEquiv

end ZassenhausButterfly
end QuotientGroup

namespace Subgroup
variable {G : Type*} [Group G]

/-- Relative index equality between the left butterfly wing and the central spine
(with `Subgroup.relIndex = 0` when infinite). -/
theorem relIndex_butterflySpine_eq {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    (A' ⊔ (A ⊓ B')).relIndex (A' ⊔ (A ⊓ B)) = ((A' ⊓ B) ⊔ (A ⊓ B')).relIndex (A ⊓ B) :=
  QuotientGroup.natCard_butterflySpine_eq hA hB

/-- Relative index equality between the two Zassenhaus butterfly wings
(with `Subgroup.relIndex = 0` when infinite). -/
theorem relIndex_zassenhausButterfly_eq {A' A B' B : Subgroup G}
    (hA : IsNormalStep A' A) (hB : IsNormalStep B' B) :
    (A' ⊔ (A ⊓ B')).relIndex (A' ⊔ (A ⊓ B)) = (B' ⊔ (A' ⊓ B)).relIndex (B' ⊔ (A ⊓ B)) :=
  QuotientGroup.natCard_zassenhausButterfly_eq hA hB

end Subgroup

namespace Subgroup.SubnormalSeries
section SchreierRefinement
variable {G : Type*} [Group G]

private lemma isRefinement_of_length_eq_zero {s₁ s₂ : SubnormalSeries G} (hm0 : s₁.length = 0) :
    s₁.IsRefinement s₂ := by
  refine ⟨fun _ ↦ 0, fun a b hab ↦ by exfalso; omega, fun a ↦ ?_⟩
  rw [show a = 0 by ext; omega, s₂.apply_zero, s₁.apply_zero]

private def zassenhausTerm (s₁ s₂ : SubnormalSeries G)
    (k : Fin (s₁.length * s₂.length + 1)) : Subgroup G :=
  if hk : k.val < s₁.length * s₂.length then
    let p : Fin (s₁.length * s₂.length) := ⟨k.val, hk⟩
    s₁ (Fin.castSucc p.divNat) ⊔ (s₁ (Fin.succ p.divNat) ⊓ s₂ (Fin.castSucc p.modNat))
  else ⊤

private lemma zassenhausTerm_last (s₁ s₂ : SubnormalSeries G) :
    zassenhausTerm s₁ s₂ (Fin.last (s₁.length * s₂.length)) = ⊤ :=
  dite_eq_right_iff.mpr fun h ↦ (Nat.lt_irrefl _ h).elim

private lemma mul_add_lt_mul_succ {m n : ℕ} (i : Fin m) (j : Fin (n + 1)) :
    i.val * n + j.val < m * n + 1 :=
  calc i.val * n + j.val ≤ i.val * n + n := Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _
    _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
    _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
    _ < m * n + 1 := Nat.lt_succ_self (m * n)

private lemma zassenhausTerm_mul_add (s₁ s₂ : SubnormalSeries G) (hn : 0 < s₂.length)
    (i : Fin s₁.length) (j : Fin (s₂.length + 1)) :
    zassenhausTerm s₁ s₂ ⟨i.val * s₂.length + j.val, mul_add_lt_mul_succ i j⟩ =
      s₁ (Fin.castSucc i) ⊔ (s₁ (Fin.succ i) ⊓ s₂ j) := by
  rw [zassenhausTerm]; split_ifs with hk
  · let p : Fin (s₁.length * s₂.length) := ⟨i.val * s₂.length + j.val, hk⟩
    change s₁ (Fin.castSucc p.divNat) ⊔ (s₁ (Fin.succ p.divNat) ⊓ s₂ (Fin.castSucc p.modNat)) = _
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hjlt | hjeq
    · have hi_eq : p.divNat = i := Fin.ext <| by
        change (i.val * s₂.length + j.val) / s₂.length = i.val
        rw [mul_comm i.val, Nat.mul_add_div hn, Nat.div_eq_of_lt hjlt, add_zero]
      have hj_eq : Fin.castSucc p.modNat = j := Fin.ext <| by
        change (i.val * s₂.length + j.val) % s₂.length = j.val
        rw [mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
      rw [hi_eq, hj_eq]
    · have hi_eq : Fin.castSucc p.divNat = Fin.succ i := Fin.ext <| by
        change (i.val * s₂.length + j.val) / s₂.length = i.val + 1
        rw [hjeq, ← Nat.succ_mul, Nat.mul_div_cancel _ hn]
      have hj_eq : Fin.castSucc p.modNat = 0 := Fin.ext <| by
        change (i.val * s₂.length + j.val) % s₂.length = 0
        rw [hjeq, ← Nat.succ_mul, Nat.mul_mod_left]
      rw [hi_eq, hj_eq, s₂.apply_zero, inf_bot_eq, sup_bot_eq,
        show j = Fin.last s₂.length from Fin.ext hjeq, s₂.apply_last, inf_top_eq,
        sup_eq_right.mpr (s₁.step i).le]
  · have heq := Nat.le_antisymm (Nat.le_of_lt_succ (mul_add_lt_mul_succ i j)) (Nat.not_lt.mp hk)
    have hjeq : j.val = s₂.length := by
      by_contra hne
      have hjlt : j.val < s₂.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hne
      exact hk <| calc i.val * s₂.length + j.val < i.val * s₂.length + s₂.length :=
            Nat.add_lt_add_left hjlt _
        _ = (i.val + 1) * s₂.length := (Nat.succ_mul i.val s₂.length).symm
        _ ≤ s₁.length * s₂.length := Nat.mul_le_mul_right s₂.length i.isLt
    have hieq : i.val + 1 = s₁.length :=
      Nat.eq_of_mul_eq_mul_right hn (by rwa [hjeq, ← Nat.succ_mul] at heq)
    rw [show j = Fin.last s₂.length from Fin.ext hjeq,
      show Fin.succ i = Fin.last s₁.length from Fin.ext hieq,
      s₁.apply_last, s₂.apply_last, inf_top_eq, sup_top_eq]

private lemma zassenhausTerm_castSucc_eq (s₁ s₂ : SubnormalSeries G)
    (p : Fin (s₁.length * s₂.length)) :
    zassenhausTerm s₁ s₂ (Fin.castSucc p) =
      s₁ (Fin.castSucc p.divNat) ⊔ (s₁ (Fin.succ p.divNat) ⊓ s₂ (Fin.castSucc p.modNat)) := by
  simp [zassenhausTerm, p.isLt]

private lemma zassenhausTerm_succ_eq (s₁ s₂ : SubnormalSeries G) (hn : 0 < s₂.length)
    (p : Fin (s₁.length * s₂.length)) :
    zassenhausTerm s₁ s₂ (Fin.succ p) =
      s₁ (Fin.castSucc p.divNat) ⊔ (s₁ (Fin.succ p.divNat) ⊓ s₂ (Fin.succ p.modNat)) := by
  have hp1 : Fin.succ p = ⟨p.divNat.val * s₂.length +
      (Fin.succ p.modNat).val, mul_add_lt_mul_succ _ _⟩ :=
    Fin.ext <| by
      change p.val + 1 = (p.val / s₂.length) * s₂.length + (p.val % s₂.length + 1)
      have hdm := Nat.div_add_mod p.val s₂.length
      rw [mul_comm] at hdm; omega
  rw [hp1, zassenhausTerm_mul_add s₁ s₂ hn]

private def zassenhausSeries (s₁ s₂ : SubnormalSeries G)
    (hm : 0 < s₁.length) (hn : 0 < s₂.length) : SubnormalSeries G where
  toRelSeries :=
    { length := s₁.length * s₂.length, toFun := zassenhausTerm s₁ s₂
      step := fun p ↦ by
        rw [zassenhausTerm_castSucc_eq, zassenhausTerm_succ_eq s₁ s₂ hn]
        exact isNormalStep_sup_inf_right (s₁.step _) (s₂.step _) }
  head_eq_bot := by
    let i₀ : Fin s₁.length := ⟨0, hm⟩
    have h0 : (0 : Fin (s₁.length * s₂.length + 1)) =
      ⟨i₀.val * s₂.length + (0 : Fin (s₂.length + 1)).val, mul_add_lt_mul_succ i₀ 0⟩ :=
      Fin.ext (by simp [i₀])
    change zassenhausTerm s₁ s₂ 0 = ⊥
    rw [h0, zassenhausTerm_mul_add s₁ s₂ hn, show Fin.castSucc i₀ = 0 from rfl,
      s₁.apply_zero, s₂.apply_zero, inf_bot_eq, bot_sup_eq]
  last_eq_top := zassenhausTerm_last s₁ s₂

private lemma isRefinement_zassenhausSeries (s₁ s₂ : SubnormalSeries G)
    (hm : 0 < s₁.length) (hn : 0 < s₂.length) :
    s₁.IsRefinement (zassenhausSeries s₁ s₂ hm hn) := by
  let f : Fin (s₁.length + 1) → Fin (s₁.length * s₂.length + 1) := fun r ↦
    ⟨r.val * s₂.length,
      Nat.lt_succ_of_le (Nat.mul_le_mul_right s₂.length (Nat.le_of_lt_succ r.isLt))⟩
  refine ⟨f, fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab hn, fun r ↦ ?_⟩
  change zassenhausTerm s₁ s₂ (f r) = s₁ r
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r.isLt) with hrlt | hreq
  · let i : Fin s₁.length := ⟨r.val, hrlt⟩
    have hf : f r = ⟨i.val * s₂.length + (0 : Fin (s₂.length + 1)).val,
        mul_add_lt_mul_succ i 0⟩ := Fin.ext (by simp [f, i])
    rw [hf, zassenhausTerm_mul_add s₁ s₂ hn, s₂.apply_zero, inf_bot_eq, sup_bot_eq]; rfl
  · rw [show f r = Fin.last (s₁.length * s₂.length) from Fin.ext (by simp [f, hreq]),
      zassenhausTerm_last, show r = Fin.last s₁.length from Fin.ext hreq, s₁.apply_last]

/-- **Schreier's Subnormal Refinement Theorem**: any two subnormal series `s₁` and `s₂` from `⊥`
to `⊤` in an arbitrary group `G` admit common refinements `s₁'` and `s₂'` that are equivalent. -/
theorem exists_common_refinement (s₁ s₂ : SubnormalSeries G) :
    ∃ s₁' s₂' : SubnormalSeries G,
      s₁.IsRefinement s₁' ∧ s₂.IsRefinement s₂' ∧ s₁'.Equivalent s₂' := by
  rcases Nat.eq_zero_or_pos s₁.length with hm0 | hm
  · exact ⟨s₂, s₂, isRefinement_of_length_eq_zero hm0, IsRefinement.refl s₂, Equivalent.refl s₂⟩
  · rcases Nat.eq_zero_or_pos s₂.length with hn0 | hn
    · exact ⟨s₁, s₁, IsRefinement.refl s₁, isRefinement_of_length_eq_zero hn0, Equivalent.refl s₁⟩
    · let s₁' := zassenhausSeries s₁ s₂ hm hn
      let s₂' := zassenhausSeries s₂ s₁ hn hm
      let σ : Fin s₁'.length ≃ Fin s₂'.length :=
        (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv
      refine ⟨s₁', s₂', isRefinement_zassenhausSeries s₁ s₂ hm hn,
        isRefinement_zassenhausSeries s₂ s₁ hn hm, σ, fun p ↦ ?_⟩
      let i : Fin s₁.length := p.divNat
      let j : Fin s₂.length := p.modNat
      have := (isNormalStep_sup_inf_right (s₁.step i) (s₂.step j)).normal_subgroupOf
      have := (isNormalStep_sup_inf_left (s₁.step i) (s₂.step j)).normal_subgroupOf
      have hs₁_lo : s₁' (Fin.castSucc p) =
          s₁ (Fin.castSucc i) ⊔ (s₁ (Fin.succ i) ⊓ s₂ (Fin.castSucc j)) :=
        zassenhausTerm_castSucc_eq s₁ s₂ p
      have hs₁_hi : s₁' (Fin.succ p) =
          s₁ (Fin.castSucc i) ⊔ (s₁ (Fin.succ i) ⊓ s₂ (Fin.succ j)) :=
        zassenhausTerm_succ_eq s₁ s₂ hn p
      let q : Fin (s₂.length * s₁.length) := σ p
      have hq : finProdFinEquiv.symm q = (j, i) := finProdFinEquiv.symm_apply_apply (j, i)
      have hq_div : q.divNat = j := congrArg Prod.fst hq
      have hq_mod : q.modNat = i := congrArg Prod.snd hq
      have hs₂_lo : s₂' (Fin.castSucc (σ p)) =
          s₂ (Fin.castSucc j) ⊔ (s₁ (Fin.castSucc i) ⊓ s₂ (Fin.succ j)) := by
        change zassenhausTerm s₂ s₁ (Fin.castSucc q) = _
        rw [zassenhausTerm_castSucc_eq, hq_div, hq_mod, inf_comm]
      have hs₂_hi : s₂' (Fin.succ (σ p)) =
          s₂ (Fin.castSucc j) ⊔ (s₁ (Fin.succ i) ⊓ s₂ (Fin.succ j)) := by
        change zassenhausTerm s₂ s₁ (Fin.succ q) = _
        rw [zassenhausTerm_succ_eq s₂ s₁ hm, hq_div, hq_mod, inf_comm]
      exact ⟨((QuotientGroup.equivQuotientSubgroupOfOfEq hs₁_lo hs₁_hi).trans
        (QuotientGroup.zassenhausButterflyMulEquiv (s₁.step i) (s₂.step j))).trans
        (QuotientGroup.equivQuotientSubgroupOfOfEq hs₂_lo hs₂_hi).symm⟩

end SchreierRefinement
end Subgroup.SubnormalSeries

section DihedralButterflyWitnesses
namespace Subgroup

/-- The order-`2` reflection subgroup `S₀ = ⟨sr 0⟩` of `DihedralGroup 4`. -/
def dihedralFourReflSubgroup : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)

/-- Definitional unfolding of `Subgroup.dihedralFourReflSubgroup`. -/
theorem dihedralFourReflSubgroup_def :
    dihedralFourReflSubgroup = zpowers (DihedralGroup.sr 0) := rfl

/-- Membership criterion for `Subgroup.dihedralFourReflSubgroup`. -/
@[simp, grind =] theorem mem_dihedralFourReflSubgroup_iff {g : DihedralGroup 4} :
    g ∈ dihedralFourReflSubgroup ↔ g = 1 ∨ g = DihedralGroup.sr 0 :=
  TauCeti.mem_zpowers_dihedralSr_iff

/-- The order-`4` Klein four-subgroup `V = ⟨r 2, sr 0⟩` of `DihedralGroup 4`. -/
def dihedralFourKleinSubgroup : Subgroup (DihedralGroup 4) :=
  closure {DihedralGroup.r 2, DihedralGroup.sr 0}

/-- Definitional unfolding of `Subgroup.dihedralFourKleinSubgroup`. -/
theorem dihedralFourKleinSubgroup_def :
    dihedralFourKleinSubgroup = closure {DihedralGroup.r 2, DihedralGroup.sr 0} := rfl

/-- Membership criterion for `Subgroup.dihedralFourKleinSubgroup`. -/
@[simp, grind =] theorem mem_dihedralFourKleinSubgroup_iff {g : DihedralGroup 4} :
    g ∈ dihedralFourKleinSubgroup ↔
      g = DihedralGroup.r 0 ∨ g = DihedralGroup.r 2 ∨
        g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 2 := by
  let K : Subgroup (DihedralGroup 4) :=
    { carrier := {x | x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2}, one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
      inv_mem' := by rintro a (rfl | rfl | rfl | rfl) <;> decide }
  have hEq : dihedralFourKleinSubgroup = K := by
    refine le_antisymm ((closure_le K).mpr fun x hx ↦ ?_) fun x hx ↦ ?_
    · rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact Or.inr (Or.inl rfl)
      · exact Set.mem_singleton_iff.mp hx' ▸ Or.inr (Or.inr (Or.inl rfl))
    · rcases hx with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact subset_closure (Or.inl rfl)
      · exact subset_closure (Or.inr rfl)
      · rw [show DihedralGroup.sr (2 : ZMod 4) = .sr 0 * .r 2 by decide]
        exact mul_mem (subset_closure (Or.inr rfl)) (subset_closure (Or.inl rfl))
  change g ∈ dihedralFourKleinSubgroup ↔ g ∈ K; rw [hEq]

/-- In `DihedralGroup 4`, `S₀ = ⟨sr 0⟩` is normal inside the Klein subgroup `V = ⟨r 2, sr 0⟩`. -/
theorem isNormalStep_dihedralFourRefl_klein :
    IsNormalStep dihedralFourReflSubgroup dihedralFourKleinSubgroup := by
  rw [isNormalStep_iff_forall_conj_mem]
  refine ⟨fun g hg ↦ ?_, fun h hh k hk ↦ ?_⟩
  · rcases mem_dihedralFourReflSubgroup_iff.mp hg with rfl | rfl <;>
      simp [mem_dihedralFourKleinSubgroup_iff]
  · rw [mem_dihedralFourReflSubgroup_iff] at hh ⊢
    rcases hh with rfl | rfl <;>
      rcases mem_dihedralFourKleinSubgroup_iff.mp hk with rfl | rfl | rfl | rfl <;> decide

/-- The Klein four-subgroup `V = ⟨r 2, sr 0⟩` is normal in `DihedralGroup 4`. -/
instance instNormalDihedralFourKleinSubgroup : dihedralFourKleinSubgroup.Normal where
  conj_mem h hh g := by
    rw [mem_dihedralFourKleinSubgroup_iff] at hh ⊢
    rcases g with i | i <;> fin_cases i <;> rcases hh with rfl | rfl | rfl | rfl <;> decide

/-- `V ⊴ ⊤` is a normal step in `DihedralGroup 4`. -/
theorem isNormalStep_dihedralFourKlein_top : IsNormalStep dihedralFourKleinSubgroup ⊤ :=
  Normal.isNormalStep inferInstance le_top

/-- The reflection subgroup `S₀ = ⟨sr 0⟩` is *not* normal in `DihedralGroup 4`. -/
theorem not_normal_dihedralFourReflSubgroup : ¬ dihedralFourReflSubgroup.Normal := fun hN ↦ by
  have hmem := mem_dihedralFourReflSubgroup_iff.mp <|
    hN.conj_mem _ (mem_dihedralFourReflSubgroup_iff.mpr (Or.inr rfl)) (DihedralGroup.r 1)
  revert hmem; decide

/-- Negative witness for `Subgroup.IsNormalStep`: `(S₀, ⊤)` is not a normal step in `D_4`. -/
theorem not_isNormalStep_dihedralFourRefl_top : ¬ IsNormalStep dihedralFourReflSubgroup ⊤ :=
  mt isNormalStep_top_iff.mp not_normal_dihedralFourReflSubgroup

/-- The length-`3` subnormal series `⊥ ⊴ S₀ ⊴ V ⊴ ⊤` of `DihedralGroup 4`. -/
def dihedralFourSubnormalSeries : SubnormalSeries (DihedralGroup 4) :=
  ⟨⟨3, ![⊥, dihedralFourReflSubgroup, dihedralFourKleinSubgroup, ⊤], fun i ↦ by
      fin_cases i; exacts [isNormalStep_bot _, isNormalStep_dihedralFourRefl_klein,
        isNormalStep_dihedralFourKlein_top]⟩, rfl, rfl⟩

/-- Definitional unfolding of `Subgroup.dihedralFourSubnormalSeries`. -/
theorem dihedralFourSubnormalSeries_def :
    dihedralFourSubnormalSeries =
      ⟨⟨3, ![⊥, dihedralFourReflSubgroup, dihedralFourKleinSubgroup, ⊤], fun i ↦ by
          fin_cases i; exacts [isNormalStep_bot _, isNormalStep_dihedralFourRefl_klein,
            isNormalStep_dihedralFourKlein_top]⟩, rfl, rfl⟩ := rfl

/-- The subnormal series `Subgroup.dihedralFourSubnormalSeries` has length `3`. -/
@[simp, grind =] theorem length_dihedralFourSubnormalSeries :
    dihedralFourSubnormalSeries.length = 3 := rfl

/-- `DihedralGroup 4` admits a subnormal series (`⊥ ⊴ S₀ ⊴ V ⊴ ⊤`) with a non-normal term `S₀`. -/
theorem exists_subnormalSeries_not_normal_term_dihedralFour :
    ∃ (s : SubnormalSeries (DihedralGroup 4)) (i : Fin (s.length + 1)), ¬ (s i).Normal :=
  ⟨dihedralFourSubnormalSeries, 1, not_normal_dihedralFourReflSubgroup⟩

/-- Positive strict refinement witness on `DihedralGroup 4`: `⊥ ⊴ S₀ ⊴ V ⊴ ⊤` strictly refines
`⊥ ⊴ ⊤`. -/
theorem isRefinement_botTop_dihedralFourSubnormal :
    (SubnormalSeries.botTop (DihedralGroup 4)).IsRefinement dihedralFourSubnormalSeries ∧
      SubnormalSeries.botTop (DihedralGroup 4) ≠ dihedralFourSubnormalSeries := by
  refine ⟨⟨![0, 3], fun a b hab ↦ ?_, fun i ↦ by fin_cases i <;> rfl⟩, fun hEq ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · exact absurd (congrArg SubnormalSeries.length hEq) (by decide)

/-- Negative refinement witness on `DihedralGroup 4`: `⊥ ⊴ ⊤` does not refine `⊥ ⊴ S₀ ⊴ V ⊴ ⊤`. -/
theorem not_isRefinement_dihedralFourSubnormal_botTop :
    ¬ dihedralFourSubnormalSeries.IsRefinement (SubnormalSeries.botTop (DihedralGroup 4)) :=
  fun href ↦ absurd href.length_le (by decide)

/-- Negative equivalence witness on `DihedralGroup 4`. -/
theorem not_equivalent_botTop_dihedralFourSubnormal :
    ¬ (SubnormalSeries.botTop (DihedralGroup 4)).Equivalent dihedralFourSubnormalSeries :=
  fun heq ↦ absurd heq.length_eq (by decide)

/-- Positive nontrivial equivalence witness on `DihedralGroup 4`: there exist two distinct
subnormal series of `DihedralGroup 4` that are equivalent. -/
theorem exists_ne_and_equivalent_dihedralFour :
    ∃ s₁ s₂ : SubnormalSeries (DihedralGroup 4), s₁ ≠ s₂ ∧ s₁.Equivalent s₂ := by
  let t₁ : SubnormalSeries (DihedralGroup 4) :=
    ⟨⟨2, ![⊥, ⊥, ⊤], fun i ↦ by fin_cases i; exacts [isNormalStep_refl ⊥, isNormalStep_bot ⊤]⟩,
      rfl, rfl⟩
  let t₂ : SubnormalSeries (DihedralGroup 4) :=
    ⟨⟨2, ![⊥, ⊤, ⊤], fun i ↦ by fin_cases i; exacts [isNormalStep_bot ⊤, isNormalStep_refl ⊤]⟩,
      rfl, rfl⟩
  refine ⟨t₁, t₂, fun h ↦ ?_, ⟨Equiv.swap (0 : Fin 2) (1 : Fin 2), fun i ↦ ?_⟩⟩
  · let at1 : SubnormalSeries (DihedralGroup 4) → Subgroup (DihedralGroup 4) :=
      fun s ↦ if hs : 1 < s.length + 1 then s ⟨1, hs⟩ else ⊥
    have hbotTop : (⊥ : Subgroup (DihedralGroup 4)) = ⊤ := congrArg at1 h
    exact TauCeti.dihedralSr_ne_one (0 : ZMod 4) (mem_bot.mp (hbotTop.symm ▸ mem_top _))
  · fin_cases i
    · change Nonempty (↥(⊥ : Subgroup (DihedralGroup 4)) ⧸
          (⊥ : Subgroup (DihedralGroup 4)).subgroupOf ⊥ ≃*
        ↥(⊤ : Subgroup (DihedralGroup 4)) ⧸ (⊤ : Subgroup (DihedralGroup 4)).subgroupOf ⊤)
      refine ⟨{ toFun := fun _ ↦ 1, invFun := fun _ ↦ 1, left_inv := ?_, right_inv := ?_,
                map_mul' := fun _ _ ↦ (mul_one 1).symm }⟩
      · exact fun q ↦ QuotientGroup.induction_on q fun ⟨x, hx⟩ ↦ by cases mem_bot.mp hx; rfl
      · exact fun q ↦ QuotientGroup.induction_on q fun ⟨x, hx⟩ ↦
          ((QuotientGroup.eq_one_iff (⟨x, hx⟩ : ↥(⊤ : Subgroup (DihedralGroup 4)))).mpr hx).symm
    · exact ⟨MulEquiv.refl _⟩

end Subgroup
namespace QuotientGroup
open Subgroup

private lemma mem_klein_inf_rotations_iff {g : DihedralGroup 4} :
    g ∈ dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4 ↔
      g = DihedralGroup.r 0 ∨ g = DihedralGroup.r 2 := by
  rw [mem_inf, mem_dihedralFourKleinSubgroup_iff, TauCeti.mem_dihedralRotations_iff]
  refine ⟨fun ⟨hV, ⟨i, hi⟩⟩ ↦ ?_, ?_⟩
  · rcases hV with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hi
  · rintro (rfl | rfl); exacts [⟨Or.inl rfl, 0, rfl⟩, ⟨Or.inr (Or.inl rfl), 2, rfl⟩]

private lemma natCard_klein_inf_rotations :
    Nat.card ↥(dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4) = 2 := by
  let e : Bool ≃ ↥(dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4) :=
    { toFun := fun b ↦ ⟨if b then DihedralGroup.r 2 else DihedralGroup.r 0,
        by cases b <;> exact mem_klein_inf_rotations_iff.mpr (by decide)⟩
      invFun := fun x ↦ decide (x.val = DihedralGroup.r 2)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        rcases mem_klein_inf_rotations_iff.mp hx with rfl | rfl
        · have hne : (1 : DihedralGroup 4) ≠ DihedralGroup.r 2 := by decide
          simp [hne]
        · simp }
  simpa using (Nat.card_congr e).symm

/-- For `⊥ ⊴ V` and `⊥ ⊴ R` in `DihedralGroup 4`, the left butterfly factor has cardinality `2`. -/
theorem natCard_zassenhausButterfly_dihedralFour_left :
    Nat.card (↥((⊥ : Subgroup (DihedralGroup 4)) ⊔
      (dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4)) ⧸
      ((⊥ : Subgroup (DihedralGroup 4)) ⊔ (dihedralFourKleinSubgroup ⊓ ⊥)).subgroupOf
        ((⊥ : Subgroup (DihedralGroup 4)) ⊔
          (dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4))) = 2 := by
  rw [natCard_butterflySpine_eq (isNormalStep_bot _) (isNormalStep_bot _)]
  have hbot : (((⊥ : Subgroup (DihedralGroup 4)) ⊓ TauCeti.dihedralRotations 4) ⊔
      (dihedralFourKleinSubgroup ⊓ ⊥)).subgroupOf
        (dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4) = ⊥ := by simp
  exact (Nat.card_congr ((quotientMulEquivOfEq hbot).trans quotientBot).toEquiv).trans
    natCard_klein_inf_rotations

/-- For `⊥ ⊴ V` and `⊥ ⊴ R` in `DihedralGroup 4`, the right butterfly factor has cardinality `2`. -/
theorem natCard_zassenhausButterfly_dihedralFour_right :
    Nat.card (↥((⊥ : Subgroup (DihedralGroup 4)) ⊔
      (dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4)) ⧸
      ((⊥ : Subgroup (DihedralGroup 4)) ⊔
        ((⊥ : Subgroup (DihedralGroup 4)) ⊓ TauCeti.dihedralRotations 4)).subgroupOf
        ((⊥ : Subgroup (DihedralGroup 4)) ⊔
          (dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4))) = 2 := by
  rw [← natCard_zassenhausButterfly_eq (isNormalStep_bot _) (isNormalStep_bot _)]
  exact natCard_zassenhausButterfly_dihedralFour_left

/-- Active non-vacuity witness on `DihedralGroup 4`: for the non-normal step `S₀ ⊴ V` and
`⊥ ⊴ R`, `zassenhausButterflyMulEquiv` actively maps a coset in the left wing `S₀ ⊔ (V ⊓ R)` to a
non-identity element in the right wing `⊥ ⊔ (V ⊓ R)`. -/
theorem exists_zassenhausButterflyMulEquiv_dihedralFour_ne_one :
    have := (isNormalStep_sup_inf_left isNormalStep_dihedralFourRefl_klein
      (isNormalStep_bot (TauCeti.dihedralRotations 4))).normal_subgroupOf
    ∃ u : ↥(dihedralFourReflSubgroup ⊔
        (dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4)),
      zassenhausButterflyMulEquiv isNormalStep_dihedralFourRefl_klein
        (isNormalStep_bot (TauCeti.dihedralRotations 4)) (mk u) ≠ 1 := by
  let hA := isNormalStep_dihedralFourRefl_klein
  let hB := isNormalStep_bot (TauCeti.dihedralRotations 4)
  have := (isNormalStep_sup_inf_left hA hB).normal_subgroupOf
  have ha' : DihedralGroup.sr 0 ∈ dihedralFourReflSubgroup :=
    mem_dihedralFourReflSubgroup_iff.mpr (Or.inr rfl)
  have hx : DihedralGroup.r 2 ∈ dihedralFourKleinSubgroup ⊓ TauCeti.dihedralRotations 4 :=
    mem_klein_inf_rotations_iff.mpr (Or.inr rfl)
  refine ⟨⟨DihedralGroup.sr 0 * DihedralGroup.r 2, mul_mem_sup ha' hx⟩, ?_⟩
  rw [zassenhausButterflyMulEquiv_mk_mul hA hB ha' (one_mem _) hx]
  intro h1; rw [eq_one_iff, mem_subgroupOf] at h1
  have hr2 : DihedralGroup.r 2 ∈ dihedralFourReflSubgroup ⊓ TauCeti.dihedralRotations 4 := by
    simpa only [one_mul, bot_sup_eq] using h1
  have hr2' := mem_dihedralFourReflSubgroup_iff.mp hr2.1
  revert hr2'; decide

end QuotientGroup
end DihedralButterflyWitnesses
