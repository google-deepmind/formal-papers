module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import Mathlib.Order.Minimal

import Mathlib.Order.Zorn
import TauCeti.GroupTheory.FreeGroup.ConjugateBasis

/-!
# Varieties of Groups

This module develops varieties of groups presented by sets of finitary group laws
`w : FreeGroup (Fin m)`, Birkhoff closure properties (subgroups, quotients, direct products,
isomorphisms, and directed unions of subgroups), Zorn's lemma for maximal `V`-subgroups,
characterization of proper varieties via the rank-2 free group `FreeGroup (Fin 2)`, and standard
concrete varieties (trivial, all groups, abelian, nilpotent of class at most `c`, solvable of
derived length at most `d`, and bounded exponent dividing `e`).

## Main declarations

* `PaperLib.Group.Variety`: a variety of groups presented by a set of finitary laws
  `laws : Set (Σ m : ℕ, FreeGroup (Fin m))`.
* `PaperLib.Group.Variety.Mem`, `PaperLib.Group.Variety.mem_def`, `PaperLib.Group.Variety.mem_iff`:
  membership of a group `G : Type*` in a variety `V`.
* `PaperLib.Group.Variety.IsProper`, `PaperLib.Group.Variety.isProper_def`,
  `PaperLib.Group.Variety.isProper_iff`: properness of a variety (not containing all groups).
* `PaperLib.Group.Variety.Mem.of_injective`, `PaperLib.Group.Variety.Mem.subgroup`,
  `PaperLib.Group.Variety.Mem.subgroup_of_le`, `PaperLib.Group.Variety.Mem.of_surjective`,
  `PaperLib.Group.Variety.Mem.prod`, `PaperLib.Group.Variety.Mem.pi`,
  `PaperLib.Group.Variety.Mem.iff_of_mulEquiv`, `PaperLib.Group.Variety.Mem.of_subsingleton`,
  `PaperLib.Group.Variety.Mem.bot`, `PaperLib.Group.Variety.Mem.iSup_of_directed`,
  `PaperLib.Group.Variety.Mem.iSup_of_monotone`, `PaperLib.Group.Variety.Mem.sSup_of_isChain`:
  Birkhoff and directed-union closure properties.
* `PaperLib.Group.Variety.exists_maximal_subgroup_ge`: Zorn's lemma embedding every `V`-subgroup
  into a maximal `V`-subgroup.
* `PaperLib.Group.Variety.mem_freeGroup_fin_two_iff`,
  `PaperLib.Group.Variety.isProper_iff_not_mem_freeGroup_fin_two`,
  `PaperLib.Group.Variety.isProper_iff_exists_ne_one`,
  `PaperLib.Group.Variety.mem_all_of_not_isProper`, `PaperLib.Group.Variety.isProper_of_not_mem`,
  `PaperLib.Group.Variety.not_injective_freeGroup_fin_two_of_isProper`: characterization of proper
  varieties via `FreeGroup (Fin 2)`.
* `PaperLib.Group.Variety.top`, `PaperLib.Group.Variety.bot`, `PaperLib.Group.Variety.abelian`,
  `PaperLib.Group.Variety.nilpotent`, `PaperLib.Group.Variety.solvable`,
  `PaperLib.Group.Variety.exponent`: canonical concrete varieties with membership equivalences and
  `[Nontrivial]` witnesses.

## References

* Mohammad Shahryari, *Nullstellensatz for relative existentially closed groups*,
  arXiv:2105.09520 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

namespace Group

/-- A variety of groups, presented by a set of finitary group laws `w : FreeGroup (Fin m)` across
finite arities `m : ℕ`. -/
@[ext]
structure Variety where
  /-- The defining set of finitary group laws `(m, w)` with `w : FreeGroup (Fin m)`. -/
  laws : Set (Σ m : ℕ, FreeGroup (Fin m))

namespace Variety

section Membership

/-- A group `G` belongs to a variety `V` if `G` satisfies every identity in `V.laws`. -/
@[expose]
def Mem (V : Variety) (G : Type*) [Group G] : Prop :=
  ∀ w ∈ V.laws, _root_.Group.SatisfiesIdentity G w.2

/-- Definitional unfolding of `PaperLib.Group.Variety.Mem`. -/
theorem mem_def (V : Variety) (G : Type*) [Group G] :
    V.Mem G ↔ ∀ w ∈ V.laws, _root_.Group.SatisfiesIdentity G w.2 :=
  Iff.rfl

/-- Characterization of membership in a variety `V` via satisfaction of every law in `V.laws`. -/
@[grind =]
theorem mem_iff {V : Variety} {G : Type*} [Group G] :
    V.Mem G ↔ ∀ w ∈ V.laws, _root_.Group.SatisfiesIdentity G w.2 :=
  Iff.rfl

/-- Membership characterization for a variety constructed directly via `Variety.mk`. -/
@[grind =]
theorem mem_mk {L : Set (Σ m : ℕ, FreeGroup (Fin m))} {G : Type*} [Group G] :
    (Variety.mk L).Mem G ↔ ∀ w ∈ L, _root_.Group.SatisfiesIdentity G w.2 :=
  Iff.rfl

/-- A variety `V` is proper if there exists a group `G` not belonging to `V`. -/
@[expose]
def IsProper (V : Variety) : Prop :=
  ∃ (G : Type) (_ : Group G), ¬ V.Mem G

/-- Definitional unfolding of `PaperLib.Group.Variety.IsProper`. -/
theorem isProper_def (V : Variety) :
    V.IsProper ↔ ∃ (G : Type) (_ : Group G), ¬ V.Mem G :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Group.Variety.IsProper`. -/
@[grind =]
theorem isProper_iff {V : Variety} :
    V.IsProper ↔ ∃ (G : Type) (_ : Group G), ¬ V.Mem G :=
  Iff.rfl

end Membership

section Closure

variable {V : Variety}

/-- Membership in a variety is inherited along injective group homomorphisms. -/
theorem Mem.of_injective {G H : Type*} [Group G] [Group H] (hH : V.Mem H)
    (φ : G →* H) (hφ : Function.Injective φ) : V.Mem G :=
  fun w hw ↦ (hH w hw).of_injective φ hφ

/-- Every subgroup of a group in `V` belongs to `V`. -/
theorem Mem.subgroup {G : Type*} [Group G] (hG : V.Mem G) (H : Subgroup G) : V.Mem H :=
  hG.of_injective H.subtype Subtype.val_injective

/-- If `H ≤ K` are subgroups of `G` and `K` belongs to `V`, then `H` belongs to `V`. -/
theorem Mem.subgroup_of_le {G : Type*} [Group G] {H K : Subgroup G}
    (hK : V.Mem K) (hHK : H ≤ K) : V.Mem H :=
  hK.of_injective (Subgroup.inclusion hHK) (Subgroup.inclusion_injective hHK)

/-- Membership in a variety is preserved under surjective group homomorphisms (quotients). -/
theorem Mem.of_surjective {G H : Type*} [Group G] [Group H] (hG : V.Mem G)
    (φ : G →* H) (hφ : Function.Surjective φ) : V.Mem H :=
  fun w hw ↦ (hG w hw).of_surjective φ hφ

/-- Membership in a variety is preserved under binary direct products. -/
theorem Mem.prod {G H : Type*} [Group G] [Group H] (hG : V.Mem G) (hH : V.Mem H) :
    V.Mem (G × H) :=
  fun w hw ↦ (hG w hw).prod (hH w hw)

/-- Membership in a variety is preserved under arbitrary indexed direct products. -/
theorem Mem.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (hG : ∀ i, V.Mem (G i)) :
    V.Mem (∀ i, G i) :=
  fun w hw ↦ _root_.Group.SatisfiesIdentity.pi fun i ↦ hG i w hw

/-- Multiplicatively isomorphic groups belong to the same varieties. -/
theorem Mem.iff_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    V.Mem G ↔ V.Mem H :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- Every trivial (subsingleton) group belongs to every variety. -/
theorem Mem.of_subsingleton {G : Type*} [Group G] [Subsingleton G] : V.Mem G :=
  fun _ _ _ ↦ Subsingleton.elim _ 1

/-- The trivial subgroup `⊥` of any group belongs to every variety. -/
theorem Mem.bot {G : Type*} [Group G] : V.Mem (⊥ : Subgroup G) :=
  Mem.of_subsingleton

private lemma exists_forall_mem_of_directed {G : Type*} [Group G] {ι : Type*} [Nonempty ι]
    {H : ι → Subgroup G} (hd : Directed (· ≤ ·) H) :
    ∀ {m : ℕ} (g : Fin m → ↥(⨆ i, H i)), ∃ i : ι, ∀ k : Fin m, (g k : G) ∈ H i
  | 0, _ =>
    let ⟨i₀⟩ := ‹Nonempty ι›
    ⟨i₀, fun k ↦ Fin.elim0 k⟩
  | m + 1, g => by
    obtain ⟨i₁, hi₁⟩ := exists_forall_mem_of_directed hd (g ∘ Fin.castSucc)
    obtain ⟨i₂, hi₂⟩ := (Subgroup.mem_iSup_of_directed hd).mp (g (Fin.last m)).property
    obtain ⟨i, h1, h2⟩ := hd i₁ i₂
    refine ⟨i, fun k ↦ ?_⟩
    refine Fin.lastCases ?_ ?_ k
    · exact h2 hi₂
    · intro j
      exact h1 (hi₁ j)

/-- A directed union (supremum) of `V`-subgroups of `G` belongs to `V`. -/
theorem Mem.iSup_of_directed {G : Type*} [Group G] {ι : Type*} [Nonempty ι]
    {H : ι → Subgroup G} (hd : Directed (· ≤ ·) H) (hH : ∀ i, V.Mem (H i)) :
    V.Mem ↥(⨆ i, H i) := by
  intro w hw g
  obtain ⟨i, hi⟩ := exists_forall_mem_of_directed hd g
  let g₀ : Fin w.1 → H i := fun k ↦ ⟨(g k : G), hi k⟩
  let inc : H i →* ↥(⨆ j, H j) := Subgroup.inclusion (le_iSup H i)
  have hcomp : inc ∘ g₀ = g := by
    funext k
    exact Subtype.ext rfl
  rw [← hcomp, ← FreeGroup.map_evalWord, hH i w hw g₀, map_one]

/-- An ascending countable union of `V`-subgroups of `G` belongs to `V`. -/
theorem Mem.iSup_of_monotone {G : Type*} [Group G] {H : ℕ → Subgroup G}
    (hm : Monotone H) (hH : ∀ n, V.Mem (H n)) : V.Mem ↥(⨆ n, H n) :=
  Mem.iSup_of_directed hm.directed_le hH

/-- The supremum of a nonempty chain of `V`-subgroups of `G` belongs to `V`. -/
theorem Mem.sSup_of_isChain {G : Type*} [Group G] {c : Set (Subgroup G)}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (hmem : ∀ K ∈ c, V.Mem K) :
    V.Mem ↥(sSup c) := by
  rw [sSup_eq_iSup']
  have : Nonempty c := hne.to_subtype
  exact Mem.iSup_of_directed hc.directedOn.directed_val fun K ↦ hmem K.val K.property

/-- Every `V`-subgroup of a group `G` is contained in a maximal `V`-subgroup of `G` (by Zorn's
lemma). -/
theorem exists_maximal_subgroup_ge (V : Variety) {G : Type*} [Group G] {H : Subgroup G}
    (hH : V.Mem H) :
    ∃ M : Subgroup G, H ≤ M ∧ Maximal (fun K : Subgroup G ↦ V.Mem K) M := by
  apply zorn_le_nonempty₀ {K : Subgroup G | V.Mem K} ?_ H hH
  intro c hc hcc y hy
  exact ⟨sSup c, Mem.sSup_of_isChain hcc ⟨y, hy⟩ fun K hK ↦ hc hK,
    fun K hK ↦ le_sSup hK⟩

end Closure

section Proper

/-- A variety `V` contains the rank-2 free group `FreeGroup (Fin 2)` if and only if every law in
`V.laws` is the trivial word `1`. -/
theorem mem_freeGroup_fin_two_iff (V : Variety) :
    V.Mem (FreeGroup (Fin 2)) ↔ ∀ w ∈ V.laws, w.2 = 1 := by
  constructor
  · intro h w hw
    let k : Fin w.1 → ℤ := fun i ↦ (i.val : ℤ)
    have hk : Function.Injective k := by
      intro i j hij
      exact Fin.ext (Nat.cast_injective hij)
    let g : Fin w.1 → FreeGroup (Fin 2) := fun i ↦
      FreeGroup.of (1 : Fin 2) ^ k i * FreeGroup.of 0 * (FreeGroup.of 1 ^ k i)⁻¹
    have hinj : Function.Injective (FreeGroup.lift g) :=
      (FreeGroup.injective_lift_conj_zpow_iff_of_ne (by decide)).mpr hk
    apply hinj
    rw [map_one]
    exact h w hw g
  · intro h w hw g
    rw [h w hw, FreeGroup.evalWord_one]

/-- A variety `V` is proper if and only if it does not contain `FreeGroup (Fin 2)`. -/
theorem isProper_iff_not_mem_freeGroup_fin_two (V : Variety) :
    V.IsProper ↔ ¬ V.Mem (FreeGroup (Fin 2)) := by
  constructor
  · rintro ⟨G, _, hG⟩ hF2
    have htriv := (mem_freeGroup_fin_two_iff V).mp hF2
    exact hG fun w hw g ↦ by rw [htriv w hw, FreeGroup.evalWord_one]
  · intro hF2
    exact ⟨FreeGroup (Fin 2), inferInstance, hF2⟩

/-- A variety `V` is proper if and only if `V.laws` contains at least one nontrivial word. -/
theorem isProper_iff_exists_ne_one (V : Variety) :
    V.IsProper ↔ ∃ w ∈ V.laws, w.2 ≠ 1 := by
  rw [isProper_iff_not_mem_freeGroup_fin_two, mem_freeGroup_fin_two_iff]
  push Not
  rfl

/-- An improper variety contains every group (in any universe). -/
theorem mem_all_of_not_isProper {V : Variety} (hV : ¬ V.IsProper) (G : Type*) [Group G] :
    V.Mem G := by
  rw [isProper_iff_exists_ne_one] at hV
  push Not at hV
  intro w hw g
  rw [hV w hw, FreeGroup.evalWord_one]

/-- If some group (in any universe) fails to belong to `V`, then `V` is proper. -/
theorem isProper_of_not_mem {V : Variety} {G : Type*} [Group G] (hG : ¬ V.Mem G) :
    V.IsProper := by
  by_contra hV
  exact hG (mem_all_of_not_isProper hV G)

/-- No group in a proper variety admits an injective homomorphism from `FreeGroup (Fin 2)`. -/
theorem not_injective_freeGroup_fin_two_of_isProper {V : Variety} (hV : V.IsProper)
    {G : Type*} [Group G] (hG : V.Mem G) (φ : FreeGroup (Fin 2) →* G) :
    ¬ Function.Injective φ :=
  fun hφ ↦ (isProper_iff_not_mem_freeGroup_fin_two V).mp hV (hG.of_injective φ hφ)

end Proper

section ConcreteVarieties

/-- The variety of all groups, defined by the empty set of laws. -/
@[expose]
def top : Variety :=
  ⟨∅⟩

/-- Definitional unfolding of `PaperLib.Group.Variety.top`. -/
theorem top_def : top = ⟨∅⟩ := by
  rfl

/-- Every group belongs to `PaperLib.Group.Variety.top`. -/
@[simp, grind .]
theorem mem_top (G : Type*) [Group G] : top.Mem G :=
  fun _ hw ↦ False.elim hw

/-- The trivial variety consisting of all subsingleton groups, defined by the law `x₀ = 1`. -/
@[expose]
def bot : Variety :=
  ⟨{⟨1, FreeGroup.of 0⟩}⟩

/-- Definitional unfolding of `PaperLib.Group.Variety.bot`. -/
theorem bot_def : bot = ⟨{⟨1, FreeGroup.of 0⟩}⟩ := by
  rfl

/-- A group belongs to `PaperLib.Group.Variety.bot` if and only if it is a `Subsingleton`. -/
@[simp, grind =]
theorem mem_bot_iff (G : Type*) [Group G] : bot.Mem G ↔ Subsingleton G := by
  rw [mem_iff, bot_def, Set.forall_mem_singleton, _root_.Group.satisfiesIdentity_iff]
  constructor
  · intro h
    refine subsingleton_iff.mpr fun x y ↦ ?_
    have hx : x = 1 := by simpa using h (fun _ ↦ x)
    have hy : y = 1 := by simpa using h (fun _ ↦ y)
    rw [hx, hy]
  · intro _ g
    exact Subsingleton.elim _ 1

/-- The variety of abelian groups, defined by `FreeGroup.commutatorWord`. -/
@[expose]
def abelian : Variety :=
  ⟨{⟨2, FreeGroup.commutatorWord⟩}⟩

/-- Definitional unfolding of `PaperLib.Group.Variety.abelian`. -/
theorem abelian_def : abelian = ⟨{⟨2, FreeGroup.commutatorWord⟩}⟩ := by
  rfl

/-- A group belongs to `PaperLib.Group.Variety.abelian` if and only if it is commutative
(`IsMulCommutative G`). -/
@[simp, grind =]
theorem mem_abelian_iff (G : Type*) [Group G] : abelian.Mem G ↔ IsMulCommutative G := by
  rw [mem_iff, abelian_def, Set.forall_mem_singleton,
    _root_.Group.satisfiesIdentity_commutatorWord_iff_mul_comm]
  exact ⟨fun h ↦ ⟨⟨h⟩⟩, fun h x y ↦ h.is_comm.comm x y⟩

/-- The variety of groups nilpotent of class at most `c`, defined by `FreeGroup.nilpotentWord c`.
-/
@[expose]
def nilpotent (c : ℕ) : Variety :=
  ⟨{⟨c + 1, FreeGroup.nilpotentWord c⟩}⟩

/-- Definitional unfolding of `PaperLib.Group.Variety.nilpotent`. -/
theorem nilpotent_def (c : ℕ) : nilpotent c = ⟨{⟨c + 1, FreeGroup.nilpotentWord c⟩}⟩ := by
  rfl

/-- A group belongs to `PaperLib.Group.Variety.nilpotent c` if and only if the `c`-th term of its
lower central series is trivial. -/
@[simp, grind =]
theorem mem_nilpotent_iff (c : ℕ) (G : Type*) [Group G] :
    (nilpotent c).Mem G ↔ (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
  rw [mem_iff, nilpotent_def, Set.forall_mem_singleton,
    _root_.Group.satisfiesIdentity_nilpotentWord_iff]

/-- The variety of groups solvable of derived length at most `d`, defined by
`FreeGroup.solvableWord d`. -/
@[expose]
def solvable (d : ℕ) : Variety :=
  ⟨{⟨2 ^ d, FreeGroup.solvableWord d⟩}⟩

/-- Definitional unfolding of `PaperLib.Group.Variety.solvable`. -/
theorem solvable_def (d : ℕ) : solvable d = ⟨{⟨2 ^ d, FreeGroup.solvableWord d⟩}⟩ := by
  rfl

/-- A group belongs to `PaperLib.Group.Variety.solvable d` if and only if the `d`-th term of its
derived series is trivial. -/
@[simp, grind =]
theorem mem_solvable_iff (d : ℕ) (G : Type*) [Group G] :
    (solvable d).Mem G ↔ Subgroup.derivedSeries G d = ⊥ := by
  rw [mem_iff, solvable_def, Set.forall_mem_singleton,
    _root_.Group.satisfiesIdentity_solvableWord_iff]

/-- The Burnside variety of groups of exponent dividing `e`, defined by `FreeGroup.exponentWord e`.
-/
@[expose]
def exponent (e : ℕ) : Variety :=
  ⟨{⟨1, FreeGroup.exponentWord e⟩}⟩

/-- Definitional unfolding of `PaperLib.Group.Variety.exponent`. -/
theorem exponent_def (e : ℕ) : exponent e = ⟨{⟨1, FreeGroup.exponentWord e⟩}⟩ := by
  rfl

/-- A group belongs to `PaperLib.Group.Variety.exponent e` if and only if `x ^ e = 1` for every
`x : G`. -/
@[grind =]
theorem mem_exponent_iff (e : ℕ) (G : Type*) [Group G] :
    (exponent e).Mem G ↔ ∀ x : G, x ^ e = 1 := by
  rw [mem_iff, exponent_def, Set.forall_mem_singleton,
    _root_.Group.satisfiesIdentity_exponentWord_iff]

end ConcreteVarieties

section Witnesses

/-- The variety `PaperLib.Group.Variety.top` of all groups is not proper. -/
theorem not_isProper_top : ¬ top.IsProper := by
  rw [isProper_iff]
  rintro ⟨G, _, hG⟩
  exact hG (mem_top G)

/-- The variety of abelian groups is proper. -/
theorem isProper_abelian : abelian.IsProper := by
  refine isProper_of_not_mem (G := Equiv.Perm (Fin 3)) fun h ↦ ?_
  rw [mem_iff, abelian_def, Set.forall_mem_singleton] at h
  exact _root_.Group.exists_nontrivial_not_satisfiesIdentity.2 h

/-- Nontrivial positive witness for `Variety.abelian.Mem`: `Multiplicative ℤ` belongs to
`PaperLib.Group.Variety.abelian`. -/
theorem mem_abelian_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ abelian.Mem (Multiplicative ℤ) :=
  ⟨inferInstance, (mem_abelian_iff (Multiplicative ℤ)).mpr inferInstance⟩

/-- Nontrivial negative witness for `Variety.abelian.Mem`: `FreeGroup (Fin 2)` does not belong to
`PaperLib.Group.Variety.abelian`. -/
theorem not_mem_abelian_freeGroup_fin_two :
    Nontrivial (FreeGroup (Fin 2)) ∧ ¬ abelian.Mem (FreeGroup (Fin 2)) := by
  refine ⟨⟨⟨FreeGroup.of 0, FreeGroup.of 1, fun h ↦ ?_⟩⟩,
    (isProper_iff_not_mem_freeGroup_fin_two abelian).mp isProper_abelian⟩
  have h01 : (0 : Fin 2) = 1 := FreeGroup.of_injective h
  revert h01
  decide

end Witnesses

end Variety

end Group

end PaperLib
