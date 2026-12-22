module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner
public import TauCeti.GroupTheory.FreeGroup.Paradoxical

import Mathlib.Combinatorics.Hall.Basic
import PaperLib.GroupTheory.Amenable.FourRegularForest
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Translation-Like Actions of Non-Abelian Free Groups and Whyte's Criterion

This module develops translation-like actions of groups on metric spaces
(`Group.IsTranslationLikeAction` and `Group.HasTranslationLikeAction`) and proves Whyte's
geometric criterion characterizing non-amenable finitely generated groups via translation-like
actions of the rank-two free group $F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\,2)$ under standard Lean
axioms:

1. **Definitions and API**: a group action of $\Gamma$ on a metric space $X$ is
   *translation-like* (`Group.IsTranslationLikeAction`) if it is free
   ($\gamma \cdot x = x \implies \gamma = 1$) and every group element has uniformly bounded
   displacement ($\exists C \in \mathbb{R},\; \forall x \in X,\; d(x, \gamma \cdot x) \le C$).
2. **Self-actions and rank-two free group base case**: every group $G$ with generating set
   $A \subseteq G$ acts translation-like on `(Group.WithWordDist A)` via right multiplication
   $\gamma \cdot x = x \gamma^{-1}$ (`Group.hasTranslationLikeAction_self`), yielding the base
   case `Group.hasTranslationLikeAction_freeGroup_fin2_self` on `FreeGroup (Fin 2)`.
3. **Whyte's converse and $\mathbb{Z}$-sharpness**: any finitely generated group admitting a
   translation-like action of `FreeGroup (Fin 2)` on its word-metric space cannot admit Følner sets
   (`Group.not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup`) and is non-amenable in the
   discrete topology (`Group.not_amenable_of_hasTranslationLikeAction_freeGroup`). Consequently,
   `Multiplicative ℤ` admits no translation-like action of `FreeGroup (Fin 2)`
   (`Group.not_hasTranslationLikeAction_freeGroup_multiplicative_int`).
4. **Right-Følner doubling lemma**: every group without Følner sets (or non-amenable topological
   group) admits a finite subset $T_0$ doubling every nonempty finite subset on the right,
   $2 \lvert F \rvert < \lvert F \cdot T_0 \rvert$
   (`Group.exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets`,
   `Group.exists_finset_two_mul_lt_card_mul_of_not_amenable`).
5. **Whyte's theorem and criterion**: the forward direction of Whyte's theorem
   (`Group.whyte_not_hasFoelnerSets_hasTranslationLike_freeGroup`, following K. Whyte,
   *Amenability, bi-Lipschitz equivalence, and the von Neumann conjecture*, Duke Math. J. 99(1),
   1999, 93–112, Theorem 6.1, and T. Ceccherini-Silberstein and M. Coornaert,
   *Cellular Automata and Groups*, 2010, Theorem 4.9.2), proved unconditionally via iterated
   right-Følner expansion, Hall's marriage theorem, Cantor–Schröder–Bernstein, and
   `PaperLib.Group.exists_free_bounded_freeGroup_action_of_equiv_fin3`, together with the resulting
   characterizations `Group.not_hasFoelnerSets_iff_hasTranslationLike_freeGroup` and
   `Group.not_amenable_iff_hasTranslationLike_freeGroup`.

## Main declarations

- `Group.IsTranslationLikeAction`, `Group.isTranslationLikeAction_def`,
  `Group.isTranslationLikeAction_iff`.
- `Group.HasTranslationLikeAction`, `Group.hasTranslationLikeAction_def`,
  `Group.hasTranslationLikeAction_iff`.
- `Group.hasTranslationLikeAction_self`, `Group.hasTranslationLikeAction_freeGroup_fin2_self`.
- `Group.not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup`,
  `Group.not_amenable_of_hasTranslationLikeAction_freeGroup`,
  `Group.closure_singleton_multiplicative_int`,
  `Group.not_hasTranslationLikeAction_freeGroup_multiplicative_int`.
- `Group.exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets`,
  `Group.exists_finset_two_mul_lt_card_mul_of_not_amenable`.
- `Group.whyte_not_hasFoelnerSets_hasTranslationLike_freeGroup`,
  `Group.not_hasFoelnerSets_iff_hasTranslationLike_freeGroup`,
  `Group.not_amenable_iff_hasTranslationLike_freeGroup`.

## References

* Sebastián Barbieri, Nicanor Carrasco-Vargas, Paola Rivera-Burgos, *The automorphism group of a
  strongly irreducible subshift on a group*, arXiv:2501.14463 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Finset Function
open scoped Pointwise symmDiff

namespace Group

/-! ### 1. Translation-Like Actions: Definitions and Basic API -/

section Definitions

/-- An action of a group $\Gamma$ on a metric space $X$ is **translation-like** if it is free
($\gamma \cdot x = x \implies \gamma = 1$) and every group element acts with uniformly bounded
displacement ($\exists C \in \mathbb{R},\; \forall x \in X,\; d(x, \gamma \cdot x) \le C$). -/
def IsTranslationLikeAction (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] : Prop :=
  (∀ γ : Γ, ∀ x : X, γ • x = x → γ = 1) ∧
    (∀ γ : Γ, ∃ C : ℝ, ∀ x : X, dist x (γ • x) ≤ C)

/-- Definitional unfolding of `Group.IsTranslationLikeAction`. -/
theorem isTranslationLikeAction_def (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] :
    IsTranslationLikeAction Γ X =
      ((∀ γ : Γ, ∀ x : X, γ • x = x → γ = 1) ∧
        (∀ γ : Γ, ∃ C : ℝ, ∀ x : X, dist x (γ • x) ≤ C)) := by
  rfl

/-- Logical characterization of `Group.IsTranslationLikeAction`. -/
@[simp, grind =]
theorem isTranslationLikeAction_iff {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X] :
    IsTranslationLikeAction Γ X ↔
      (∀ γ : Γ, ∀ x : X, γ • x = x → γ = 1) ∧
        (∀ γ : Γ, ∃ C : ℝ, ∀ x : X, dist x (γ • x) ≤ C) := by
  exact Iff.rfl

/-- A group $\Gamma$ **admits a translation-like action** on a metric space $X$ if there exists a
`MulAction Γ X` instance satisfying `Group.IsTranslationLikeAction Γ X`. -/
def HasTranslationLikeAction (Γ X : Type*) [Group Γ] [MetricSpace X] : Prop :=
  ∃ inst : MulAction Γ X, @IsTranslationLikeAction Γ X _ _ inst

/-- Definitional unfolding of `Group.HasTranslationLikeAction`. -/
theorem hasTranslationLikeAction_def (Γ X : Type*) [Group Γ] [MetricSpace X] :
    HasTranslationLikeAction Γ X =
      (∃ inst : MulAction Γ X, @IsTranslationLikeAction Γ X _ _ inst) := by
  rfl

/-- Logical characterization of `Group.HasTranslationLikeAction`. -/
@[simp, grind =]
theorem hasTranslationLikeAction_iff {Γ X : Type*} [Group Γ] [MetricSpace X] :
    HasTranslationLikeAction Γ X ↔
      ∃ inst : MulAction Γ X, @IsTranslationLikeAction Γ X _ _ inst := by
  exact Iff.rfl

end Definitions

/-! ### 2. Self-Action Base Case and Right-Regular Displacement -/

section SelfAction

/-- Every group $G$ with generating subset $A \subseteq G$ acts translation-like on its
left-invariant word-metric space `(Group.WithWordDist A)` via right multiplication
$\gamma \cdot x = x \gamma^{-1}$. -/
theorem hasTranslationLikeAction_self {G : Type*} [Group G] {A : Set G}
    (hA : Subgroup.closure A = ⊤) :
    @HasTranslationLikeAction G (WithWordDist A) _ (metricSpaceWithWordDist hA) := by
  let _ : MetricSpace (WithWordDist A) := metricSpaceWithWordDist hA
  let instAct : MulAction G (WithWordDist A) :=
    { smul := fun γ x ↦ .ofGroup (x.toGroup * γ⁻¹)
      one_smul := fun x ↦ by
        change WithWordDist.ofGroup (x.toGroup * (1 : G)⁻¹) = x
        rw [inv_one, mul_one, WithWordDist.ofGroup_toGroup]
      mul_smul := fun γ₁ γ₂ x ↦ by
        change WithWordDist.ofGroup (x.toGroup * (γ₁ * γ₂)⁻¹) =
          WithWordDist.ofGroup ((WithWordDist.ofGroup (x.toGroup * γ₂⁻¹)).toGroup * γ₁⁻¹)
        simp only [mul_inv_rev, mul_assoc] }
  refine ⟨instAct, ⟨fun γ x hfix ↦ ?_, fun γ ↦ ⟨(wordLength A γ : ℝ), fun x ↦ ?_⟩⟩⟩
  · have hmul : x.toGroup * γ⁻¹ = x.toGroup := congrArg WithWordDist.toGroup hfix
    exact inv_eq_one.mp (mul_eq_left.mp hmul)
  · change wordDist A x.toGroup (x.toGroup * γ⁻¹) ≤ (wordLength A γ : ℝ)
    rw [wordDist_def, inv_mul_cancel_left, wordLength_inv]

/-- Base case: `FreeGroup (Fin 2)` admits a translation-like action on its own word-metric space
over `Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))`. -/
theorem hasTranslationLikeAction_freeGroup_fin2_self :
    @HasTranslationLikeAction (FreeGroup (Fin 2))
      (WithWordDist (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))) _
      (metricSpaceWithWordDist (FreeGroup.closure_range_of (Fin 2))) :=
  hasTranslationLikeAction_self (FreeGroup.closure_range_of (Fin 2))

end SelfAction

/-! ### 3. Whyte's Converse: Translation-Like Free-Group Actions Imply Non-Amenability -/

section Converse

private lemma card_smul_symmDiff {G : Type*} [Group G] [DecidableEq G] (g : G) (E : Finset G) :
    ((g • E) ∆ E).card = 2 * ((g • E) \ E).card := by
  rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    ← Finset.card_sdiff_comm (Finset.card_smul_finset g E), Nat.two_mul]

private lemma not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup_aux
    {G : Type*} [Group G] (S : Set G) (hSFin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hact : @HasTranslationLikeAction (FreeGroup (Fin 2)) (WithWordDist S) _
      (metricSpaceWithWordDist hS)) :
    ¬ TauCeti.HasFoelnerSets G := by
  classical
  intro hFoelner
  let _ : MetricSpace (WithWordDist S) := metricSpaceWithWordDist hS
  obtain ⟨instAct, hTL⟩ := hact
  let _ : MulAction (FreeGroup (Fin 2)) (WithWordDist S) := instAct
  obtain ⟨hfree, hbound⟩ := isTranslationLikeAction_iff.mp hTL
  let rel : Setoid (WithWordDist S) := MulAction.orbitRel (FreeGroup (Fin 2)) (WithWordDist S)
  let base (x : WithWordDist S) : WithWordDist S := (Quotient.mk rel x).out
  have hbase_smul (γ : FreeGroup (Fin 2)) (x : WithWordDist S) :
      base (γ • x) = base x := by
    have hq : Quotient.mk rel (γ • x) = Quotient.mk rel x :=
      Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, rfl⟩)
    simp only [base, hq]
  have hex_coord (x : WithWordDist S) : ∃ γ : FreeGroup (Fin 2), γ • base x = x := by
    obtain ⟨γ, hγ⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk rel x))
    exact ⟨γ⁻¹, by dsimp only [base]; rw [← hγ, inv_smul_smul]⟩
  let coord (x : WithWordDist S) : FreeGroup (Fin 2) := (hex_coord x).choose
  have hcoord_spec (x : WithWordDist S) : coord x • base x = x := (hex_coord x).choose_spec
  have hcoord_smul (γ : FreeGroup (Fin 2)) (x : WithWordDist S) :
      coord (γ • x) = γ * coord x := by
    have h1 : coord (γ • x) • base x = (γ * coord x) • base x := by
      calc coord (γ • x) • base x
          = coord (γ • x) • base (γ • x) := by rw [hbase_smul]
        _ = γ • x := hcoord_spec (γ • x)
        _ = γ • (coord x • base x) := by rw [hcoord_spec x]
        _ = (γ * coord x) • base x := (mul_smul _ _ _).symm
    have h2 : ((γ * coord x)⁻¹ * coord (γ • x)) • base x = base x := by
      rw [mul_smul, h1, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree _ _ h2)).symm
  let actG (γ : FreeGroup (Fin 2)) (g : G) : G := (γ • WithWordDist.ofGroup (A := S) g).toGroup
  let φ (g : G) : FreeGroup (Fin 2) := coord (WithWordDist.ofGroup (A := S) g)
  have hactG_smul (γ₁ γ₂ : FreeGroup (Fin 2)) (g : G) :
      actG γ₁ (actG γ₂ g) = actG (γ₁ * γ₂) g := by
    simp only [actG, WithWordDist.ofGroup_toGroup, mul_smul]
  have hactG_one (g : G) : actG 1 g = g := by
    simp only [actG, one_smul, WithWordDist.toGroup_ofGroup]
  have hactG_inj (γ : FreeGroup (Fin 2)) : Injective (actG γ) := fun g₁ g₂ h ↦ by
    have h' := congrArg (actG γ⁻¹) h
    simpa only [hactG_smul, inv_mul_cancel, hactG_one] using h'
  have hφ_act (γ : FreeGroup (Fin 2)) (g : G) : φ (actG γ g) = γ * φ g := by
    simp only [φ, actG, hcoord_smul]
  let a : FreeGroup (Fin 2) := FreeGroup.of (0 : Fin 2)
  let b : FreeGroup (Fin 2) := FreeGroup.of (1 : Fin 2)
  obtain ⟨Ca, hCa⟩ := hbound a⁻¹
  obtain ⟨Cb, hCb⟩ := hbound b⁻¹
  let R : ℕ := max (Nat.ceil Ca) (Nat.ceil Cb)
  let T : Finset G := (finite_setOf_wordLength_le hS hSFin R).toFinset
  have hT_one : (1 : G) ∈ T :=
    (Set.Finite.mem_toFinset _).mpr (by simp [wordLength_one])
  have hstep (γ : FreeGroup (Fin 2)) {C : ℝ}
      (hC : ∀ x : WithWordDist S, dist x (γ • x) ≤ C) (hCR : Nat.ceil C ≤ R) (g : G) :
      actG γ g ∈ ({g} : Finset G) * T := by
    refine Finset.mem_mul.mpr ⟨g, Finset.mem_singleton_self g, g⁻¹ * actG γ g, ?_,
      mul_inv_cancel_left g _⟩
    rw [Set.Finite.mem_toFinset]
    have hle : (wordLength S (g⁻¹ * actG γ g) : ℝ) ≤ C := by
      rw [← wordDist_def]
      exact hC (WithWordDist.ofGroup (A := S) g)
    exact Nat.cast_le.mp ((hle.trans (Nat.le_ceil C)).trans (Nat.cast_le.mpr hCR))
  let W₁ : Set (FreeGroup (Fin 2)) := FreeGroup.startsWith (0, true)
  let W₂ : Set (FreeGroup (Fin 2)) := FreeGroup.startsWith (0, false)
  let W₃ : Set (FreeGroup (Fin 2)) := FreeGroup.startsWith (1, true)
  let W₄ : Set (FreeGroup (Fin 2)) := FreeGroup.startsWith (1, false)
  have hcompl_a (w : FreeGroup (Fin 2)) : w ∉ W₁ → a⁻¹ * w ∈ W₂ := by
    intro hw
    have htop : W₁ ∪ a • W₂ = Set.univ :=
      (FreeGroup.isCompl_startsWith_of_smul (0 : Fin 2)).sup_eq_top
    have hmem : w ∈ W₁ ∪ a • W₂ := htop ▸ Set.mem_univ w
    rcases hmem with h1 | h2
    · exact (hw h1).elim
    · simpa only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] using h2
  have hcompl_b (w : FreeGroup (Fin 2)) : w ∉ W₃ → b⁻¹ * w ∈ W₄ := by
    intro hw
    have htop : W₃ ∪ b • W₄ = Set.univ :=
      (FreeGroup.isCompl_startsWith_of_smul (1 : Fin 2)).sup_eq_top
    have hmem : w ∈ W₃ ∪ b • W₄ := htop ▸ Set.mem_univ w
    rcases hmem with h3 | h4
    · exact (hw h3).elim
    · simpa only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] using h4
  let f₀ (g : G) : G := if φ g ∈ W₁ then g else actG a⁻¹ g
  let f₁ (g : G) : G := if φ g ∈ W₃ then g else actG b⁻¹ g
  have hf₀_map (g : G) : φ (f₀ g) ∈ W₁ ∪ W₂ := by
    dsimp only [f₀]
    split_ifs with h1
    · exact Or.inl h1
    · rw [hφ_act]; exact Or.inr (hcompl_a _ h1)
  have hf₁_map (g : G) : φ (f₁ g) ∈ W₃ ∪ W₄ := by
    dsimp only [f₁]
    split_ifs with h3
    · exact Or.inl h3
    · rw [hφ_act]; exact Or.inr (hcompl_b _ h3)
  have hsplit_inj (γ : FreeGroup (Fin 2)) (A B : Set (FreeGroup (Fin 2)))
      (hdisj : Disjoint A B) (hcompl : ∀ w ∉ A, γ * w ∈ B) :
      Injective (fun g : G ↦ if φ g ∈ A then g else actG γ g) := fun g₁ g₂ heq ↦ by
    dsimp only at heq
    by_cases h1 : φ g₁ ∈ A <;> by_cases h2 : φ g₂ ∈ A
    · simpa only [h1, h2, ↓reduceIte] using heq
    · have hB : φ (actG γ g₂) ∈ B := by rw [hφ_act]; exact hcompl (φ g₂) h2
      have heq' : g₁ = actG γ g₂ := by simpa only [h1, h2, ↓reduceIte] using heq
      rw [← heq'] at hB
      exact (hdisj.notMem_of_mem_left h1 hB).elim
    · have hB : φ (actG γ g₁) ∈ B := by rw [hφ_act]; exact hcompl (φ g₁) h1
      have heq' : actG γ g₁ = g₂ := by simpa only [h1, h2, ↓reduceIte] using heq
      rw [heq'] at hB
      exact (hdisj.notMem_of_mem_left h2 hB).elim
    · exact hactG_inj γ (by simpa only [h1, h2, ↓reduceIte] using heq)
  have hf₀_inj : Injective f₀ :=
    hsplit_inj a⁻¹ W₁ W₂ (FreeGroup.startsWith.disjoint_iff_ne.mpr (by decide)) hcompl_a
  have hf₁_inj : Injective f₁ :=
    hsplit_inj b⁻¹ W₃ W₄ (FreeGroup.startsWith.disjoint_iff_ne.mpr (by decide)) hcompl_b
  have hdouble (F : Finset G) : 2 * F.card ≤ (F * T).card := by
    have hsub₀ : F.image f₀ ⊆ F * T := by
      intro y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
      dsimp only [f₀]
      split_ifs
      · exact Finset.mem_mul.mpr ⟨g, hg, 1, hT_one, mul_one g⟩
      · have hm := hstep a⁻¹ hCa (le_max_left _ _) g
        exact Finset.mul_subset_mul_right (Finset.singleton_subset_iff.mpr hg) hm
    have hsub₁ : F.image f₁ ⊆ F * T := by
      intro y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
      dsimp only [f₁]
      split_ifs
      · exact Finset.mem_mul.mpr ⟨g, hg, 1, hT_one, mul_one g⟩
      · have hm := hstep b⁻¹ hCb (le_max_right _ _) g
        exact Finset.mul_subset_mul_right (Finset.singleton_subset_iff.mpr hg) hm
    have hdisj : Disjoint (F.image f₀) (F.image f₁) := by
      rw [Finset.disjoint_left]
      intro y hy₀ hy₁
      obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hy₀
      obtain ⟨g₁, -, hfeq⟩ := Finset.mem_image.mp hy₁
      have hL := hf₀_map g₀
      have hR := hfeq ▸ hf₁_map g₁
      rcases hL with hL1 | hL2 <;> rcases hR with hR3 | hR4
      · exact (FreeGroup.startsWith.disjoint_iff_ne.mpr (by decide)).notMem_of_mem_left hL1 hR3
      · exact (FreeGroup.startsWith.disjoint_iff_ne.mpr (by decide)).notMem_of_mem_left hL1 hR4
      · exact (FreeGroup.startsWith.disjoint_iff_ne.mpr (by decide)).notMem_of_mem_left hL2 hR3
      · exact (FreeGroup.startsWith.disjoint_iff_ne.mpr (by decide)).notMem_of_mem_left hL2 hR4
    have hc : (F.image f₀).card + (F.image f₁).card ≤ (F * T).card :=
      (Finset.card_union_of_disjoint hdisj).symm.trans_le
        (Finset.card_le_card (Finset.union_subset hsub₀ hsub₁))
    rw [Finset.card_image_of_injective F hf₀_inj, Finset.card_image_of_injective F hf₁_inj,
      ← Nat.two_mul] at hc
    exact hc
  let K : Finset G := T⁻¹
  have hK_ne : K.Nonempty := ⟨1, Finset.mem_inv'.mpr (by simpa using hT_one)⟩
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast hK_ne.card_pos
  obtain ⟨E, hE_ne, hE⟩ :=
    (TauCeti.hasFoelnerSets_iff.mp hFoelner) K (1 / (K.card : ℝ)) (by positivity)
  have hcard_inv : (E⁻¹ * T).card = (K * E).card := by
    have himg : (E⁻¹ * T).image Inv.inv = K * E := by
      ext x
      simp only [K, Finset.mem_image, Finset.mem_mul, Finset.mem_inv']
      constructor
      · rintro ⟨y, ⟨e, he, t, ht, rfl⟩, rfl⟩
        exact ⟨t⁻¹, by simpa using ht, e⁻¹, by simpa using he, (mul_inv_rev e t).symm⟩
      · rintro ⟨t, ht, e, he, rfl⟩
        exact ⟨e⁻¹ * t⁻¹, ⟨e⁻¹, by simpa using he, t⁻¹, by simpa using ht, rfl⟩,
          by simp [mul_inv_rev]⟩
    rw [← himg, Finset.card_image_of_injective _ inv_injective]
  have hKE_lb : 2 * E.card ≤ (K * E).card := by
    simpa only [Finset.card_inv, hcard_inv] using hdouble E⁻¹
  have hKE_sub : K * E ⊆ E ∪ K.biUnion (fun g ↦ (g • E) \ E) := by
    intro y hy
    obtain ⟨g, hg, e, he, rfl⟩ := Finset.mem_mul.mp hy
    by_cases hyE : g * e ∈ E
    · exact Finset.mem_union_left _ hyE
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_smul_finset.mpr ⟨e, he, rfl⟩, hyE⟩
  have hKE_ub : (K * E).card ≤ E.card + ∑ g ∈ K, ((g • E) \ E).card := by
    calc (K * E).card
        ≤ (E ∪ K.biUnion (fun g ↦ (g • E) \ E)).card := Finset.card_le_card hKE_sub
      _ ≤ E.card + (K.biUnion (fun g ↦ (g • E) \ E)).card := Finset.card_union_le _ _
      _ ≤ E.card + ∑ g ∈ K, ((g • E) \ E).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_lt : (∑ g ∈ K, (((g • E) \ E).card : ℝ)) < (E.card : ℝ) := by
    have hlt_each : ∀ g ∈ K,
        (((g • E) \ E).card : ℝ) < (1 / (K.card : ℝ)) * (E.card : ℝ) := fun g hg ↦ by
      have hg' := hE g hg
      have hsd : (((g • E) ∆ E).card : ℝ) = 2 * ((g • E) \ E).card := by
        exact_mod_cast card_smul_symmDiff g E
      have hpos : (0 : ℝ) ≤ (((g • E) \ E).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hsum := Finset.sum_lt_sum_of_nonempty hK_ne hlt_each
    simpa only [Finset.sum_const, nsmul_eq_mul, one_div, ← mul_assoc,
      mul_inv_cancel₀ hK_pos.ne', one_mul] using hsum
  have hboth :
      (2 : ℝ) * (E.card : ℝ) ≤ (E.card : ℝ) + ∑ g ∈ K, (((g • E) \ E).card : ℝ) := by
    exact_mod_cast hKE_lb.trans hKE_ub
  linarith

/-- **Converse of Whyte's criterion (Følner sets)**: if a group $G$ generated by a finite subset
$S$ admits a translation-like action of `FreeGroup (Fin 2)` on its word-metric space
`Group.WithWordDist (S : Set G)`, then $G$ cannot admit Følner sets
(`¬ TauCeti.HasFoelnerSets G`). -/
theorem not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup
    {G : Type*} [Group G] (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hact : @HasTranslationLikeAction (FreeGroup (Fin 2)) (WithWordDist (S : Set G)) _
      (metricSpaceWithWordDist hS)) :
    ¬ TauCeti.HasFoelnerSets G :=
  not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup_aux (S : Set G) S.finite_toSet hS hact

/-- **Converse of Whyte's criterion (discrete amenability)**: if a discrete group $G$ generated by
a finite subset $S$ admits a translation-like action of `FreeGroup (Fin 2)` on its word-metric
space `Group.WithWordDist (S : Set G)`, then $G$ is not amenable (`¬ TauCeti.Amenable G`). -/
theorem not_amenable_of_hasTranslationLikeAction_freeGroup
    {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hact : @HasTranslationLikeAction (FreeGroup (Fin 2)) (WithWordDist (S : Set G)) _
      (metricSpaceWithWordDist hS)) :
    ¬ TauCeti.Amenable G := by
  rw [TauCeti.amenable_iff_hasFoelnerSets]
  exact not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup S hS hact

/-- The singleton `{Multiplicative.ofAdd (1 : ℤ)}` generates `Multiplicative ℤ`. -/
theorem closure_singleton_multiplicative_int :
    Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ Subgroup.mem_closure_singleton.mpr
    ⟨g.toAdd, by rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

/-- **Sharpness counterexample on $\mathbb{Z}$**: `FreeGroup (Fin 2)` admits no translation-like
action on `Multiplicative ℤ` equipped with its standard word metric over
`{Multiplicative.ofAdd (1 : ℤ)}`. -/
theorem not_hasTranslationLikeAction_freeGroup_multiplicative_int :
    ¬ @HasTranslationLikeAction (FreeGroup (Fin 2))
      (WithWordDist ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))) _
      (metricSpaceWithWordDist closure_singleton_multiplicative_int) := fun hact ↦
  not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup_aux
    ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
    (Set.finite_singleton _) closure_singleton_multiplicative_int hact
    (TauCeti.HasFoelnerSets.of_commGroup (Multiplicative ℤ))

end Converse

/-! ### 4. Right-Følner Doubling Lemma -/

section Doubling

/-- **Right-Følner doubling lemma**: if a group $G$ fails to admit Følner sets, then there exists
a finite subset $T_0 \subseteq G$ doubling every nonempty finite subset $F \subseteq G$ on the
right, $2 \lvert F \rvert < \lvert F \cdot T_0 \rvert$. -/
theorem exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets
    {G : Type*} [Group G] [DecidableEq G] (hna : ¬ TauCeti.HasFoelnerSets G) :
    ∃ T₀ : Finset G, ∀ F : Finset G, F.Nonempty → 2 * F.card < (F * T₀).card := by
  rw [TauCeti.hasFoelnerSets_iff] at hna
  push Not at hna
  obtain ⟨K, ε, hε, hK⟩ := hna
  let K₁ : Finset G := insert 1 (K ∪ K⁻¹)
  have hstep : ∀ E : Finset G, (1 + ε / 2) * (E.card : ℝ) ≤ ((K₁ * E).card : ℝ) := by
    intro E
    rcases E.eq_empty_or_nonempty with rfl | hE
    · simp
    · obtain ⟨g, hgK, hgE⟩ := hK E hE
      have hgK₁ : g ∈ K₁ := Finset.mem_insert_of_mem (Finset.mem_union_left _ hgK)
      have h1K₁ : (1 : G) ∈ K₁ := Finset.mem_insert_self 1 _
      have hsub : (g • E) ∪ E ⊆ K₁ * E := Finset.union_subset
        (fun y hy ↦ let ⟨e, he, hye⟩ := Finset.mem_smul_finset.mp hy;
          Finset.mem_mul.mpr ⟨g, hgK₁, e, he, hye⟩)
        (fun y hy ↦ Finset.mem_mul.mpr ⟨1, h1K₁, y, hy, one_mul y⟩)
      have hcard : (((g • E) \ E).card : ℝ) + (E.card : ℝ) ≤ ((K₁ * E).card : ℝ) := by
        exact_mod_cast (Finset.card_sdiff_add_card _ _).trans_le (Finset.card_le_card hsub)
      have hsd : (((g • E) ∆ E).card : ℝ) = 2 * ((g • E) \ E).card := by
        exact_mod_cast card_smul_symmDiff g E
      rw [hsd] at hgE
      linarith
  have hpow : ∀ m : ℕ, ∀ E : Finset G,
      (1 + ε / 2) ^ m * (E.card : ℝ) ≤ ((K₁ ^ m * E).card : ℝ) := by
    intro m
    induction m with
    | zero => intro E; simp
    | succ m ih =>
      intro E
      rw [pow_succ', mul_assoc]
      calc (1 + ε / 2) * ((1 + ε / 2) ^ m * (E.card : ℝ))
          ≤ (1 + ε / 2) * ((K₁ ^ m * E).card : ℝ) :=
            mul_le_mul_of_nonneg_left (ih E) (by linarith)
        _ ≤ ((K₁ * (K₁ ^ m * E)).card : ℝ) := hstep _
        _ = ((K₁ ^ (m + 1) * E).card : ℝ) := by rw [← mul_assoc, ← pow_succ']
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) (show (1 : ℝ) < 1 + ε / 2 by linarith)
  refine ⟨(K₁ ^ m)⁻¹, fun F hF ↦ ?_⟩
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF.card_pos
  have hlt_real : 2 * (F.card : ℝ) < (1 + ε / 2) ^ m * (F.card : ℝ) :=
    mul_lt_mul_of_pos_right hm hF_pos
  have hcard_inv : (K₁ ^ m * F⁻¹).card = (F * (K₁ ^ m)⁻¹).card := by
    have himg : (K₁ ^ m * F⁻¹).image Inv.inv = F * (K₁ ^ m)⁻¹ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_mul, Finset.mem_inv']
      constructor
      · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨b⁻¹, by simpa using hb, a⁻¹, by simpa using ha, (mul_inv_rev a b).symm⟩
      · rintro ⟨f, hf, k, hk, rfl⟩
        exact ⟨k⁻¹ * f⁻¹, ⟨k⁻¹, by simpa using hk, f⁻¹, by simpa using hf, rfl⟩,
          by simp [mul_inv_rev]⟩
    rw [← himg, Finset.card_image_of_injective _ inv_injective]
  have hle_real : (1 + ε / 2) ^ m * (F.card : ℝ) ≤ ((F * (K₁ ^ m)⁻¹).card : ℝ) := by
    simpa only [Finset.card_inv, hcard_inv] using hpow m F⁻¹
  exact_mod_cast hlt_real.trans_le hle_real

/-- **Right-Følner doubling lemma (topological amenability form)**: every non-amenable topological
group $G$ admits a finite subset $T_0 \subseteq G$ doubling every nonempty finite subset
$F \subseteq G$ on the right, $2 \lvert F \rvert < \lvert F \cdot T_0 \rvert$. -/
theorem exists_finset_two_mul_lt_card_mul_of_not_amenable
    {G : Type*} [Group G] [DecidableEq G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hna : ¬ TauCeti.Amenable G) :
    ∃ T₀ : Finset G, ∀ F : Finset G, F.Nonempty → 2 * F.card < (F * T₀).card :=
  exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets
    (mt TauCeti.Amenable.of_hasFoelnerSets hna)

end Doubling

/-! ### 5. Whyte's Theorem and Characterization Corollaries -/

section WhyteTheorem

universe u

/-- **Whyte's Translation-Like Action Theorem** (K. Whyte, *Amenability, bi-Lipschitz
equivalence, and the von Neumann conjecture*, Duke Math. J. 99 (1999), no. 1, 93–112,
Theorem 6.1; T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*,
Springer Monographs in Mathematics, 2010, Theorem 4.9.2): every non-amenable group $G$
generated by a finite subset $S \subseteq G$ admits a translation-like action of the rank-two
free group `FreeGroup (Fin 2)` on its word-metric space `(Group.WithWordDist (S : Set G))`. -/
theorem whyte_not_hasFoelnerSets_hasTranslationLike_freeGroup
    {G : Type u} [Group G] (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hna : ¬ TauCeti.HasFoelnerSets G) :
    @HasTranslationLikeAction (FreeGroup (Fin 2)) (WithWordDist (S : Set G)) _
      (metricSpaceWithWordDist hS) := by
  classical
  let _ : MetricSpace (WithWordDist (S : Set G)) := metricSpaceWithWordDist hS
  obtain ⟨T₀, hT₀⟩ := exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets hna
  let T : Finset G := insert 1 (T₀ * T₀)
  have htriple : ∀ F : Finset G, 3 * F.card ≤ (F * T).card := by
    intro F
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    · have h1 : 2 * F.card < (F * T₀).card := hT₀ F hF
      have hFT₀_ne : (F * T₀).Nonempty := Finset.card_pos.mp (by omega)
      have h2 : 2 * (F * T₀).card < (F * T₀ * T₀).card := hT₀ (F * T₀) hFT₀_ne
      have hsub : F * T₀ * T₀ ⊆ F * T := by
        rw [mul_assoc]
        exact Finset.mul_subset_mul_left (Finset.subset_insert 1 (T₀ * T₀))
      have hle : (F * T₀ * T₀).card ≤ (F * T).card := Finset.card_le_card hsub
      omega
  let t : G × Fin 3 → Finset G := fun z ↦ T.image (z.1 * ·)
  have hHall : ∀ A : Finset (G × Fin 3), A.card ≤ (A.biUnion t).card := by
    intro A
    let F : Finset G := A.image Prod.fst
    have hA_sub : A ⊆ F ×ˢ (Finset.univ : Finset (Fin 3)) := by
      intro z hz
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_univ z.2⟩
    have hA_le : A.card ≤ 3 * F.card := by
      calc A.card
          ≤ (F ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_le_card hA_sub
        _ = F.card * 3 := by simp [Finset.card_product]
        _ = 3 * F.card := Nat.mul_comm _ _
    have hFT_sub : F * T ⊆ A.biUnion t := by
      intro y hy
      obtain ⟨x, hxF, g, hgT, rfl⟩ := Finset.mem_mul.mp hy
      obtain ⟨z, hzA, rfl⟩ := Finset.mem_image.mp hxF
      exact Finset.mem_biUnion.mpr ⟨z, hzA, Finset.mem_image.mpr ⟨g, hgT, rfl⟩⟩
    exact hA_le.trans ((htriple F).trans (Finset.card_le_card hFT_sub))
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  obtain ⟨β, hβ⟩ := PaperLib.Group.exists_equiv_fin_of_injective φ hφ_inj
  let eW : WithWordDist (S : Set G) ≃ G :=
    ⟨WithWordDist.toGroup, WithWordDist.ofGroup,
      WithWordDist.ofGroup_toGroup, WithWordDist.toGroup_ofGroup⟩
  let βW : WithWordDist (S : Set G) × Fin 3 ≃ WithWordDist (S : Set G) :=
    (eW.prodCongr (Equiv.refl (Fin 3))).trans (β.trans eW.symm)
  let R : ℝ := (T.sup (wordLength (S : Set G)) : ℕ)
  have hR : ∀ x : WithWordDist (S : Set G), ∀ i : Fin 3, dist x (βW (x, i)) ≤ R := by
    intro x i
    change wordDist (S : Set G) x.toGroup (β (x.toGroup, i)) ≤ R
    rcases hβ x.toGroup i with hφeq | hid
    · rw [hφeq, wordDist_def]
      obtain ⟨g, hgT, hg_eq⟩ := Finset.mem_image.mp (hφ_mem (x.toGroup, i))
      have hinv : x.toGroup⁻¹ * φ (x.toGroup, i) = g := by
        rw [← hg_eq, inv_mul_cancel_left]
      rw [hinv]
      exact Nat.cast_le.mpr (Finset.le_sup (f := wordLength (S : Set G)) hgT)
    · rw [hid, wordDist_self]
      exact Nat.cast_nonneg _
  obtain ⟨instAct, hfree, hdisp⟩ :=
    PaperLib.Group.exists_free_bounded_freeGroup_action_of_equiv_fin3 βW hR
  exact ⟨instAct, ⟨hfree, fun γ ↦ ⟨2 * max R 0 * (FreeGroup.norm γ : ℝ), hdisp γ⟩⟩⟩

/-- **Whyte's criterion (Følner-set characterization)**: a group $G$ generated by a finite subset
$S \subseteq G$ fails to admit Følner sets if and only if `FreeGroup (Fin 2)` admits a
translation-like action on `(Group.WithWordDist (S : Set G))`. -/
theorem not_hasFoelnerSets_iff_hasTranslationLike_freeGroup
    {G : Type*} [Group G] (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ¬ TauCeti.HasFoelnerSets G ↔
      @HasTranslationLikeAction (FreeGroup (Fin 2)) (WithWordDist (S : Set G)) _
        (metricSpaceWithWordDist hS) :=
  ⟨whyte_not_hasFoelnerSets_hasTranslationLike_freeGroup S hS,
    not_hasFoelnerSets_of_hasTranslationLikeAction_freeGroup S hS⟩

/-- **Whyte's criterion (discrete amenability characterization)**: a discrete group $G$ generated
by a finite subset $S \subseteq G$ is non-amenable if and only if `FreeGroup (Fin 2)` admits a
translation-like action on `(Group.WithWordDist (S : Set G))`. -/
theorem not_amenable_iff_hasTranslationLike_freeGroup
    {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ¬ TauCeti.Amenable G ↔
      @HasTranslationLikeAction (FreeGroup (Fin 2)) (WithWordDist (S : Set G)) _
        (metricSpaceWithWordDist hS) := by
  rw [TauCeti.amenable_iff_hasFoelnerSets]
  exact not_hasFoelnerSets_iff_hasTranslationLike_freeGroup S hS

end WhyteTheorem

end Group
