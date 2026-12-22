module

public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveMem
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.Subgroup.Center

import PaperLib.Computability.EffectiveAlgebra.Basic
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE
import TauCeti.GroupTheory.HNNExtension.Basic
import TauCeti.GroupTheory.HNNExtension.Centralizer
import TauCeti.GroupTheory.HNNExtension.DehnTwist
import TauCeti.GroupTheory.HNNExtension.Double
import TauCeti.GroupTheory.HNNExtension.FreeFactor
import TauCeti.GroupTheory.HNNExtension.Map
import TauCeti.GroupTheory.HNNExtension.Torsion

/-!
# Effective HNN Extensions: Finite Presentability, Britton Reduction, and Center Preservation

This module establishes finite presentability, effective Britton reduction over arbitrary
`[Primcodable α]` generating alphabets, center preservation, and reflexive HNN conjugate-coset
membership decidability for HNN extensions `HNNExtension G A B e`:

1. **Finite presentability** (`ClaphamEmbedding.isFinitelyPresented_hnnExtension`): if `G` is
   finitely presented and `A ≤ G` is finitely generated, then `HNNExtension G A B e` is finitely
   presented.
2. **Effective Britton reduction** (`ClaphamEmbedding.exists_computable_hnnReduce`): for any
   `[Primcodable α]` alphabet and `φG : FreeGroup α →* G`, given computable membership tests for
   `A, B ≤ G` and computable word lifts for `e` and `e.symm`, there is a total computable function
   reducing every word in `FreeGroup (Option α)` to an equivalent pinch-free formal HNN word
   `FreeGroup α × List (Bool × FreeGroup α)`. Corollaries yield decidable base-group membership
   and solvable word problem for `HNNExtension G A B e`.
3. **Center preservation** (`ClaphamEmbedding.center_hnnExtension_eq_map_of`): if `e` fixes
   `Subgroup.center G ≤ A` pointwise and some `g ∈ G` has no conjugate in `A ∪ B`, then
   `Subgroup.center (HNNExtension G A B e) = (Subgroup.center G).map HNNExtension.of`.
4. **Reflexive HNN conjugate-coset membership**
   (`ClaphamEmbedding.hasDecidableMem_mul_conj_inv_t`,
   `ClaphamEmbedding.hasDecidableMem_mul_conj_t`): in `HNNExtension K L L (MulEquiv.refl L)` with
   `L` finitely generated and decidable, if `S ≤ G ≤ K` and `G`, `G * L`, and `S * (G ⊓ L)` have
   decidable membership in `K`, then `S * (t⁻¹ * G * t)` and `S * (t * G * t⁻¹)` have decidable
   membership in the HNN extension.
-/

public section

open scoped Pointwise

namespace PaperLib.ClaphamEmbedding

/-! ### 1. Canonical Free-Group Surjection and Formal HNN Words -/

section FormalWords

variable {α : Type*} {G : Type*} [Group G] (φG : FreeGroup α →* G)
  {A B : Subgroup G} (e : A ≃* B)

/-- Canonical homomorphism from `FreeGroup (Option α)` to `HNNExtension G A B e`, sending
`none` to the stable letter `HNNExtension.t` and `some a` to `HNNExtension.of (φG (of a))`. -/
def hnnWordHom : FreeGroup (Option α) →* HNNExtension G A B e :=
  FreeGroup.lift fun o ↦ match o with
    | none => HNNExtension.t
    | some a => HNNExtension.of (φG (FreeGroup.of a))

/-- Definitional unfolding of `ClaphamEmbedding.hnnWordHom`. -/
theorem hnnWordHom_def :
    hnnWordHom φG e = FreeGroup.lift fun o ↦ match o with
      | none => HNNExtension.t
      | some a => HNNExtension.of (φG (FreeGroup.of a)) :=
  (rfl)

/-- `hnnWordHom` sends `FreeGroup.of none` to the stable letter `HNNExtension.t`. -/
@[simp]
theorem hnnWordHom_of_none : hnnWordHom φG e (FreeGroup.of none) = HNNExtension.t := by
  simp [hnnWordHom_def]

/-- `hnnWordHom` sends `FreeGroup.of (some a)` into the base group via `φG`. -/
@[simp]
theorem hnnWordHom_of_some (a : α) :
    hnnWordHom φG e (FreeGroup.of (some a)) = HNNExtension.of (φG (FreeGroup.of a)) := by
  simp [hnnWordHom_def]

/-- `hnnWordHom` restricts along `FreeGroup.map Option.some` to `HNNExtension.of.comp φG`. -/
@[simp]
theorem hnnWordHom_map_some (w : FreeGroup α) :
    hnnWordHom φG e (FreeGroup.map Option.some w) = HNNExtension.of (φG w) := by
  have h : (hnnWordHom φG e).comp (FreeGroup.map Option.some) = HNNExtension.of.comp φG := by
    ext a; simp [hnnWordHom_def]
  exact DFunLike.congr_fun h w

/-- If `φG : FreeGroup α →* G` is surjective, then `hnnWordHom φG e` is surjective onto
`HNNExtension G A B e`. -/
theorem hnnWordHom_surjective (hφG : Function.Surjective φG) :
    Function.Surjective (hnnWordHom φG e) := by
  intro x
  induction x using HNNExtension.induction_on with
  | of g =>
    obtain ⟨w, rfl⟩ := hφG g
    exact ⟨FreeGroup.map Option.some w, hnnWordHom_map_some φG e w⟩
  | t => exact ⟨FreeGroup.of none, hnnWordHom_of_none φG e⟩
  | mul x y ihx ihy =>
    obtain ⟨wx, rfl⟩ := ihx; obtain ⟨wy, rfl⟩ := ihy
    exact ⟨wx * wy, map_mul _ _ _⟩
  | inv x ihx =>
    obtain ⟨wx, rfl⟩ := ihx; exact ⟨wx⁻¹, map_inv _ _⟩

/-- Evaluation of a formal HNN word `(g₀, [(b₁, g₁), ..., (bₖ, gₖ)])` in `HNNExtension G A B e`,
where `true` stands for `t` and `false` stands for `t⁻¹`. -/
def hnnWordEval (w : FreeGroup α × List (Bool × FreeGroup α)) : HNNExtension G A B e :=
  HNNExtension.of (φG w.1) *
    (w.2.map fun p ↦
      (if p.1 then HNNExtension.t else HNNExtension.t⁻¹) * HNNExtension.of (φG p.2)).prod

/-- Definitional unfolding of `ClaphamEmbedding.hnnWordEval`. -/
theorem hnnWordEval_def :
    hnnWordEval φG e = fun w ↦
      HNNExtension.of (φG w.1) *
        (w.2.map fun p ↦
          (if p.1 then HNNExtension.t else HNNExtension.t⁻¹) * HNNExtension.of (φG p.2)).prod :=
  (rfl)

/-- Evaluation of a syllable-free formal HNN word `(g₀, [])`. -/
@[simp]
theorem hnnWordEval_nil (g₀ : FreeGroup α) :
    hnnWordEval φG e (g₀, []) = HNNExtension.of (φG g₀) := by
  simp [hnnWordEval_def]

/-- Evaluation of a formal HNN word with a leading stable-letter syllable. -/
@[simp]
theorem hnnWordEval_cons (g₀ : FreeGroup α) (b : Bool) (g : FreeGroup α)
    (l : List (Bool × FreeGroup α)) :
    hnnWordEval φG e (g₀, (b, g) :: l) =
      HNNExtension.of (φG g₀) * (if b then HNNExtension.t else HNNExtension.t⁻¹) *
        hnnWordEval φG e (g, l) := by
  simp [hnnWordEval_def, mul_assoc]

/-- Pinch-freeness of the stable-letter syllable list of a formal HNN word: no adjacent pair
`(true, g)` followed by `(false, _)` has `φG g ∈ A`, and no adjacent pair `(false, g)` followed
by `(true, _)` has `φG g ∈ B`. -/
def IsHNNPinchFree (A B : Subgroup G) (l : List (Bool × FreeGroup α)) : Prop :=
  l.IsChain fun p q ↦
    (p.1 = true → q.1 = false → φG p.2 ∉ A) ∧
    (p.1 = false → q.1 = true → φG p.2 ∉ B)

/-- Definitional unfolding of `ClaphamEmbedding.IsHNNPinchFree`. -/
theorem isHNNPinchFree_def (A B : Subgroup G) :
    IsHNNPinchFree φG A B = fun l ↦
      l.IsChain fun p q ↦
        (p.1 = true → q.1 = false → φG p.2 ∉ A) ∧
        (p.1 = false → q.1 = true → φG p.2 ∉ B) :=
  (rfl)

/-- The empty syllable list is pinch-free. -/
@[simp]
theorem isHNNPinchFree_nil (A B : Subgroup G) : IsHNNPinchFree φG A B [] := by
  simp [isHNNPinchFree_def]

/-- Any single-syllable list is pinch-free. -/
@[simp]
theorem isHNNPinchFree_singleton (A B : Subgroup G) (p : Bool × FreeGroup α) :
    IsHNNPinchFree φG A B [p] := by
  simp [isHNNPinchFree_def]

/-- Inductive characterization of pinch-freeness for a list of length at least `2`. -/
theorem isHNNPinchFree_cons_cons {A B : Subgroup G} {p q : Bool × FreeGroup α}
    {l : List (Bool × FreeGroup α)} :
    IsHNNPinchFree φG A B (p :: q :: l) ↔
      ((p.1 = true → q.1 = false → φG p.2 ∉ A) ∧
        (p.1 = false → q.1 = true → φG p.2 ∉ B)) ∧
      IsHNNPinchFree φG A B (q :: l) := by
  simp [isHNNPinchFree_def]

private def boolToUnit (b : Bool) : ℤˣ := if b then 1 else -1

private lemma boolToUnit_injective : Function.Injective boolToUnit := by
  intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all [boolToUnit]

private lemma t_zpow_boolToUnit (b : Bool) :
    (HNNExtension.t : HNNExtension G A B e) ^ (boolToUnit b : ℤ) =
      if b then HNNExtension.t else HNNExtension.t⁻¹ := by
  cases b <;> simp [boolToUnit]

private def toReducedWord (w : FreeGroup α × List (Bool × FreeGroup α))
    (hw : IsHNNPinchFree φG A B w.2) :
    HNNExtension.NormalWord.ReducedWord G A B where
  head := φG w.1
  toList := w.2.map fun p ↦ (boolToUnit p.1, φG p.2)
  chain := by
    rw [isHNNPinchFree_def] at hw
    rw [List.isChain_map]
    refine hw.imp fun p q hpq hmem ↦ ?_
    cases hb₁ : p.1 <;> cases hb₂ : q.1
    · rfl
    · simp only [hb₁, boolToUnit, Bool.false_eq_true, ↓reduceIte,
        HNNExtension.toSubgroup_neg_one] at hmem
      exact (hpq.2 hb₁ hb₂ hmem).elim
    · simp only [hb₁, boolToUnit, ↓reduceIte, HNNExtension.toSubgroup_one] at hmem
      exact (hpq.1 hb₁ hb₂ hmem).elim
    · rfl

private lemma toReducedWord_prod (w : FreeGroup α × List (Bool × FreeGroup α))
    (hw : IsHNNPinchFree φG A B w.2) :
    (toReducedWord φG w hw).prod e = hnnWordEval φG e w := by
  simp only [HNNExtension.NormalWord.ReducedWord.prod, toReducedWord, hnnWordEval_def,
    List.map_map]
  congr 2
  exact List.map_congr_left fun p _ ↦ by simp [Function.comp_apply, t_zpow_boolToUnit]

/-- **Britton's Lemma for formal HNN words (uniqueness of signs and head coset)**: two pinch-free
formal HNN words evaluating to the same element of `HNNExtension G A B e` have identical sign
sequences, and when nonempty their heads lie in the same left coset of `B` (if the first sign is
`true`) or `A` (if the first sign is `false`). -/
theorem hnnWordEval_map_fst_eq_of_eq {w₁ w₂ : FreeGroup α × List (Bool × FreeGroup α)}
    (hw₁ : IsHNNPinchFree φG A B w₁.2) (hw₂ : IsHNNPinchFree φG A B w₂.2)
    (heq : hnnWordEval φG e w₁ = hnnWordEval φG e w₂) :
    w₁.2.map Prod.fst = w₂.2.map Prod.fst ∧
      ∀ b ∈ w₁.2.head?.map Prod.fst, (φG w₁.1)⁻¹ * φG w₂.1 ∈ if b then B else A := by
  have hprod : (toReducedWord φG w₁ hw₁).prod e = (toReducedWord φG w₂ hw₂).prod e := by
    rw [toReducedWord_prod, toReducedWord_prod, heq]
  obtain ⟨hfst, hhead⟩ := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq e hprod
  simp only [toReducedWord, List.map_map] at hfst hhead
  have hmap : (w₁.2.map Prod.fst).map boolToUnit = (w₂.2.map Prod.fst).map boolToUnit := by
    simpa [List.map_map, Function.comp_def] using hfst
  refine ⟨List.map_injective_iff.mpr boolToUnit_injective hmap, fun b hb ↦ ?_⟩
  have hmem : boolToUnit b ∈
      ((w₁.2.map fun p ↦ (boolToUnit p.1, φG p.2)).head?.map Prod.fst) := by
    rw [List.head?_map, Option.map_map]
    rw [Option.mem_def] at hb ⊢
    rcases hhd : w₁.2.head? with _ | p
    · simp [hhd] at hb
    · simp only [hhd, Option.map_some, Option.some.injEq] at hb; simp [hb]
  have hcos := hhead (boolToUnit b) hmem
  cases b <;> simpa [boolToUnit] using hcos

/-- **Britton's Lemma for formal HNN words**: if a formal HNN word `(g₀, l)` is pinch-free and
`l ≠ []`, then its evaluation does not lie in the base group `HNNExtension.of.range`. -/
theorem hnnWordEval_not_mem_of_range_of_isHNNPinchFree
    {w : FreeGroup α × List (Bool × FreeGroup α)}
    (hw : IsHNNPinchFree φG A B w.2) (hne : w.2 ≠ []) :
    hnnWordEval φG e w ∉ HNNExtension.of.range := by
  intro hmem
  rw [← toReducedWord_prod φG e w hw] at hmem
  have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range e (toReducedWord φG w hw) hmem
  simp only [toReducedWord, List.map_eq_nil_iff] at hnil
  exact hne hnil

/-- Corollary of Britton's Lemma: a nonempty pinch-free formal HNN word never evaluates to `1`. -/
theorem hnnWordEval_ne_one_of_isHNNPinchFree
    {w : FreeGroup α × List (Bool × FreeGroup α)}
    (hw : IsHNNPinchFree φG A B w.2) (hne : w.2 ≠ []) :
    hnnWordEval φG e w ≠ 1 := fun h1 ↦
  hnnWordEval_not_mem_of_range_of_isHNNPinchFree φG e hw hne
    (h1 ▸ (HNNExtension.of.range).one_mem)

end FormalWords

/-! ### 2. Finite Presentability of HNN Extensions -/

section FinitePresentation

/-- If `G` is finitely presented and `A ≤ G` is finitely generated, then any HNN extension
`HNNExtension G A B e` is finitely presented. -/
theorem isFinitelyPresented_hnnExtension {G : Type*} [Group G] [hG : Group.IsFinitelyPresented G]
    (A B : Subgroup G) (e : A ≃* B) [hA : Group.FG A] :
    Group.IsFinitelyPresented (HNNExtension G A B e) := by
  obtain ⟨n, φG, hφG, R, hRfin, hR⟩ := hG.out
  obtain ⟨S, hScl, hSfin⟩ := Group.fg_iff.mp hA
  choose u hu using fun a : S ↦ hφG (a.val : G)
  choose v hv using fun a : S ↦ hφG (e a.val : G)
  let Φ : FreeGroup (Option (Fin n)) →* HNNExtension G A B e := hnnWordHom φG e
  let ι : FreeGroup (Fin n) →* FreeGroup (Option (Fin n)) := FreeGroup.map Option.some
  let t₀ : FreeGroup (Option (Fin n)) := FreeGroup.of none
  let R₁ : Set (FreeGroup (Option (Fin n))) := ι '' R
  let R₂ : Set (FreeGroup (Option (Fin n))) :=
    Set.range fun a : S ↦ t₀ * ι (u a) * t₀⁻¹ * (ι (v a))⁻¹
  have : Finite S := hSfin.to_subtype
  refine Group.IsFinitelyPresented.of_surjective Φ (hnnWordHom_surjective φG e hφG)
    ⟨R₁ ∪ R₂, (hRfin.image ι).union (Set.finite_range _), ?_⟩
  set K := Subgroup.normalClosure (R₁ ∪ R₂)
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro w (⟨r, hr, rfl⟩ | ⟨a, rfl⟩)
    · change Φ (ι r) = 1
      have hrk : φG r = 1 := MonoidHom.mem_ker.mp (hR ▸ Subgroup.subset_normalClosure hr)
      simp [Φ, ι, hrk]
    · change Φ (t₀ * ι (u a) * t₀⁻¹ * (ι (v a))⁻¹) = 1
      simp only [Φ, ι, t₀, map_mul, map_inv, hnnWordHom_of_none, hnnWordHom_map_some, hu, hv]
      rw [← HNNExtension.equiv_eq_conj (φ := e) a.val, mul_inv_cancel]
  · intro w hw
    let Q := FreeGroup (Option (Fin n)) ⧸ K
    let π : FreeGroup (Option (Fin n)) →* Q := QuotientGroup.mk' K
    have hkerR : φG.ker ≤ (π.comp ι).ker := by
      rw [← hR]
      refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
      exact (QuotientGroup.eq_one_iff (ι r)).mpr (Subgroup.subset_normalClosure (Or.inl ⟨r, hr,
        rfl⟩))
    let fG : G →* Q :=
      (QuotientGroup.lift φG.ker (π.comp ι) hkerR).comp
        (QuotientGroup.quotientKerEquivOfSurjective φG hφG).symm.toMonoidHom
    have hfG_comp : fG.comp φG = π.comp ι := by
      ext i
      have hq : (QuotientGroup.quotientKerEquivOfSurjective φG hφG).symm (φG (FreeGroup.of i)) =
          QuotientGroup.mk (FreeGroup.of i) :=
        (QuotientGroup.quotientKerEquivOfSurjective φG hφG).injective
          (by rw [MulEquiv.apply_symm_apply]; rfl)
      change QuotientGroup.lift φG.ker (π.comp ι) hkerR
          ((QuotientGroup.quotientKerEquivOfSurjective φG hφG).symm (φG (FreeGroup.of i))) =
        π (ι (FreeGroup.of i))
      rw [hq]; rfl
    have hrel : ∀ a : A, π t₀ * fG (a : G) = fG (e a : G) * π t₀ := by
      let H' : Subgroup A :=
        { carrier := {a : A | π t₀ * fG (a : G) = fG (e a : G) * π t₀}
          one_mem' := by simp
          mul_mem' := fun {a₁ a₂} h₁ h₂ ↦ by
            change π t₀ * fG ((a₁ * a₂ : A) : G) = fG ((e (a₁ * a₂) : B) : G) * π t₀
            simp only [Subgroup.coe_mul, map_mul]
            rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
          inv_mem' := fun {a} ha ↦ by
            change π t₀ * fG ((a⁻¹ : A) : G) = fG ((e a⁻¹ : B) : G) * π t₀
            simp only [Subgroup.coe_inv, map_inv]
            calc π t₀ * (fG (a : G))⁻¹
                = (fG (e a : G))⁻¹ * ((fG (e a : G) * π t₀) * (fG (a : G))⁻¹) := by
                  simp [mul_assoc]
              _ = (fG (e a : G))⁻¹ * ((π t₀ * fG (a : G)) * (fG (a : G))⁻¹) := by rw [← ha]
              _ = (fG (e a : G))⁻¹ * π t₀ := by simp [mul_assoc] }
      have hHtop : H' = ⊤ := by
        rw [eq_top_iff, ← hScl, Subgroup.closure_le]
        intro a ha
        let a' : S := ⟨a, ha⟩
        have hπ1 : π (t₀ * ι (u a') * t₀⁻¹ * (ι (v a'))⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr ⟨a', rfl⟩))
        have hu' : π (ι (u a')) = fG (a : G) :=
          hu a' ▸ (DFunLike.congr_fun hfG_comp (u a')).symm
        have hv' : π (ι (v a')) = fG (e a : G) :=
          hv a' ▸ (DFunLike.congr_fun hfG_comp (v a')).symm
        simp only [map_mul, map_inv, hu', hv', mul_inv_eq_one] at hπ1
        exact eq_mul_of_mul_inv_eq hπ1
      intro a; exact show a ∈ H' from hHtop ▸ Subgroup.mem_top a
    let ψ : HNNExtension G A B e →* Q := HNNExtension.lift fG (π t₀) hrel
    have hψΦ : ψ.comp Φ = π := by
      ext x; cases x with
      | none => simp [ψ, Φ, t₀]
      | some i =>
        simp only [MonoidHom.comp_apply, Φ, hnnWordHom_of_some, ψ, HNNExtension.lift_of]
        exact DFunLike.congr_fun hfG_comp (FreeGroup.of i)
    have hπw : π w = 1 := by
      rw [← hψΦ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]
    exact (QuotientGroup.eq_one_iff w).mp hπw

end FinitePresentation

/-! ### 3. General `[Primcodable α]` Computable Britton Reduction -/

section ComputableBritton

private abbrev HNNWord (α : Type*) := FreeGroup α × List (Bool × FreeGroup α)

private lemma computable_list_casesOn {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α × β × List β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a ↦ match f a with | [] => g a | b :: l => h (a, b, l) := by
  have hhead : Computable fun a ↦ (f a).head? := Primrec.list_head?.to_comp.comp hf
  have htail : Computable fun a ↦ (f a).tail := Primrec.list_tail.to_comp.comp hf
  have hstep : Computable₂ fun (a : α) (b : β) ↦ h (a, b, (f a).tail) :=
    hh.comp (Computable.fst.pair (Computable.snd.pair (htail.comp Computable.fst)))
  exact (Computable.option_casesOn hhead hg hstep).of_eq fun a ↦ by cases f a <;> rfl

private lemma computable_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a && g a :=
  (Computable.cond hf hg (Computable.const false)).of_eq fun a ↦ by cases f a <;> rfl

private lemma computable_bool_not {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : Computable fun a ↦ !(f a) :=
  (Computable.cond hf (Computable.const false) (Computable.const true)).of_eq fun a ↦ by
    cases f a <;> rfl

private def hnnPushT {α : Type*} (bA bB : FreeGroup α → Bool)
    (fA fB : FreeGroup α → FreeGroup α) (q : HNNWord α × Bool) : HNNWord α :=
  match q.1.2 with
  | [] => (1, [(q.2, q.1.1)])
  | hd :: rest =>
    cond (q.2 && !hd.1 && bA q.1.1) (fA q.1.1 * hd.2, rest)
      (cond (!q.2 && hd.1 && bB q.1.1) (fB q.1.1 * hd.2, rest)
        (1, (q.2, q.1.1) :: hd :: rest))

private lemma computable_hnnPushT {α : Type*} [Primcodable α]
    {bA bB : FreeGroup α → Bool} {fA fB : FreeGroup α → FreeGroup α}
    (hbA : Computable bA) (hbB : Computable bB) (hfA : Computable fA) (hfB : Computable fB) :
    Computable (hnnPushT bA bB fA fB) := by
  have hl : Computable fun q : HNNWord α × Bool ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hnil : Computable fun q : HNNWord α × Bool ↦ ((1 : FreeGroup α), [(q.2, q.1.1)]) :=
    (Computable.const (1 : FreeGroup α)).pair
      (Computable.list_cons.comp
        (Computable.snd.pair (Computable.fst.comp Computable.fst)) (Computable.const []))
  have hcons : Computable fun x : (HNNWord α × Bool) ×
      (Bool × FreeGroup α) × List (Bool × FreeGroup α) ↦
      cond (x.1.2 && !x.2.1.1 && bA x.1.1.1) (fA x.1.1.1 * x.2.1.2, x.2.2)
        (cond (!x.1.2 && x.2.1.1 && bB x.1.1.1) (fB x.1.1.1 * x.2.1.2, x.2.2)
          ((1 : FreeGroup α), (x.1.2, x.1.1.1) :: x.2.1 :: x.2.2)) := by
    have hqg₀ : Computable fun x : (HNNWord α × Bool) ×
        (Bool × FreeGroup α) × List (Bool × FreeGroup α) ↦ x.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hqsgn : Computable fun x : (HNNWord α × Bool) ×
        (Bool × FreeGroup α) × List (Bool × FreeGroup α) ↦ x.1.2 :=
      Computable.snd.comp Computable.fst
    have hphd : Computable fun x : (HNNWord α × Bool) ×
        (Bool × FreeGroup α) × List (Bool × FreeGroup α) ↦ x.2.1 :=
      Computable.fst.comp Computable.snd
    have hprest : Computable fun x : (HNNWord α × Bool) ×
        (Bool × FreeGroup α) × List (Bool × FreeGroup α) ↦ x.2.2 :=
      Computable.snd.comp Computable.snd
    exact Computable.cond
      (computable_bool_and
        (computable_bool_and hqsgn (computable_bool_not (Computable.fst.comp hphd)))
        (hbA.comp hqg₀))
      (((hfA.comp hqg₀).mul (Computable.snd.comp hphd)).pair hprest)
      (Computable.cond
        (computable_bool_and
          (computable_bool_and (computable_bool_not hqsgn) (Computable.fst.comp hphd))
          (hbB.comp hqg₀))
        (((hfB.comp hqg₀).mul (Computable.snd.comp hphd)).pair hprest)
        ((Computable.const (1 : FreeGroup α)).pair
          (Computable.list_cons.comp (hqsgn.pair hqg₀) (Computable.list_cons.comp hphd hprest))))
  refine (computable_list_casesOn hl hnil hcons).of_eq fun q ↦ ?_
  rcases q with ⟨⟨g₀, l⟩, sgn⟩; cases l <;> rfl

private def hnnPushLetter {α : Type*} (bA bB : FreeGroup α → Bool)
    (fA fB : FreeGroup α → FreeGroup α) (q : HNNWord α × (Option α × Bool)) : HNNWord α :=
  Option.casesOn q.2.1 (hnnPushT bA bB fA fB (q.1, q.2.2)) fun a ↦
    (FreeGroup.mk [(a, q.2.2)] * q.1.1, q.1.2)

private lemma computable_hnnPushLetter {α : Type*} [Primcodable α]
    {bA bB : FreeGroup α → Bool} {fA fB : FreeGroup α → FreeGroup α}
    (hbA : Computable bA) (hbB : Computable bB) (hfA : Computable fA) (hfB : Computable fB) :
    Computable (hnnPushLetter bA bB fA fB) := by
  have hopt : Computable fun q : HNNWord α × (Option α × Bool) ↦ q.2.1 :=
    Computable.fst.comp Computable.snd
  have hnone : Computable fun q : HNNWord α × (Option α × Bool) ↦
      hnnPushT bA bB fA fB (q.1, q.2.2) :=
    (computable_hnnPushT hbA hbB hfA hfB).comp
      (Computable.fst.pair (Computable.snd.comp Computable.snd))
  have hsome : Computable₂ fun (q : HNNWord α × (Option α × Bool)) (a : α) ↦
      (FreeGroup.mk [(a, q.2.2)] * q.1.1, q.1.2) := by
    have hmk : Computable fun x : (HNNWord α × (Option α × Bool)) × α ↦
        FreeGroup.mk [(x.2, x.1.2.2)] :=
      FreeGroup.computable_mk.comp
        (Computable.list_cons.comp
          (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
          (Computable.const []))
    exact (hmk.mul (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  exact Computable.option_casesOn hopt hnone hsome

/-- **Computable Britton Reduction** over any `[Primcodable α]` generating alphabet (finite or
countably infinite). Given computable membership tests for `A` and `B` and computable word maps
lifting `e` and `e.symm`, there is a total computable function `red` reducing every word in
`FreeGroup (Option α)` to a pinch-free formal HNN word with the same evaluation. -/
theorem exists_computable_hnnReduce {α : Type*} [Primcodable α] {G : Type*} [Group G]
    (φG : FreeGroup α →* G) (A B : Subgroup G) (e : A ≃* B)
    (hA : ComputablePred fun w : FreeGroup α ↦ φG w ∈ A)
    (hB : ComputablePred fun w : FreeGroup α ↦ φG w ∈ B)
    (fA fB : FreeGroup α → FreeGroup α) (hfA : Computable fA) (hfB : Computable fB)
    (hspecA : ∀ (w : FreeGroup α) (h : φG w ∈ A), φG (fA w) = (e ⟨φG w, h⟩ : G))
    (hspecB : ∀ (w : FreeGroup α) (h : φG w ∈ B), φG (fB w) = (e.symm ⟨φG w, h⟩ : G)) :
    ∃ red : FreeGroup (Option α) → FreeGroup α × List (Bool × FreeGroup α),
      Computable red ∧
      (∀ w, hnnWordEval φG e (red w) = hnnWordHom φG e w) ∧
      (∀ w, IsHNNPinchFree φG A B (red w).2) := by
  classical
  let bA : FreeGroup α → Bool := fun g ↦ decide (φG g ∈ A)
  let bB : FreeGroup α → Bool := fun g ↦ decide (φG g ∈ B)
  have hbA : Computable bA := computablePred_iff_computable_decide.mp hA
  have hbB : Computable bB := computablePred_iff_computable_decide.mp hB
  let red : FreeGroup (Option α) → HNNWord α := fun w ↦
    w.primToWord.reverse.foldl (fun acc c ↦ hnnPushLetter bA bB fA fB (acc, c)) (1, [])
  have hred_comp : Computable red :=
    Computable.list_foldl
      (Computable.list_reverse.comp FreeGroup.computable_primToWord)
      (Computable.const ((1 : FreeGroup α), []))
      ((computable_hnnPushLetter hbA hbB hfA hfB).comp Computable.snd)
  have hstep : ∀ (acc : HNNWord α) (c : Option α × Bool), IsHNNPinchFree φG A B acc.2 →
      hnnWordEval φG e (hnnPushLetter bA bB fA fB (acc, c)) =
        hnnWordHom φG e (FreeGroup.mk [c]) * hnnWordEval φG e acc ∧
      IsHNNPinchFree φG A B (hnnPushLetter bA bB fA fB (acc, c)).2 := by
    rintro ⟨g₀, l⟩ ⟨x, sgn⟩ hpf
    cases x with
    | some a =>
      refine ⟨?_, hpf⟩
      have hmk : hnnWordHom φG e (FreeGroup.mk [(some a, sgn)]) =
          HNNExtension.of (φG (FreeGroup.mk [(a, sgn)])) := by
        cases sgn
        · change hnnWordHom φG e (FreeGroup.of (some a))⁻¹ =
            HNNExtension.of (φG (FreeGroup.of a)⁻¹); simp
        · change hnnWordHom φG e (FreeGroup.of (some a)) =
            HNNExtension.of (φG (FreeGroup.of a)); simp
      simp [hnnPushLetter, hnnWordEval_def, hmk, map_mul, mul_assoc]
    | none =>
      have hmkt : hnnWordHom φG e (FreeGroup.mk [(none, sgn)]) =
          if sgn then HNNExtension.t else HNNExtension.t⁻¹ := by
        cases sgn
        · change hnnWordHom φG e (FreeGroup.of none)⁻¹ = HNNExtension.t⁻¹; simp
        · change hnnWordHom φG e (FreeGroup.of none) = HNNExtension.t; simp
      cases l with
      | nil =>
        exact ⟨by simp [hnnPushLetter, hnnPushT, hmkt], isHNNPinchFree_singleton φG A B _⟩
      | cons hd rest =>
        rcases hd with ⟨b', g₁⟩
        have hrest : IsHNNPinchFree φG A B rest := by
          rw [isHNNPinchFree_def] at hpf ⊢; exact (List.isChain_cons.mp hpf).2
        by_cases h1 : sgn = true ∧ b' = false ∧ φG g₀ ∈ A
        · rcases h1 with ⟨rfl, rfl, hgA⟩
          have hc1 : (true && !false && bA g₀) = true := by simp [bA, hgA]
          refine ⟨?_, by simp [hnnPushLetter, hnnPushT, bA, hgA, hrest]⟩
          simp only [hnnPushLetter, hnnPushT, hc1, Bool.cond_true, hmkt, ↓reduceIte,
            hnnWordEval_cons]
          have hfe : (HNNExtension.of (φ := e) (φG (fA g₀))) =
              HNNExtension.t * HNNExtension.of (φG g₀) * HNNExtension.t⁻¹ := by
            rw [hspecA g₀ hgA, HNNExtension.equiv_eq_conj (φ := e) ⟨φG g₀, hgA⟩]
          calc hnnWordEval φG e (fA g₀ * g₁, rest)
              = HNNExtension.of (φG (fA g₀)) * hnnWordEval φG e (g₁, rest) := by
                simp [hnnWordEval_def, map_mul, mul_assoc]
            _ = HNNExtension.t * (HNNExtension.of (φG g₀) * HNNExtension.t⁻¹ *
                  hnnWordEval φG e (g₁, rest)) := by rw [hfe]; simp [mul_assoc]
        · have hc1 : (sgn && !b' && bA g₀) = false := by
            cases sgn <;> cases b' <;> simp_all [bA]
          by_cases h2 : sgn = false ∧ b' = true ∧ φG g₀ ∈ B
          · rcases h2 with ⟨rfl, rfl, hgB⟩
            have hc2 : (!false && true && bB g₀) = true := by simp [bB, hgB]
            refine ⟨?_, by simp [hnnPushLetter, hnnPushT, bB, hgB, hrest]⟩
            simp only [hnnPushLetter, hnnPushT, hc1, Bool.cond_false, hc2, Bool.cond_true, hmkt,
              Bool.false_eq_true, ↓reduceIte, hnnWordEval_cons]
            have hfe : (HNNExtension.of (φ := e) (φG (fB g₀))) =
                HNNExtension.t⁻¹ * HNNExtension.of (φG g₀) * HNNExtension.t := by
              rw [hspecB g₀ hgB, HNNExtension.equiv_symm_eq_conj (φ := e) ⟨φG g₀, hgB⟩]
            calc hnnWordEval φG e (fB g₀ * g₁, rest)
                = HNNExtension.of (φG (fB g₀)) * hnnWordEval φG e (g₁, rest) := by
                  simp [hnnWordEval_def, map_mul, mul_assoc]
              _ = HNNExtension.t⁻¹ * (HNNExtension.of (φG g₀) * HNNExtension.t *
                    hnnWordEval φG e (g₁, rest)) := by rw [hfe]; simp [mul_assoc]
          · have hc2 : (!sgn && b' && bB g₀) = false := by
              cases sgn <;> cases b' <;> simp_all [bB]
            refine ⟨by simp [hnnPushLetter, hnnPushT, hc1, hc2, hmkt, hnnWordEval_cons, mul_assoc],
              ?_⟩
            simp only [hnnPushLetter, hnnPushT, hc1, hc2, Bool.cond_false]
            rw [isHNNPinchFree_cons_cons]
            exact ⟨⟨fun hs hb hgA ↦ h1 ⟨hs, hb, hgA⟩, fun hs hb hgB ↦ h2 ⟨hs, hb, hgB⟩⟩, hpf⟩
  have hfold : ∀ l : List (Option α × Bool),
      hnnWordEval φG e
          (l.reverse.foldl (fun acc c ↦ hnnPushLetter bA bB fA fB (acc, c)) (1, [])) =
        hnnWordHom φG e (FreeGroup.mk l) ∧
      IsHNNPinchFree φG A B
        (l.reverse.foldl (fun acc c ↦ hnnPushLetter bA bB fA fB (acc, c)) (1, [])).2 := by
    intro l
    induction l with
    | nil =>
      exact ⟨by change hnnWordEval φG e (1, []) = hnnWordHom φG e 1; simp,
        isHNNPinchFree_nil φG A B⟩
    | cons c cs ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨heval, hpf⟩ := hstep _ c ih.2
      exact ⟨by rw [heval, ih.1, ← map_mul]; congr 1, hpf⟩
  refine ⟨red, hred_comp, fun w ↦ ?_, fun w ↦ (hfold w.primToWord).2⟩
  have h := (hfold w.primToWord).1; rw [FreeGroup.mk_primToWord] at h; exact h

/-- Decidable base-group membership for `hnnWordHom φG e` over any `[Primcodable α]` alphabet,
given computable membership tests for `A, B` and computable word lifts for `e, e.symm`. -/
theorem computablePred_hnnWordHom_mem_of_range {α : Type*} [Primcodable α] {G : Type*} [Group G]
    (φG : FreeGroup α →* G) (A B : Subgroup G) (e : A ≃* B)
    (hA : ComputablePred fun w : FreeGroup α ↦ φG w ∈ A)
    (hB : ComputablePred fun w : FreeGroup α ↦ φG w ∈ B)
    (fA fB : FreeGroup α → FreeGroup α) (hfA : Computable fA) (hfB : Computable fB)
    (hspecA : ∀ (w : FreeGroup α) (h : φG w ∈ A), φG (fA w) = (e ⟨φG w, h⟩ : G))
    (hspecB : ∀ (w : FreeGroup α) (h : φG w ∈ B), φG (fB w) = (e.symm ⟨φG w, h⟩ : G)) :
    ComputablePred fun w : FreeGroup (Option α) ↦ hnnWordHom φG e w ∈ HNNExtension.of.range := by
  obtain ⟨red, hred_comp, hred_eval, hred_pf⟩ :=
    exists_computable_hnnReduce φG A B e hA hB fA fB hfA hfB hspecA hspecB
  refine (Computable.computablePred_eq (Computable.snd.comp hred_comp)
    (Computable.const [])).of_eq fun w ↦ ?_
  rw [← hred_eval w]
  constructor
  · intro h
    cases hrw : red w with | mk g₀ l => rw [hrw] at h; subst h; exact ⟨φG g₀, by simp⟩
  · intro hmem; by_contra hne
    exact hnnWordEval_not_mem_of_range_of_isHNNPinchFree φG e (hred_pf w) hne hmem

/-- Decidable word problem for `hnnWordHom φG e` over any `[Primcodable α]` alphabet, given a
computable word problem for `φG`, computable membership tests for `A, B`, and computable word
lifts for `e, e.symm`. -/
theorem computablePred_hnnWordHom_eq_one {α : Type*} [Primcodable α] {G : Type*} [Group G]
    (φG : FreeGroup α →* G) (A B : Subgroup G) (e : A ≃* B)
    (hWP : ComputablePred fun w : FreeGroup α ↦ φG w = 1)
    (hA : ComputablePred fun w : FreeGroup α ↦ φG w ∈ A)
    (hB : ComputablePred fun w : FreeGroup α ↦ φG w ∈ B)
    (fA fB : FreeGroup α → FreeGroup α) (hfA : Computable fA) (hfB : Computable fB)
    (hspecA : ∀ (w : FreeGroup α) (h : φG w ∈ A), φG (fA w) = (e ⟨φG w, h⟩ : G))
    (hspecB : ∀ (w : FreeGroup α) (h : φG w ∈ B), φG (fB w) = (e.symm ⟨φG w, h⟩ : G)) :
    ComputablePred fun w : FreeGroup (Option α) ↦ hnnWordHom φG e w = 1 := by
  obtain ⟨red, hred_comp, hred_eval, hred_pf⟩ :=
    exists_computable_hnnReduce φG A B e hA hB fA fB hfA hfB hspecA hspecB
  have hnil := Computable.computablePred_eq (Computable.snd.comp hred_comp) (Computable.const [])
  have hhead : ComputablePred fun w : FreeGroup (Option α) ↦ φG (red w).1 = 1 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun w ↦ (red w).1, Computable.fst.comp hred_comp, fun _ ↦ Iff.rfl⟩ hWP
  refine (hnil.and hhead).of_eq fun w ↦ ?_
  rw [← hred_eval w]
  constructor
  · rintro ⟨h1, h2⟩
    cases hrw : red w with | mk g₀ l => rw [hrw] at h1 h2; subst h1; simp [h2]
  · intro heq
    have hnil' : (red w).2 = [] := by
      by_contra hne; exact hnnWordEval_ne_one_of_isHNNPinchFree φG e (hred_pf w) hne heq
    refine ⟨hnil', ?_⟩
    cases hrw : red w with
    | mk g₀ l =>
      rw [hrw] at hnil' heq; subst hnil'
      simp only [hnnWordEval_nil] at heq
      exact HNNExtension.of_injective e (by simpa using heq)

/-- Base-group membership `HNNExtension.of.range` is decidable in `HNNExtension G A B e` whenever
`A` and `B` have decidable membership and `e`, `e.symm` admit computable word lifts on a finite
generating surjection of `G`. -/
theorem hasDecidableMem_of_range_hnnExtension_of_lifts {G : Type*} [Group G]
    (A B : Subgroup G) (e : A ≃* B)
    {n : ℕ} {φG : FreeGroup (Fin n) →* G} (hφG : Function.Surjective φG)
    (hA : Group.HasDecidableMem (A : Set G)) (hB : Group.HasDecidableMem (B : Set G))
    (fA fB : FreeGroup (Fin n) → FreeGroup (Fin n)) (hfA : Computable fA) (hfB : Computable fB)
    (hspecA : ∀ (w : FreeGroup (Fin n)) (h : φG w ∈ A), φG (fA w) = (e ⟨φG w, h⟩ : G))
    (hspecB : ∀ (w : FreeGroup (Fin n)) (h : φG w ∈ B), φG (fB w) = (e.symm ⟨φG w, h⟩ : G)) :
    Group.HasDecidableMem
      (((HNNExtension.of : G →* HNNExtension G A B e).range : Subgroup _) :
        Set (HNNExtension G A B e)) :=
  (Group.hasDecidableMem_iff_of_surjective (hnnWordHom_surjective φG e hφG)).mpr
    (computablePred_hnnWordHom_mem_of_range φG A B e
      ((Group.hasDecidableMem_iff_of_surjective hφG).mp hA)
      ((Group.hasDecidableMem_iff_of_surjective hφG).mp hB) fA fB hfA hfB hspecA hspecB)

/-- `HNNExtension G A B e` has solvable word problem whenever `G` has solvable word problem,
`A` and `B` have decidable membership, and `e`, `e.symm` admit computable word lifts on a finite
generating surjection of `G`. -/
theorem hasSolvableWordProblem_hnnExtension_of_lifts {G : Type*} [Group G]
    (A B : Subgroup G) (e : A ≃* B)
    {n : ℕ} {φG : FreeGroup (Fin n) →* G} (hφG : Function.Surjective φG)
    (hWP : Group.HasSolvableWordProblem G)
    (hA : Group.HasDecidableMem (A : Set G)) (hB : Group.HasDecidableMem (B : Set G))
    (fA fB : FreeGroup (Fin n) → FreeGroup (Fin n)) (hfA : Computable fA) (hfB : Computable fB)
    (hspecA : ∀ (w : FreeGroup (Fin n)) (h : φG w ∈ A), φG (fA w) = (e ⟨φG w, h⟩ : G))
    (hspecB : ∀ (w : FreeGroup (Fin n)) (h : φG w ∈ B), φG (fB w) = (e.symm ⟨φG w, h⟩ : G)) :
    Group.HasSolvableWordProblem (HNNExtension G A B e) :=
  (Group.hasSolvableWordProblem_iff_of_surjective (hnnWordHom_surjective φG e hφG)).mpr
    (computablePred_hnnWordHom_eq_one φG A B e
      ((Group.hasSolvableWordProblem_iff_of_surjective hφG).mp hWP)
      ((Group.hasDecidableMem_iff_of_surjective hφG).mp hA)
      ((Group.hasDecidableMem_iff_of_surjective hφG).mp hB) fA fB hfA hfB hspecA hspecB)

/-- Base-group membership `HNNExtension.of.range` is decidable in `HNNExtension G A B e` whenever
`G` has solvable word problem, `A` and `B` have decidable membership, and `A` is finitely
generated. -/
theorem hasDecidableMem_of_range_hnnExtension {G : Type*} [Group G]
    (A B : Subgroup G) (e : A ≃* B) [Group.FG A]
    (hWP : Group.HasSolvableWordProblem G)
    (hA : Group.HasDecidableMem (A : Set G)) (hB : Group.HasDecidableMem (B : Set G)) :
    Group.HasDecidableMem
      (((HNNExtension.of : G →* HNNExtension G A B e).range : Subgroup _) :
        Set (HNNExtension G A B e)) := by
  have : Group.FG B := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨n, φG, hφG, _⟩ := id hWP
  obtain ⟨fA, hfA, hspecA⟩ := Group.exists_computable_lift_of_fg hφG hφG hWP hA
    (B.subtype.comp e.toMonoidHom)
  obtain ⟨fB, hfB, hspecB⟩ := Group.exists_computable_lift_of_fg hφG hφG hWP hB
    (A.subtype.comp e.symm.toMonoidHom)
  exact hasDecidableMem_of_range_hnnExtension_of_lifts A B e hφG hA hB fA fB hfA hfB
    hspecA hspecB

/-- `HNNExtension G A B e` has solvable word problem whenever `G` has solvable word problem,
`A` and `B` have decidable membership, and `A` is finitely generated. -/
theorem hasSolvableWordProblem_hnnExtension {G : Type*} [Group G]
    (A B : Subgroup G) (e : A ≃* B) [Group.FG A]
    (hWP : Group.HasSolvableWordProblem G)
    (hA : Group.HasDecidableMem (A : Set G)) (hB : Group.HasDecidableMem (B : Set G)) :
    Group.HasSolvableWordProblem (HNNExtension G A B e) := by
  have : Group.FG B := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨n, φG, hφG, _⟩ := id hWP
  obtain ⟨fA, hfA, hspecA⟩ := Group.exists_computable_lift_of_fg hφG hφG hWP hA
    (B.subtype.comp e.toMonoidHom)
  obtain ⟨fB, hfB, hspecB⟩ := Group.exists_computable_lift_of_fg hφG hφG hWP hB
    (A.subtype.comp e.symm.toMonoidHom)
  exact hasSolvableWordProblem_hnnExtension_of_lifts A B e hφG hWP hA hB fA fB hfA hfB
    hspecA hspecB

end ComputableBritton

/-! ### 4. HNN Center Preservation Theorem -/

section CenterPreservation

private def revReducedList {G : Type*} [Group G] (mid : G) :
    List (ℤˣ × G) → G × List (ℤˣ × G)
  | [] => (mid, [])
  | (u, b) :: rest => let r := revReducedList b⁻¹ rest; (r.1, r.2 ++ [(-u, mid)])

private lemma revReducedList_prod {G : Type*} [Group G] {A B : Subgroup G} (e : A ≃* B)
    (mid : G) (l : List (ℤˣ × G)) :
    HNNExtension.of (revReducedList mid l).1 *
        ((revReducedList mid l).2.map fun x : ℤˣ × G ↦
          (HNNExtension.t : HNNExtension G A B e) ^ (x.1 : ℤ) * HNNExtension.of x.2).prod =
      (l.map fun x : ℤˣ × G ↦
        (HNNExtension.t : HNNExtension G A B e) ^ (x.1 : ℤ) * HNNExtension.of x.2).prod⁻¹ *
        HNNExtension.of mid := by
  induction l generalizing mid with
  | nil => simp [revReducedList]
  | cons p rest ih =>
    rcases p with ⟨u, b⟩
    simp only [revReducedList, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, Units.val_neg, zpow_neg]
    rw [← mul_assoc, ih b⁻¹, mul_assoc, mul_assoc]; simp [mul_assoc]

private lemma isChain_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hjoin : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b) : (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b tl₂ =>
        simp only [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hjoin a (by simp) b (by simp), h₂⟩
    | cons c tl' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      refine ⟨(List.isChain_cons_cons.mp h₁).1, ih (List.isChain_cons_cons.mp h₁).2 ?_⟩
      intro x hx y hy; exact hjoin x (by simpa using hx) y hy

private lemma revReducedList_chain {G : Type*} [Group G] {A B : Subgroup G}
    (mid : G) (l : List (ℤˣ × G))
    (hl : l.IsChain fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1) :
    (revReducedList mid l).2.IsChain fun a b ↦
      a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1 := by
  induction l generalizing mid with
  | nil => simp [revReducedList]
  | cons p rest ih =>
    rcases p with ⟨u, b⟩
    simp only [revReducedList]
    refine isChain_append (ih b⁻¹ (List.isChain_cons.mp hl).2) (List.isChain_singleton _) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    cases rest with
    | nil => simp [revReducedList] at hx
    | cons q rest' =>
      rcases q with ⟨u₂, b₂⟩
      simp only [revReducedList, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      subst hx
      intro hmem
      have hlink := (List.isChain_cons_cons.mp hl).1
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or u₂ with rfl | rfl
      · rfl
      · exact ((by decide : (1 : ℤˣ) ≠ -1) (hlink (by simpa using hmem))).elim
      · exact ((by decide : (-1 : ℤˣ) ≠ 1) (hlink (by simpa using hmem))).elim
      · rfl

/-- **HNN Center Preservation Theorem**: if `e : A ≃* B` fixes `Subgroup.center G ≤ A` pointwise
and there exists `g : G` none of whose conjugates lie in `A ∪ B`, then the center of
`HNNExtension G A B e` is precisely `(Subgroup.center G).map HNNExtension.of`. -/
theorem center_hnnExtension_eq_map_of {G : Type*} [Group G] (A B : Subgroup G) (e : A ≃* B)
    (hZA : Subgroup.center G ≤ A)
    (hZfix : ∀ (z : G) (hz : z ∈ Subgroup.center G), (e ⟨z, hZA hz⟩ : G) = z)
    (hgap : ∃ g : G, ∀ x : G, x * g * x⁻¹ ∉ A ∧ x * g * x⁻¹ ∉ B) :
    Subgroup.center (HNNExtension G A B e) = (Subgroup.center G).map HNNExtension.of := by
  refine le_antisymm ?_ ?_
  · intro h hh
    obtain ⟨d⟩ := HNNExtension.NormalWord.TransversalPair.nonempty G A B
    let w : HNNExtension.NormalWord d := HNNExtension.NormalWord.equiv e d h
    have hwprod : w.prod e = h := (HNNExtension.NormalWord.equiv e d).left_inv h
    have hnil : w.toList = [] := by
      by_contra hne
      obtain ⟨g, hg⟩ := hgap
      set mid : G := w.head⁻¹ * g * w.head
      have hmid_not : ∀ u : ℤˣ, mid ∉ HNNExtension.toSubgroup A B u := fun u ↦ by
        have h' := hg w.head⁻¹
        have hmid_eq : mid = w.head⁻¹ * g * (w.head⁻¹)⁻¹ := by simp [mid]
        rw [hmid_eq]
        rcases Int.units_eq_one_or u with rfl | rfl
        · simpa using h'.1
        · simpa using h'.2
      let r := revReducedList mid w.toList
      have hchain : (r.2 ++ w.toList).IsChain fun a b ↦
          a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1 := by
        refine isChain_append (revReducedList_chain mid w.toList w.chain) w.chain ?_
        intro a ha _ _
        cases hl : w.toList with
        | nil => exact (hne hl).elim
        | cons p rest =>
          rcases p with ⟨u₁, g₁⟩
          have hr_last : r.2.getLast? = some (-u₁, mid) := by simp [r, hl, revReducedList]
          rw [hr_last] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
          exact fun hmem ↦ (hmid_not (-u₁) hmem).elim
      let rwConj : HNNExtension.NormalWord.ReducedWord G A B :=
        { head := r.1, toList := r.2 ++ w.toList, chain := hchain }
      have hrwProd : rwConj.prod e = HNNExtension.of g := by
        have hcomm : h⁻¹ * HNNExtension.of g * h = HNNExtension.of g := by
          rw [mul_assoc, Subgroup.mem_center_iff.mp hh (HNNExtension.of g)]; simp
        rw [← hcomm, ← hwprod]
        simp only [HNNExtension.NormalWord.ReducedWord.prod, rwConj, List.map_append,
          List.prod_append, ← mul_assoc]
        rw [revReducedList_prod e mid w.toList]
        simp only [mid, map_mul, map_inv, mul_inv_rev, mul_assoc]
      have hlistNil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range e rwConj
        ⟨g, hrwProd.symm⟩
      simp only [rwConj, List.append_eq_nil_iff] at hlistNil
      exact hne hlistNil.2
    have hof : h = HNNExtension.of w.head := by
      rw [← hwprod]; simp [HNNExtension.NormalWord.ReducedWord.prod, hnil]
    rw [hof] at hh ⊢
    exact ⟨w.head, (HNNExtension.of_mem_center_iff.mp hh).1, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact HNNExtension.of_mem_center_iff.mpr ⟨hz, hZA hz, hZfix z hz⟩

end CenterPreservation

/-! ### 5. Reflexive HNN Conjugate-Coset Membership -/

section ReflexiveCoset

private abbrev ReflHNN {K : Type*} [Group K] (L : Subgroup K) :=
  HNNExtension K L L (MulEquiv.refl L)

private abbrev reflOf {K : Type*} [Group K] (L : Subgroup K) : K →* ReflHNN L :=
  HNNExtension.of

private abbrev reflMulConj {K : Type*} [Group K] (L G S : Subgroup K) (u : ReflHNN L) :
    Set (ReflHNN L) :=
  (S.map (reflOf L) : Set (ReflHNN L)) *
    ((((G.map (reflOf L)).map (MulAut.conj u).toMonoidHom) : Subgroup (ReflHNN L)) :
      Set (ReflHNN L))

private lemma computable_test_len0_or_2 {α β : Type*} [Primcodable α] [Primcodable β]
    {f0 : α → Bool} {f2 : α × β × β → Bool}
    (hf0 : Computable f0) (hf2 : Computable f2) :
    Computable fun w : α × List β ↦
      match w.2 with | [] => f0 w.1 | [p₁, p₂] => f2 (w.1, p₁, p₂) | _ => false := by
  have hlen : Computable fun w : α × List β ↦ w.2.length :=
    Computable.list_length.comp Computable.snd
  have h0 : Computable fun w : α × List β ↦ decide (w.2.length = 0) :=
    computablePred_iff_computable_decide.mp (Computable.computablePred_eq hlen (Computable.const 0))
  have h2len : Computable fun w : α × List β ↦ decide (w.2.length = 2) :=
    computablePred_iff_computable_decide.mp (Computable.computablePred_eq hlen (Computable.const 2))
  have hg0 : Computable fun w : α × List β ↦ w.2[0]? :=
    Computable.list_getElem?.comp Computable.snd (Computable.const 0)
  have hg1 : Computable fun w : α × List β ↦ w.2[1]? :=
    Computable.list_getElem?.comp Computable.snd (Computable.const 1)
  have hpair2 : Computable₂ fun (w : α × List β) (p₁ : β) ↦
      Option.casesOn (motive := fun _ ↦ Bool) w.2[1]? false fun p₂ ↦ f2 (w.1, p₁, p₂) :=
    Computable.option_casesOn (hg1.comp Computable.fst) (Computable.const false)
      (hf2.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd)))
  have hpair : Computable fun w : α × List β ↦
      Option.casesOn (motive := fun _ ↦ Bool) w.2[0]? false fun p₁ ↦
        Option.casesOn (motive := fun _ ↦ Bool) w.2[1]? false fun p₂ ↦ f2 (w.1, p₁, p₂) :=
    Computable.option_casesOn hg0 (Computable.const false) hpair2
  refine (Computable.cond h0 (hf0.comp Computable.fst)
    (Computable.cond h2len hpair (Computable.const false))).of_eq fun w ↦ ?_
  rcases w with ⟨a, _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, r⟩⟩⟩⟩ <;> rfl

private lemma mem_reflexive_mul_conj_inv_t_iff {K : Type*} [Group K]
    (L G S : Subgroup K) (hSG : S ≤ G) {n : ℕ} (φK : FreeGroup (Fin n) →* K)
    (split : FreeGroup (Fin n) → FreeGroup (Fin n))
    (hsplit_spec : ∀ w : FreeGroup (Fin n), φK w ∈ (G : Set K) * (L : Set K) →
      φK (split w) ∈ L ∧ φK w * (φK (split w))⁻¹ ∈ G)
    (k₀ : FreeGroup (Fin n)) (l : List (Bool × FreeGroup (Fin n)))
    (hpf : IsHNNPinchFree φK L L l) :
    hnnWordEval φK (MulEquiv.refl L) (k₀, l) ∈ reflMulConj L G S HNNExtension.t⁻¹ ↔
      (l = [] ∧ φK k₀ ∈ (S : Set K) * ((G ⊓ L : Subgroup K) : Set K)) ∨
      (∃ k₁ k₂, l = [(false, k₁), (true, k₂)] ∧ φK k₂ ∈ L ∧
        φK k₀ ∈ (G : Set K) * (L : Set K) ∧
        φK (k₀ * (split k₀)⁻¹) ∈ (S : Set K) * ((G ⊓ L : Subgroup K) : Set K) ∧
        φK (split k₀ * k₁ * k₂) ∈ G) := by
  have hT_iff : ∀ x : ReflHNN L, x ∈ reflMulConj L G S HNNExtension.t⁻¹ ↔
      ∃ s ∈ S, ∃ g ∈ G,
        x = reflOf L s * (HNNExtension.t⁻¹ * reflOf L g * HNNExtension.t) := fun x ↦ by
    simp only [reflMulConj, Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact ⟨s, hs, g, hg, by simp⟩
    · rintro ⟨s, hs, g, hg, rfl⟩
      exact ⟨reflOf L s, ⟨s, hs, rfl⟩,
        HNNExtension.t⁻¹ * reflOf L g * HNNExtension.t,
        ⟨reflOf L g, ⟨g, hg, rfl⟩, by simp⟩, rfl⟩
  rw [hT_iff]
  constructor
  · rintro ⟨s, hs, g, hgG, heval⟩
    by_cases hgL : g ∈ L
    · have hconj : (HNNExtension.t⁻¹ : ReflHNN L) * reflOf L g * HNNExtension.t = reflOf L g := by
        simpa using (HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨g, hgL⟩).symm
      have heval' : hnnWordEval φK (MulEquiv.refl L) (k₀, l) = reflOf L (s * g) := by
        rw [heval, hconj, map_mul]
      have hnil : l = [] := by
        by_contra hne
        exact hnnWordEval_not_mem_of_range_of_isHNNPinchFree φK (MulEquiv.refl L) hpf hne
          ⟨s * g, heval'.symm⟩
      subst hnil; simp only [hnnWordEval_nil] at heval'
      exact Or.inl ⟨rfl, ⟨s, hs, g, ⟨hgG, hgL⟩,
        (HNNExtension.of_injective (MulEquiv.refl L) heval').symm⟩⟩
    · refine Or.inr ?_
      let rwSg : HNNExtension.NormalWord.ReducedWord K L L :=
        { head := s, toList := [(-1, g), (1, 1)],
          chain := List.isChain_cons_cons.mpr
            ⟨fun hg' ↦ (hgL (by simpa using hg')).elim, List.isChain_singleton _⟩ }
      have hprodEq :
          (toReducedWord φK (k₀, l) hpf).prod (MulEquiv.refl L) = rwSg.prod (MulEquiv.refl L) := by
        rw [toReducedWord_prod, heval]
        simp [rwSg, HNNExtension.NormalWord.ReducedWord.prod, mul_assoc]
      obtain ⟨hfst, hhead⟩ :=
        HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq (MulEquiv.refl L) hprodEq
      simp only [toReducedWord, rwSg, List.map_map, List.map_cons, List.map_nil] at hfst hhead
      have hl_form : ∃ k₁ k₂, l = [(false, k₁), (true, k₂)] := by
        rcases l with _ | ⟨⟨b₁, k₁⟩, _ | ⟨⟨b₂, k₂⟩, _ | _⟩⟩ <;> simp at hfst
        exact ⟨k₁, k₂, by cases b₁ <;> cases b₂ <;> simp_all [boolToUnit]⟩
      rcases hl_form with ⟨k₁, k₂, rfl⟩
      have hcos : (φK k₀)⁻¹ * s ∈ L := by simpa using hhead (-1) (by simp [boolToUnit])
      set ℓ₀ : K := s⁻¹ * φK k₀
      have hℓ₀L : ℓ₀ ∈ L := by
        have : ℓ₀ = ((φK k₀)⁻¹ * s)⁻¹ := by simp [ℓ₀, mul_inv_rev]
        rw [this]; exact L.inv_mem hcos
      have hk₀_eq : φK k₀ = s * ℓ₀ := by simp [ℓ₀]
      have hℓ₀t : reflOf L ℓ₀ * HNNExtension.t⁻¹ = HNNExtension.t⁻¹ * reflOf L ℓ₀ := by
        simpa using HNNExtension.of_mul_inv_t (φ := MulEquiv.refl L) ⟨ℓ₀, hℓ₀L⟩
      have hstep1 : (HNNExtension.t : ReflHNN L) * reflOf L (φK k₂) * HNNExtension.t⁻¹ =
          reflOf L ((ℓ₀ * φK k₁)⁻¹ * g) := by
        simp only [hnnWordEval_cons, hnnWordEval_nil, Bool.false_eq_true, ↓reduceIte,
          hk₀_eq, map_mul] at heval
        have h2 : reflOf L ℓ₀ * HNNExtension.t⁻¹ *
            (reflOf L (φK k₁) * HNNExtension.t * reflOf L (φK k₂)) =
            HNNExtension.t⁻¹ * reflOf L g * HNNExtension.t :=
          mul_left_cancel (a := reflOf L s) (by simpa [mul_assoc] using heval)
        rw [hℓ₀t] at h2
        have h3 : reflOf L (ℓ₀ * φK k₁) * HNNExtension.t * reflOf L (φK k₂) =
            reflOf L g * HNNExtension.t :=
          mul_left_cancel (a := (HNNExtension.t⁻¹ : ReflHNN L))
            (by simpa [map_mul, mul_assoc] using h2)
        have h4 : reflOf L (ℓ₀ * φK k₁) *
            (HNNExtension.t * reflOf L (φK k₂) * HNNExtension.t⁻¹) = reflOf L g := by
          simpa [mul_assoc] using congrArg (· * (HNNExtension.t⁻¹ : ReflHNN L)) h3
        simpa [map_mul, map_inv, mul_assoc] using congrArg (reflOf L (ℓ₀ * φK k₁)⁻¹ * ·) h4
      have hk₂L : φK k₂ ∈ L :=
        HNNExtension.t_mul_of_mul_inv_t_mem_range_iff.mp ⟨(ℓ₀ * φK k₁)⁻¹ * g, hstep1.symm⟩
      have htk₂ : (HNNExtension.t : ReflHNN L) * reflOf L (φK k₂) * HNNExtension.t⁻¹ =
          reflOf L (φK k₂) := by
        simpa using (HNNExtension.equiv_eq_conj (φ := MulEquiv.refl L) ⟨φK k₂, hk₂L⟩).symm
      have hprod_eq : ℓ₀ * φK k₁ * φK k₂ = g := by
        have h7 : φK k₂ = (ℓ₀ * φK k₁)⁻¹ * g :=
          HNNExtension.of_injective (MulEquiv.refl L) (htk₂.symm.trans hstep1)
        rw [h7, mul_inv_cancel_left]
      have hk₀GL : φK k₀ ∈ (G : Set K) * (L : Set K) := ⟨s, hSG hs, ℓ₀, hℓ₀L, hk₀_eq.symm⟩
      obtain ⟨hℓ₁L, hg₀G⟩ := hsplit_spec k₀ hk₀GL
      set ℓ₁ : K := φK (split k₀)
      set d : K := s⁻¹ * (φK k₀ * ℓ₁⁻¹)
      have hd_eq : d = ℓ₀ * ℓ₁⁻¹ := by simp [d, hk₀_eq, mul_assoc]
      have hdG : d ∈ G := G.mul_mem (G.inv_mem (hSG hs)) hg₀G
      have hdL : d ∈ L := hd_eq ▸ L.mul_mem hℓ₀L (L.inv_mem hℓ₁L)
      refine ⟨k₁, k₂, rfl, hk₂L, hk₀GL,
        ⟨s, hs, d, ⟨hdG, hdL⟩, by simp [d, ℓ₁, map_mul, map_inv]⟩, ?_⟩
      have hℓ₁_eq : ℓ₁ = d⁻¹ * ℓ₀ := by
        rw [hd_eq, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      have h8 : φK (split k₀ * k₁ * k₂) = d⁻¹ * g := by
        calc φK (split k₀ * k₁ * k₂) = ℓ₁ * φK k₁ * φK k₂ := by simp [ℓ₁, map_mul]
          _ = d⁻¹ * (ℓ₀ * φK k₁ * φK k₂) := by rw [hℓ₁_eq]; simp [mul_assoc]
          _ = d⁻¹ * g := by rw [hprod_eq]
      exact h8 ▸ G.mul_mem (G.inv_mem hdG) hgG
  · rintro (⟨rfl, ⟨s, hs, g, ⟨hgG, hgL⟩, hsg⟩⟩ |
        ⟨k₁, k₂, rfl, hk₂L, hk₀GL, ⟨s, hs, d, ⟨hdG, hdL⟩, hsd⟩, hprodG⟩)
    · refine ⟨s, hs, g, hgG, ?_⟩
      have hconj : (HNNExtension.t⁻¹ : ReflHNN L) * reflOf L g * HNNExtension.t = reflOf L g := by
        simpa using (HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨g, hgL⟩).symm
      rw [hconj, hnnWordEval_nil, ← hsg, map_mul]
    · obtain ⟨hℓ₁L, _⟩ := hsplit_spec k₀ hk₀GL
      set ℓ₁ : K := φK (split k₀)
      set ℓ₀ : K := d * ℓ₁
      have hℓ₀L : ℓ₀ ∈ L := L.mul_mem hdL hℓ₁L
      have hk₀_eq : φK k₀ = s * ℓ₀ := by
        have h1 : φK k₀ * ℓ₁⁻¹ = s * d := by simpa [ℓ₁, map_mul, map_inv] using hsd.symm
        calc φK k₀ = (φK k₀ * ℓ₁⁻¹) * ℓ₁ := (inv_mul_cancel_right _ _).symm
          _ = (s * d) * ℓ₁ := by rw [h1]
          _ = s * ℓ₀ := mul_assoc _ _ _
      have hg_mem : ℓ₀ * φK k₁ * φK k₂ ∈ G := by
        have h1 : ℓ₁ * φK k₁ * φK k₂ ∈ G := by simpa [ℓ₁, map_mul] using hprodG
        have h2 : ℓ₀ * φK k₁ * φK k₂ = d * (ℓ₁ * φK k₁ * φK k₂) := by simp [ℓ₀, mul_assoc]
        exact h2 ▸ G.mul_mem hdG h1
      refine ⟨s, hs, ℓ₀ * φK k₁ * φK k₂, hg_mem, ?_⟩
      have hℓ₀t : reflOf L ℓ₀ * HNNExtension.t⁻¹ = HNNExtension.t⁻¹ * reflOf L ℓ₀ := by
        simpa using HNNExtension.of_mul_inv_t (φ := MulEquiv.refl L) ⟨ℓ₀, hℓ₀L⟩
      have htk₂ : (HNNExtension.t : ReflHNN L) * reflOf L (φK k₂) =
          reflOf L (φK k₂) * HNNExtension.t := by
        simpa using HNNExtension.t_mul_of (φ := MulEquiv.refl L) ⟨φK k₂, hk₂L⟩
      simp only [hnnWordEval_cons, hnnWordEval_nil, Bool.false_eq_true, ↓reduceIte,
        hk₀_eq, map_mul]
      calc reflOf L s * reflOf L ℓ₀ * HNNExtension.t⁻¹ *
            (reflOf L (φK k₁) * HNNExtension.t * reflOf L (φK k₂))
          = reflOf L s * (reflOf L ℓ₀ * HNNExtension.t⁻¹) *
              reflOf L (φK k₁) * (HNNExtension.t * reflOf L (φK k₂)) := by simp [mul_assoc]
        _ = reflOf L s * (HNNExtension.t⁻¹ * reflOf L ℓ₀) *
              reflOf L (φK k₁) * (reflOf L (φK k₂) * HNNExtension.t) := by rw [hℓ₀t, htk₂]
        _ = reflOf L s * (HNNExtension.t⁻¹ *
              (reflOf L ℓ₀ * reflOf L (φK k₁) * reflOf L (φK k₂)) * HNNExtension.t) := by
            simp [mul_assoc]

/-- In the reflexive HNN extension `K₁ = HNNExtension K L L (MulEquiv.refl L)` with `L` finitely
generated and decidable, if `S ≤ G ≤ K` and `G`, `G * L`, and `S * (G ⊓ L)` have decidable
membership in `K`, then `S * (t⁻¹ * G * t)` has decidable membership in `K₁`. -/
theorem hasDecidableMem_mul_conj_inv_t {K : Type*} [Group K]
    (L : Subgroup K) [Group.FG L] (hL : Group.HasDecidableMem (L : Set K))
    (G : Subgroup K) (hG : Group.HasDecidableMem (G : Set K))
    (hGL : Group.HasDecidableMem ((G : Set K) * (L : Set K)))
    (S : Subgroup K) (hSG : S ≤ G)
    (hSGL : Group.HasDecidableMem ((S : Set K) * ((G ⊓ L : Subgroup K) : Set K))) :
    Group.HasDecidableMem
      ((S.map (HNNExtension.of (φ := MulEquiv.refl L)) :
          Set (HNNExtension K L L (MulEquiv.refl L))) *
        ((((G.map (HNNExtension.of (φ := MulEquiv.refl L))).map
          (MulAut.conj HNNExtension.t⁻¹).toMonoidHom) : Subgroup _) :
            Set (HNNExtension K L L (MulEquiv.refl L)))) := by
  classical
  obtain ⟨n, φK, hφK, hL_comp⟩ := hL
  have hG_comp := (Group.hasDecidableMem_iff_of_surjective hφK).mp hG
  have hGL_comp := (Group.hasDecidableMem_iff_of_surjective hφK).mp hGL
  have hSGL_comp := (Group.hasDecidableMem_iff_of_surjective hφK).mp hSGL
  obtain ⟨red, hred_comp, hred_eval, hred_pf⟩ :=
    exists_computable_hnnReduce φK L L (MulEquiv.refl L) hL_comp hL_comp id id Computable.id
      Computable.id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨split, hsplit_comp, hsplit_spec⟩ :=
    Group.exists_computable_factor_mul_fg hφK hG hGL
  let bL : FreeGroup (Fin n) → Bool := fun u ↦ decide (φK u ∈ L)
  let bG : FreeGroup (Fin n) → Bool := fun u ↦ decide (φK u ∈ G)
  let bGL : FreeGroup (Fin n) → Bool := fun u ↦ decide (φK u ∈ (G : Set K) * (L : Set K))
  let bSGL : FreeGroup (Fin n) → Bool := fun u ↦
    decide (φK u ∈ (S : Set K) * ((G ⊓ L : Subgroup K) : Set K))
  have hbL : Computable bL := computablePred_iff_computable_decide.mp hL_comp
  have hbG : Computable bG := computablePred_iff_computable_decide.mp hG_comp
  have hbGL : Computable bGL := computablePred_iff_computable_decide.mp hGL_comp
  have hbSGL : Computable bSGL := computablePred_iff_computable_decide.mp hSGL_comp
  let f2 : FreeGroup (Fin n) × (Bool × FreeGroup (Fin n)) × (Bool × FreeGroup (Fin n)) → Bool :=
    fun q ↦ !q.2.1.1 && q.2.2.1 && bL q.2.2.2 && bGL q.1 &&
      bSGL (q.1 * (split q.1)⁻¹) && bG (split q.1 * q.2.1.2 * q.2.2.2)
  have hf2 : Computable f2 := by
    have hq0 := Computable.fst (α := FreeGroup (Fin n))
      (β := (Bool × FreeGroup (Fin n)) × (Bool × FreeGroup (Fin n)))
    have hp1 := Computable.fst.comp (Computable.snd (α := FreeGroup (Fin n))
      (β := (Bool × FreeGroup (Fin n)) × (Bool × FreeGroup (Fin n))))
    have hp2 := Computable.snd.comp (Computable.snd (α := FreeGroup (Fin n))
      (β := (Bool × FreeGroup (Fin n)) × (Bool × FreeGroup (Fin n))))
    exact computable_bool_and
      (computable_bool_and
        (computable_bool_and
          (computable_bool_and
            (computable_bool_and (computable_bool_not (Computable.fst.comp hp1))
              (Computable.fst.comp hp2))
            (hbL.comp (Computable.snd.comp hp2)))
          (hbGL.comp hq0))
        (hbSGL.comp (hq0.mul (hsplit_comp.comp hq0).inv)))
      (hbG.comp (((hsplit_comp.comp hq0).mul (Computable.snd.comp hp1)).mul
        (Computable.snd.comp hp2)))
  let test : HNNWord (Fin n) → Bool := fun w ↦
    match w.2 with | [] => bSGL w.1 | [p₁, p₂] => f2 (w.1, p₁, p₂) | _ => false
  have htest_comp : Computable test :=
    (computable_test_len0_or_2 hbSGL hf2).of_eq fun w ↦ by
      rcases w with ⟨k₀, _ | ⟨p₁, _ | ⟨p₂, _ | _⟩⟩⟩ <;> rfl
  have hcorrect : ∀ w : FreeGroup (Option (Fin n)),
      test (red w) = true ↔ hnnWordHom φK (MulEquiv.refl L) w ∈
        reflMulConj L G S HNNExtension.t⁻¹ := fun w ↦ by
    rw [← hred_eval w]
    have hpf := hred_pf w
    rcases hrw : red w with ⟨k₀, l⟩
    rw [hrw] at hpf
    rw [mem_reflexive_mul_conj_inv_t_iff L G S hSG φK split hsplit_spec k₀ l hpf]
    rcases l with _ | ⟨⟨b₁, k₁⟩, _ | ⟨⟨b₂, k₂⟩, _ | ⟨_, _⟩⟩⟩
    · simp [test, bSGL]
    · simp [test]
    · simp only [test, f2, Bool.and_eq_true, Bool.not_eq_true',
        bL, bG, bGL, bSGL, decide_eq_true_eq, List.cons_ne_nil, false_and, false_or,
        List.cons.injEq, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩
        exact ⟨k₁, k₂, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, h1, h2, h3, h4⟩
      · rintro ⟨_, _, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, h1, h2, h3, h4⟩
        exact ⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩
    · simp [test]
  exact (Group.hasDecidableMem_iff_of_surjective
    (hnnWordHom_surjective φK (MulEquiv.refl L) hφK)).mpr <|
    (Computable.computablePred (p := fun w ↦ test (red w) = true)
      ((htest_comp.comp hred_comp).of_eq fun _ ↦ by simp)).of_eq hcorrect

/-- Symmetric counterpart of `ClaphamEmbedding.hasDecidableMem_mul_conj_inv_t` with `t` in place
of `t⁻¹`: in `K₁ = HNNExtension K L L (MulEquiv.refl L)`, the set `S * (t * G * t⁻¹)` has
decidable membership under the same hypotheses. -/
theorem hasDecidableMem_mul_conj_t {K : Type*} [Group K]
    (L : Subgroup K) [Group.FG L] (hL : Group.HasDecidableMem (L : Set K))
    (G : Subgroup K) (hG : Group.HasDecidableMem (G : Set K))
    (hGL : Group.HasDecidableMem ((G : Set K) * (L : Set K)))
    (S : Subgroup K) (hSG : S ≤ G)
    (hSGL : Group.HasDecidableMem ((S : Set K) * ((G ⊓ L : Subgroup K) : Set K))) :
    Group.HasDecidableMem
      ((S.map (HNNExtension.of (φ := MulEquiv.refl L)) :
          Set (HNNExtension K L L (MulEquiv.refl L))) *
        ((((G.map (HNNExtension.of (φ := MulEquiv.refl L))).map
          (MulAut.conj HNNExtension.t).toMonoidHom) : Subgroup _) :
            Set (HNNExtension K L L (MulEquiv.refl L)))) := by
  let σHom : ReflHNN L →* ReflHNN L :=
    HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ fun a ↦ by
      simpa using HNNExtension.inv_t_mul_of (φ := MulEquiv.refl L) a
  have hσ_idem : σHom.comp σHom = MonoidHom.id _ := by
    apply HNNExtension.hom_ext
    · ext k; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, σHom, HNNExtension.lift_of]
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, σHom, HNNExtension.lift_t, map_inv,
        inv_inv]
  let σ : ReflHNN L ≃* ReflHNN L :=
    { toFun := σHom, invFun := σHom,
      left_inv := fun x ↦ DFunLike.congr_fun hσ_idem x,
      right_inv := fun x ↦ DFunLike.congr_fun hσ_idem x,
      map_mul' := σHom.map_mul }
  have himg := (hasDecidableMem_mul_conj_inv_t L hL G hG hGL S hSG hSGL).of_mulEquiv σ
  have hEq : σ '' reflMulConj L G S HNNExtension.t⁻¹ = reflMulConj L G S HNNExtension.t := by
    ext x
    simp only [reflMulConj, Set.mem_image, Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, _, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨reflOf L s, ⟨s, hs, rfl⟩, HNNExtension.t * reflOf L g * HNNExtension.t⁻¹,
        ⟨reflOf L g, ⟨g, hg, rfl⟩, rfl⟩, by simp [σ, σHom, map_mul, map_inv]⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact ⟨reflOf L s * (HNNExtension.t⁻¹ * reflOf L g * HNNExtension.t),
        ⟨reflOf L s, ⟨s, hs, rfl⟩, HNNExtension.t⁻¹ * reflOf L g * HNNExtension.t,
          ⟨reflOf L g, ⟨g, hg, rfl⟩, by simp⟩, rfl⟩, by simp [σ, σHom, map_mul, map_inv]⟩
  rwa [hEq] at himg

end ReflexiveCoset

end PaperLib.ClaphamEmbedding

end
