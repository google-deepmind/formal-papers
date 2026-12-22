module

public import PaperLib.GroupTheory.Semigroup.PartialTransformation.Basic
public import PaperLib.GroupTheory.Semigroup.MonoidPresentation

import PaperLib.GroupTheory.Semigroup.SymmetricPresentation
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.DedekindFinite
import Mathlib.GroupTheory.Perm.Option

/-!
# Generating Sets, Zero-Fixing Isomorphism, and Ranks of Transformation Monoids

This module constructs the classical three-generator set `{a, b, e}` for the full transformation
monoid `(Function.End (Fin m))ᵐᵒᵖ` and four-generator set `{a, b, e, c}` for the canonical partial
transformation monoid `PaperLib.PartialTransformation (Fin m)` (`3 ≤ m`, in diagram / left-to-right
composition order), proves that their monoid generating ranks equal `3` and `4`, and connects
`PaperLib.PartialTransformation X` to the zero-fixing submonoid `Semigroup.zeroFixSubmonoid`:

1. **Full transformation monoid `(Function.End (Fin m))ᵐᵒᵖ` (`3 ≤ m`)**:
   `PaperLib.Function.End.transGenEval` evaluates `0 ↦ op (swap 0 1)`, `1 ↦ op (finRotate m)`, and
   `2 ↦ op e`, where `e` sends `1 ↦ 0` and fixes all other points. Using Moore's presentation
   (`Equiv.Perm.surjective_lift_mooreEval`) and induction on image deficiency `m - |im α|`, we
   prove `Submonoid.closure (Set.range (transGenEval m hm)) = ⊤` and deduce
   `PaperLib.Function.End.monoidRank_endOp : Monoid.rank (Function.End (Fin m))ᵐᵒᵖ = 3`.
2. **Unit criteria and zero-fixing isomorphism for `PaperLib.PartialTransformation X`**:
   extending `PaperLib.GroupTheory.Semigroup.PartialTransformation.Basic`, we characterize units on
   finite carriers (`PaperLib.PartialTransformation.isUnit_iff_dom_eq_univ_and_ran_eq_univ`,
   `PaperLib.PartialTransformation.isUnit_iff_dom_eq_univ_of_inj`) and construct the canonical
   monoid isomorphism `PaperLib.PartialTransformation.mulEquivZeroFix :
   PaperLib.PartialTransformation X ≃* Semigroup.zeroFixSubmonoid (Option X) none` (together with
   its transport `PaperLib.PartialTransformation.mulEquivZeroFixOfEquiv`).
3. **Partial transformation monoid `PaperLib.PartialTransformation (Fin m)` (`3 ≤ m`)**:
   `PaperLib.PartialTransformation.partialTransGenEval` adjoins `c = partialId {0}ᶜ` to
   `{a, b, e}`, generating `PaperLib.PartialTransformation (Fin m)` and yielding
   `PaperLib.PartialTransformation.monoidRank_partialTransformation :
   Monoid.rank (PaperLib.PartialTransformation (Fin m)) = 4`.
4. **Degree-2 sharpness witnesses**: `Monoid.rank (Function.End (Fin 2))ᵐᵒᵖ = 2`,
   `Monoid.rank (PaperLib.PartialTransformation (Fin 2)) = 3`, and a total non-unit witness in
   `PaperLib.PartialTransformation (Fin 2)`.

## Main declarations

- `PaperLib.Function.End.transCollapse`, `PaperLib.Function.End.transCollapse_def`,
  `PaperLib.Function.End.transCollapse_apply`, `PaperLib.Function.End.transGenEval`,
  `PaperLib.Function.End.transGenEval_def`,
  `PaperLib.Function.End.closure_range_transGenEval_eq_top`,
  `PaperLib.Function.End.monoidRank_endOp`, `PaperLib.Function.End.monoidRank_endOp_fin2`.
- `PaperLib.PartialTransformation.isUnit_iff_dom_eq_univ_and_ran_eq_univ`,
  `PaperLib.PartialTransformation.isUnit_iff_dom_eq_univ_of_inj`,
  `PaperLib.PartialTransformation.mulEquivZeroFix`,
  `PaperLib.PartialTransformation.mulEquivZeroFixOfEquiv`,
  `PaperLib.PartialTransformation.zeroFixSubmonoid_fintype_card`.
- `PaperLib.PartialTransformation.partialTransGenEval`,
  `PaperLib.PartialTransformation.partialTransGenEval_def`,
  `PaperLib.PartialTransformation.closure_range_partialTransGenEval_eq_top`,
  `PaperLib.PartialTransformation.monoidRank_partialTransformation`,
  `PaperLib.PartialTransformation.monoidRank_partialTransformation_fin2`,
  `PaperLib.PartialTransformation.not_isUnit_const_partialTransformation_fin2`.

## References

* Vitor H. Fernandes, Jörg Koppitz, Tiwadee Musunthia, *Presentations for monoids of
  endomorphisms of a star graph*, arXiv:2501.00222 (2025) (source licensed under CC BY 4.0).
-/

public section

open Semigroup (isUnit_endOp_iff_bijective zeroFixSubmonoid zeroFixSubmonoidCongr
  mem_zeroFixSubmonoid_iff)

namespace PaperLib

namespace Function.End

/-! ### 1. Three-Generator Set and Rank of `(Function.End (Fin m))ᵐᵒᵖ` -/

section FullTransformationGeneration

local instance instFiniteMulOpposite {α : Type*} [Finite α] : Finite αᵐᵒᵖ :=
  Finite.of_equiv α MulOpposite.opEquiv

/-- Elementary idempotent transformation `e ∈ (Function.End (Fin m))ᵐᵒᵖ` (`2 ≤ m`) sending
`1 ↦ 0` and fixing every other element of `Fin m`. -/
@[expose] def transCollapse (m : ℕ) (hm : 2 ≤ m) : (Function.End (Fin m))ᵐᵒᵖ :=
  MulOpposite.op fun x : Fin m ↦ if x = ⟨1, by omega⟩ then ⟨0, by omega⟩ else x

/-- Definitional unfolding of `PaperLib.Function.End.transCollapse`. -/
lemma transCollapse_def (m : ℕ) (hm : 2 ≤ m) :
    transCollapse m hm =
      MulOpposite.op (fun x : Fin m ↦ if x = ⟨1, by omega⟩ then ⟨0, by omega⟩ else x) := rfl

@[simp, grind =]
lemma transCollapse_apply (m : ℕ) (hm : 2 ≤ m) (x : Fin m) :
    (transCollapse m hm).unop x = if x = ⟨1, by omega⟩ then ⟨0, by omega⟩ else x := rfl

/-- Standard three-generator evaluation `Fin 3 → (Function.End (Fin m))ᵐᵒᵖ` (`3 ≤ m`) sending
`0 ↦ op (swap 0 1)`, `1 ↦ op (finRotate m)`, and `2 ↦ transCollapse m _`. -/
@[expose] def transGenEval (m : ℕ) (hm : 3 ≤ m) : Fin 3 → (Function.End (Fin m))ᵐᵒᵖ
  | 0 => MulOpposite.op (⇑(Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩) : Function.End (Fin m))
  | 1 => MulOpposite.op (⇑(finRotate m) : Function.End (Fin m))
  | 2 => transCollapse m (by omega)

/-- Definitional expansion of `PaperLib.Function.End.transGenEval`. -/
lemma transGenEval_def (m : ℕ) (hm : 3 ≤ m) (i : Fin 3) :
    transGenEval m hm i = match i with
      | 0 => MulOpposite.op
          (⇑(Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩) : Function.End (Fin m))
      | 1 => MulOpposite.op (⇑(finRotate m) : Function.End (Fin m))
      | 2 => transCollapse m (by omega) := by
  fin_cases i <;> rfl

@[simp, grind =]
lemma transGenEval_zero (m : ℕ) (hm : 3 ≤ m) :
    transGenEval m hm 0 =
      MulOpposite.op (⇑(Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩) : Function.End (Fin m)) :=
  rfl

@[simp, grind =]
lemma transGenEval_one (m : ℕ) (hm : 3 ≤ m) :
    transGenEval m hm 1 = MulOpposite.op (⇑(finRotate m) : Function.End (Fin m)) := rfl

@[simp, grind =]
lemma transGenEval_two (m : ℕ) (hm : 3 ≤ m) :
    transGenEval m hm 2 = transCollapse m (by omega) := rfl

private lemma perm_mem_closure_transGenEval {m : ℕ} (hm : 3 ≤ m) (σ : Equiv.Perm (Fin m)) :
    MulOpposite.op (⇑σ : Function.End (Fin m)) ∈
      Submonoid.closure (Set.range (transGenEval m hm)) := by
  obtain ⟨w, hw⟩ := Equiv.Perm.surjective_lift_mooreEval hm (MulOpposite.op σ)
  have h1 : ∀ u : FreeMonoid (Fin 2),
      FreeMonoid.lift (fun i : Fin 2 ↦ transGenEval m hm i.castSucc) u =
        MulOpposite.op (⇑(FreeMonoid.lift (Equiv.Perm.mooreEval m (by omega)) u).unop :
          Function.End (Fin m)) := by
    intro u
    induction u using FreeMonoid.inductionOn with
    | one => rfl
    | of x =>
      rw [FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
      fin_cases x <;> rfl
    | mul u v ihu ihv =>
      rw [map_mul, map_mul, ihu, ihv]
      rfl
  have hmap : FreeMonoid.lift (fun i : Fin 2 ↦ transGenEval m hm i.castSucc) w =
      MulOpposite.op (⇑σ : Function.End (Fin m)) := by
    rw [h1 w, hw]
    rfl
  have hgen : ∀ u : FreeMonoid (Fin 2),
      FreeMonoid.lift (fun i : Fin 2 ↦ transGenEval m hm i.castSucc) u ∈
        Submonoid.closure (Set.range (transGenEval m hm)) := by
    intro u
    induction u using FreeMonoid.inductionOn with
    | one => exact Submonoid.one_mem _
    | of x =>
      rw [FreeMonoid.lift_eval_of]
      exact Submonoid.subset_closure ⟨x.castSucc, rfl⟩
    | mul u v ihu ihv =>
      rw [map_mul]
      exact Submonoid.mul_mem _ ihu ihv
  rw [← hmap]
  exact hgen w

private lemma exists_perm_zero_one {m : ℕ} (hm : 2 ≤ m) {x y : Fin m} (hxy : x ≠ y) :
    ∃ τ : Equiv.Perm (Fin m), τ ⟨0, by omega⟩ = x ∧ τ ⟨1, by omega⟩ = y := by
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1]
  by_cases hx1 : x = p1
  · subst hx1
    by_cases hy0 : y = p0
    · subst hy0
      exact ⟨Equiv.swap p0 p1, Equiv.swap_apply_left p0 p1, Equiv.swap_apply_right p0 p1⟩
    · have hp0y : p0 ≠ y := Ne.symm hy0
      have h1 : Equiv.swap p1 y p0 = p0 := Equiv.swap_apply_of_ne_of_ne hp01 hp0y
      have h2 : Equiv.swap p0 p1 y = y := Equiv.swap_apply_of_ne_of_ne hp0y.symm hxy.symm
      refine ⟨Equiv.swap p0 p1 * Equiv.swap p1 y, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_left]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, h2]
  · have h1 : Equiv.swap p1 y x = x := Equiv.swap_apply_of_ne_of_ne hx1 hxy
    have h2 : Equiv.swap p0 x p1 = p1 := Equiv.swap_apply_of_ne_of_ne hp01.symm (Ne.symm hx1)
    refine ⟨Equiv.swap p1 y * Equiv.swap p0 x, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, h1]
    · rw [Equiv.Perm.mul_apply, h2, Equiv.swap_apply_left]

private lemma endOp_mem_closure_of_image_card_ge {m : ℕ} (hm : 3 ≤ m) :
    ∀ (k : ℕ) (f : Function.End (Fin m)), m - k ≤ (Finset.univ.image f).card →
      MulOpposite.op f ∈ Submonoid.closure (Set.range (transGenEval m hm))
  | 0, f, hcard => by
    have heq : (Finset.univ.image f).card = Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact le_antisymm (by simpa using Finset.card_le_univ (Finset.univ.image f)) (by omega)
    have huniv : Finset.univ.image f = Finset.univ := Finset.eq_univ_of_card _ heq
    have hsurj : Function.Surjective f := fun y ↦ by
      have hy : y ∈ Finset.univ.image f := by rw [huniv]; exact Finset.mem_univ y
      obtain ⟨x, _, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨x, hxy⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩
    exact perm_mem_closure_transGenEval hm (Equiv.ofBijective f hbij)
  | k + 1, f, hcard => by
    by_cases hinj : Function.Injective f
    · have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
      exact perm_mem_closure_transGenEval hm (Equiv.ofBijective f hbij)
    · obtain ⟨x, y, hfxy, hxy⟩ := Function.not_injective_iff.mp hinj
      obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_zero_one (by omega : 2 ≤ m) hxy
      let f_fn : Fin m → Fin m := f
      let g : Fin m → Fin m := f ∘ τ
      have hg01 : g ⟨0, by omega⟩ = g ⟨1, by omega⟩ := by
        change f (τ ⟨0, by omega⟩) = f (τ ⟨1, by omega⟩)
        rw [hτ0, hτ1, hfxy]
      have himg_g : Finset.univ.image g = Finset.univ.image f_fn := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨τ a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨τ.symm b, by
          change f (τ (τ.symm b)) = z
          simpa using hb⟩⟩
      have hg_not_inj : ¬ Function.Injective g := fun h ↦ by
        have h01 : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := h hg01
        simp at h01
      have hcard_lt : (Finset.univ.image g).card < Fintype.card (Fin m) := by
        by_contra hge; push Not at hge
        have heq : (Finset.univ.image g).card = Fintype.card (Fin m) :=
          le_antisymm (Finset.card_le_univ _) hge
        have huniv : Finset.univ.image g = Finset.univ := Finset.eq_univ_of_card _ heq
        have hsurj : Function.Surjective g := fun z ↦ by
          have hz : z ∈ Finset.univ.image g := by rw [huniv]; exact Finset.mem_univ z
          obtain ⟨a, _, haz⟩ := Finset.mem_image.mp hz
          exact ⟨a, haz⟩
        exact hg_not_inj ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, rfl⟩).1
      have hne_univ : Finset.univ.image g ≠ Finset.univ := fun h ↦ by
        rw [h, Finset.card_univ] at hcard_lt; exact lt_irrefl _ hcard_lt
      have hex : ∃ w : Fin m, w ∉ Finset.univ.image g := by
        by_contra hall; push Not at hall
        apply hne_univ; ext z; simp [hall z]
      obtain ⟨w, hw_not_mem⟩ := hex
      let f' : Fin m → Fin m := fun z ↦ if z = ⟨1, by omega⟩ then w else g z
      have himg_f' : Finset.univ.image f' = insert w (Finset.univ.image g) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, ha⟩; dsimp only [f'] at ha; split_ifs at ha with ha1
          · exact Or.inl ha.symm
          · exact Or.inr ⟨a, ha⟩
        · rintro (hz | ⟨a, ha⟩)
          · subst hz; exact ⟨⟨1, by omega⟩, by simp [f']⟩
          · by_cases ha1 : a = ⟨1, by omega⟩
            · rw [ha1] at ha
              exact ⟨⟨0, by omega⟩, by simp [f', hg01, ha]⟩
            · exact ⟨a, by simp [f', ha1, ha]⟩
      have hcard_f' : (Finset.univ.image f').card = (Finset.univ.image f).card + 1 := by
        rw [himg_f', Finset.card_insert_of_notMem hw_not_mem, himg_g, add_comm]
      let f'_end : Function.End (Fin m) := f'
      let g_end : Function.End (Fin m) := g
      have hf'_mem := endOp_mem_closure_of_image_card_ge hm k f'_end
        (by change m - k ≤ (Finset.univ.image f').card; omega)
      have he_mem : transCollapse m (by omega) ∈
          Submonoid.closure (Set.range (transGenEval m hm)) :=
        Submonoid.subset_closure ⟨2, rfl⟩
      have hprod_eq : transCollapse m (by omega) * MulOpposite.op f'_end = MulOpposite.op g_end :=
        @MulOpposite.unop_injective (Function.End (Fin m)) _ _ (funext fun z ↦ by
          change f' ((transCollapse m (by omega)).unop z) = g z
          rw [transCollapse_apply]
          by_cases hz : z = ⟨1, by omega⟩
          · subst hz
            simp only [↓reduceIte]
            exact hg01
          · simp [f', hz])
      have hτ_inv_mem := perm_mem_closure_transGenEval hm τ⁻¹
      let fτinv : Function.End (Fin m) := ⇑τ⁻¹
      have hf_eq : MulOpposite.op f =
          MulOpposite.op fτinv * (transCollapse m (by omega) * MulOpposite.op f'_end) := by
        rw [hprod_eq]
        exact @MulOpposite.unop_injective (Function.End (Fin m)) _ _ (funext fun z ↦ by
          change f z = f (τ (τ⁻¹ z))
          simp)
      rw [hf_eq]
      exact Submonoid.mul_mem _ hτ_inv_mem (Submonoid.mul_mem _ he_mem hf'_mem)

/-- For every `3 ≤ m`, `{a, b, e}` generates `(Function.End (Fin m))ᵐᵒᵖ`. -/
theorem closure_range_transGenEval_eq_top {m : ℕ} (hm : 3 ≤ m) :
    Submonoid.closure (Set.range (transGenEval m hm)) = ⊤ := by
  rw [Submonoid.eq_top_iff']; intro α
  have h := endOp_mem_closure_of_image_card_ge hm m α.unop (by simp)
  simpa using h

private lemma finiteEndOpFin (m : ℕ) : Finite (Function.End (Fin m))ᵐᵒᵖ :=
  Finite.of_equiv (Fin m → Fin m) (@MulOpposite.opEquiv (Function.End (Fin m)))

private noncomputable def unitsEndOpMulEquivPermOp (m : ℕ) :
    (Function.End (Fin m))ᵐᵒᵖˣ ≃* (Equiv.Perm (Fin m))ᵐᵒᵖ where
  toFun u :=
    let hbij := (isUnit_endOp_iff_bijective (α := u.val.unop)).mp u.isUnit
    MulOpposite.op (Equiv.ofBijective u.val.unop hbij)
  invFun σ :=
    let f : Function.End (Fin m) := ⇑σ.unop
    let g : Function.End (Fin m) := ⇑σ.unop⁻¹
    { val := MulOpposite.op f
      inv := MulOpposite.op g
      val_inv := @MulOpposite.unop_injective (Function.End (Fin m)) _ _
        (funext fun x ↦ Equiv.symm_apply_apply σ.unop x)
      inv_val := @MulOpposite.unop_injective (Function.End (Fin m)) _ _
        (funext fun x ↦ Equiv.apply_symm_apply σ.unop x) }
  left_inv _ := Units.ext (@MulOpposite.unop_injective (Function.End (Fin m)) _ _ rfl)
  right_inv _ := MulOpposite.unop_injective.{0} (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := MulOpposite.unop_injective.{0} (Equiv.ext fun _ ↦ rfl)

private lemma rank_endOp_ge_three {m : ℕ} (hm : 3 ≤ m)
    (S : Finset (Function.End (Fin m))ᵐᵒᵖ)
    (hS : Submonoid.closure (S : Set (Function.End (Fin m))ᵐᵒᵖ) = ⊤) :
    3 ≤ S.card := by
  classical
  have _ : Finite (Function.End (Fin m))ᵐᵒᵖ := finiteEndOpFin m
  let Su : Finset (Function.End (Fin m))ᵐᵒᵖˣ :=
    S.attach.biUnion fun s ↦ if hu : IsUnit s.val then {hu.unit} else ∅
  have hSu_gen : Submonoid.closure (Su : Set (Function.End (Fin m))ᵐᵒᵖˣ) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro u
    have hu_mem : (u : (Function.End (Fin m))ᵐᵒᵖ) ∈
        Submonoid.closure (S : Set (Function.End (Fin m))ᵐᵒᵖ) := by
      rw [hS]; trivial
    have hgen : ∀ x : (Function.End (Fin m))ᵐᵒᵖ,
        x ∈ Submonoid.closure (S : Set (Function.End (Fin m))ᵐᵒᵖ) →
        ∀ hxu : IsUnit x,
          hxu.unit ∈ Submonoid.closure (Su : Set (Function.End (Fin m))ᵐᵒᵖˣ) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        intro hyu
        refine Submonoid.subset_closure ?_
        simp only [Finset.mem_coe, Su, Finset.mem_biUnion, Finset.mem_attach, true_and]
        exact ⟨⟨y, hy⟩, by simp [hyu]⟩
      | one =>
        intro h1u
        have h1 : h1u.unit = 1 := Units.ext rfl
        rw [h1]; exact Submonoid.one_mem _
      | mul a b _ _ iha ihb =>
        intro habu
        have hau : IsUnit a := isUnit_of_mul_isUnit_left habu
        have hbu : IsUnit b := isUnit_of_mul_isUnit_right habu
        have hmul : habu.unit = hau.unit * hbu.unit := Units.ext rfl
        rw [hmul]; exact Submonoid.mul_mem _ (iha hau) (ihb hbu)
    have heq : u = u.isUnit.unit := Units.ext rfl
    rw [heq]; exact hgen u.val hu_mem u.isUnit
  have hrank_u : Monoid.rank (Function.End (Fin m))ᵐᵒᵖˣ = 2 :=
    (Monoid.rank_congr (unitsEndOpMulEquivPermOp m)).trans (Equiv.Perm.monoidRank_perm_op hm)
  have h2 : 2 ≤ Su.card := hrank_u ▸ Monoid.rank_le hSu_gen
  have hnot_all_units : ¬ ∀ s ∈ S, IsUnit s := by
    intro hall
    have htop_u : ∀ x : (Function.End (Fin m))ᵐᵒᵖ, IsUnit x := by
      intro x
      have hx : x ∈ Submonoid.closure (S : Set (Function.End (Fin m))ᵐᵒᵖ) := by rw [hS]; trivial
      induction hx using Submonoid.closure_induction with
      | mem y hy => exact hall y hy
      | one => exact isUnit_one
      | mul a b _ _ iha ihb => exact iha.mul ihb
    let c0 : Function.End (Fin m) := fun _ ↦ ⟨0, by omega⟩
    have hconst_u : Function.Bijective c0 :=
      (isUnit_endOp_iff_bijective (α := c0)).mp (htop_u (MulOpposite.op c0))
    have h01 : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := hconst_u.1 rfl
    simp at h01
  push Not at hnot_all_units
  obtain ⟨s₀, hs₀S, hs₀_nu⟩ := hnot_all_units
  have hstrict : Su.card < S.card := by
    have hsub : Su.image (Units.val : (Function.End (Fin m))ᵐᵒᵖˣ → _) ⊂ S := by
      refine ⟨fun x hx ↦ ?_, fun hsub' ↦ hs₀_nu ?_⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        simp only [Su, Finset.mem_biUnion, Finset.mem_attach, true_and] at hu
        obtain ⟨s, hs⟩ := hu; split_ifs at hs with hiu
        · rw [Finset.mem_singleton] at hs; exact hs ▸ s.property
        · simp at hs
      · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp (hsub' hs₀S)
        exact hu_eq ▸ u.isUnit
    calc Su.card = (Su.image (Units.val : (Function.End (Fin m))ᵐᵒᵖˣ → _)).card :=
          (Finset.card_image_of_injective _ Units.val_injective).symm
      _ < S.card := Finset.card_lt_card hsub
  omega

/-- For every `3 ≤ m`, the monoid generating rank of `(Function.End (Fin m))ᵐᵒᵖ` is `3`. -/
theorem monoidRank_endOp {m : ℕ} (hm : 3 ≤ m) :
    Monoid.rank (Function.End (Fin m))ᵐᵒᵖ = 3 := by
  have _ : Finite (Function.End (Fin m))ᵐᵒᵖ := finiteEndOpFin m
  have hle : Monoid.rank (Function.End (Fin m))ᵐᵒᵖ ≤ 3 := by
    simpa only [Fintype.card_fin] using
      Monoid.rank_le_card_of_closure_range (closure_range_transGenEval_eq_top hm)
  have hge : 3 ≤ Monoid.rank (Function.End (Fin m))ᵐᵒᵖ :=
    Monoid.le_rank_iff.mpr (rank_endOp_ge_three hm)
  omega

/-- Sharpness witness at `m = 2`: `Monoid.rank (Function.End (Fin 2))ᵐᵒᵖ = 2`. -/
theorem monoidRank_endOp_fin2 : Monoid.rank (Function.End (Fin 2))ᵐᵒᵖ = 2 := by
  classical
  have _ : Finite (Function.End (Fin 2))ᵐᵒᵖ := finiteEndOpFin 2
  let a : (Function.End (Fin 2))ᵐᵒᵖ :=
    MulOpposite.op (⇑(Equiv.swap (0 : Fin 2) 1) : Function.End (Fin 2))
  let e : (Function.End (Fin 2))ᵐᵒᵖ := transCollapse 2 le_rfl
  have hcl : Submonoid.closure ({a, e} : Set (Function.End (Fin 2))ᵐᵒᵖ) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro x
    have ha : a ∈ Submonoid.closure ({a, e} : Set _) := Submonoid.subset_closure (by simp)
    have he : e ∈ Submonoid.closure ({a, e} : Set _) := Submonoid.subset_closure (by simp)
    obtain ⟨v0, hv0⟩ : ∃ v : Fin 2, x.unop 0 = v := ⟨_, rfl⟩
    obtain ⟨v1, hv1⟩ : ∃ v : Fin 2, x.unop 1 = v := ⟨_, rfl⟩
    fin_cases v0 <;> fin_cases v1
    · have hx : x = e := @MulOpposite.unop_injective (Function.End (Fin 2)) _ _ (funext fun i ↦ by
        fin_cases i
        · exact hv0
        · exact hv1)
      rwa [hx]
    · have hx : x = 1 := @MulOpposite.unop_injective (Function.End (Fin 2)) _ _ (funext fun i ↦ by
        fin_cases i
        · exact hv0
        · exact hv1)
      rw [hx]; exact Submonoid.one_mem _
    · have hx : x = a := @MulOpposite.unop_injective (Function.End (Fin 2)) _ _ (funext fun i ↦ by
        fin_cases i
        · exact hv0
        · exact hv1)
      rwa [hx]
    · have hx : x = e * a :=
        @MulOpposite.unop_injective (Function.End (Fin 2)) _ _ (funext fun i ↦ by
          fin_cases i
          · exact hv0
          · exact hv1)
      rw [hx]; exact Submonoid.mul_mem _ he ha
  have hle : Monoid.rank (Function.End (Fin 2))ᵐᵒᵖ ≤ 2 := by
    have hcard : ({a, e} : Finset (Function.End (Fin 2))ᵐᵒᵖ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    exact (Monoid.rank_le
      (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hcl)).trans hcard
  have hge : 2 ≤ Monoid.rank (Function.End (Fin 2))ᵐᵒᵖ := by
    refine Monoid.two_le_rank_of_not_commute (x := a) (y := e) fun h ↦ ?_
    have h0 := congrArg (fun z : (Function.End (Fin 2))ᵐᵒᵖ ↦ z.unop 0) h
    have ha0 : a.unop 0 = 1 := rfl
    have he0 : e.unop 0 = 0 := transCollapse_apply 2 le_rfl 0
    have he1 : e.unop 1 = 0 := transCollapse_apply 2 le_rfl 1
    change e.unop (a.unop 0) = a.unop (e.unop 0) at h0
    rw [ha0, he1, he0, ha0] at h0
    exact absurd h0 (by decide)
  omega

end FullTransformationGeneration

end Function.End

namespace PartialTransformation

/-! ### 2. Unit Criteria and Zero-Fixing Isomorphism on `PartialTransformation X` -/

section UnitAndZeroFix

/-- When `X` is finite, `α : PartialTransformation X` is a unit iff both `α.dom = Set.univ` and
`α.ran = Set.univ`. -/
theorem isUnit_iff_dom_eq_univ_and_ran_eq_univ {X : Type*} [Finite X]
    {α : PartialTransformation X} :
    IsUnit α ↔ α.dom = Set.univ ∧ α.ran = Set.univ := by
  classical
  let _ := Fintype.ofFinite X
  rw [isUnit_iff_exists_equiv]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨dom_ofEndOp _, ?_⟩
    ext y; simp only [Set.mem_univ, iff_true, mem_ran_iff, ofEndOp_apply, Option.some.injEq]
    exact ⟨σ.symm y, Equiv.apply_symm_apply σ y⟩
  · rintro ⟨hdom, hran⟩
    have htot : ∀ x : X, ∃ y : X, α x = some y := fun x ↦
      mem_dom_iff.mp (hdom ▸ Set.mem_univ x)
    let f : X → X := fun x ↦ (htot x).choose
    have hf : ∀ x : X, α x = some (f x) := fun x ↦ (htot x).choose_spec
    have hsurj : Function.Surjective f := fun y ↦ by
      obtain ⟨x, hx⟩ := mem_ran_iff.mp (hran ▸ Set.mem_univ y)
      rw [hf x, Option.some.injEq] at hx
      exact ⟨x, hx⟩
    let σ : Equiv.Perm X :=
      Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩)
    refine ⟨σ, ext_apply fun x ↦ ?_⟩
    rw [ofEndOp_apply, hf x]
    rfl

/-- When `X` is finite and `α : PartialTransformation X` is injective on its domain, `α` is a
unit iff `α.dom = Set.univ`. -/
theorem isUnit_iff_dom_eq_univ_of_inj {X : Type*} [Finite X] {α : PartialTransformation X}
    (hinj : ∀ x₁ x₂ y : X, α x₁ = some y → α x₂ = some y → x₁ = x₂) :
    IsUnit α ↔ α.dom = Set.univ := by
  classical
  rw [isUnit_iff_exists_equiv]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    exact dom_ofEndOp _
  · intro hdom
    have htot : ∀ x : X, ∃ y : X, α x = some y := fun x ↦
      mem_dom_iff.mp (hdom ▸ Set.mem_univ x)
    let f : X → X := fun x ↦ (htot x).choose
    have hf : ∀ x : X, α x = some (f x) := fun x ↦ (htot x).choose_spec
    have hinj_f : Function.Injective f := fun x₁ x₂ h ↦
      hinj x₁ x₂ (f x₁) (hf x₁) (h ▸ hf x₂)
    let σ : Equiv.Perm X :=
      Equiv.ofBijective f ((Finite.injective_iff_bijective (f := f)).mp hinj_f)
    refine ⟨σ, ext_apply fun x ↦ ?_⟩
    rw [ofEndOp_apply, hf x]
    rfl

/-- Canonical monoid isomorphism identifying `PartialTransformation X` with the zero-fixing
submonoid `Semigroup.zeroFixSubmonoid (Option X) none`. -/
@[expose] def mulEquivZeroFix {X : Type*} :
    PartialTransformation X ≃* zeroFixSubmonoid (Option X) none where
  toFun α := ⟨MulOpposite.op (fun o ↦ o.bind α), rfl⟩
  invFun β := ⟨fun x ↦ β.val.unop (some x)⟩
  left_inv α := ext_apply fun _ ↦ rfl
  right_inv β := Subtype.ext (MulOpposite.unop_injective (funext fun o ↦ by
    cases o with
    | none => exact (mem_zeroFixSubmonoid_iff.mp β.property).symm
    | some _ => rfl))
  map_mul' α β := Subtype.ext (MulOpposite.unop_injective (funext fun o ↦ by
    cases o with
    | none => rfl
    | some x =>
      change (α * β) x = (α x).bind β
      exact mul_apply α β x))

@[simp, grind =]
lemma mulEquivZeroFix_apply_unop_none {X : Type*} (α : PartialTransformation X) :
    (mulEquivZeroFix α).val.unop none = none := rfl

@[simp, grind =]
lemma mulEquivZeroFix_apply_unop_some {X : Type*} (α : PartialTransformation X) (x : X) :
    (mulEquivZeroFix α).val.unop (some x) = α x := rfl

@[simp, grind =]
lemma mulEquivZeroFix_symm_apply {X : Type*}
    (β : zeroFixSubmonoid (Option X) none) (x : X) :
    mulEquivZeroFix.symm β x = β.val.unop (some x) := rfl

/-- Transported monoid isomorphism `PartialTransformation X ≃* Semigroup.zeroFixSubmonoid Y y₀`
induced by any bijection `e : Option X ≃ Y` sending `none ↦ y₀`. -/
@[expose] def mulEquivZeroFixOfEquiv {X Y : Type*} {y₀ : Y} (e : Option X ≃ Y)
    (he : e none = y₀) : PartialTransformation X ≃* zeroFixSubmonoid Y y₀ :=
  mulEquivZeroFix.trans (zeroFixSubmonoidCongr e he)

@[simp, grind =]
lemma mulEquivZeroFixOfEquiv_apply_unop_base {X Y : Type*} {y₀ : Y} (e : Option X ≃ Y)
    (he : e none = y₀) (α : PartialTransformation X) :
    (mulEquivZeroFixOfEquiv e he α).val.unop y₀ = y₀ :=
  mem_zeroFixSubmonoid_iff.mp (mulEquivZeroFixOfEquiv e he α).property

/-- Cardinality of the zero-fixing submonoid of total transformations on `Fin (m + 1)` fixing `0`:
`Fintype.card (Semigroup.zeroFixSubmonoid (Fin (m + 1)) 0) = (m + 1) ^ m`. -/
theorem zeroFixSubmonoid_fintype_card (m : ℕ) :
    Fintype.card (zeroFixSubmonoid (Fin (m + 1)) 0) = (m + 1) ^ m := by
  let e : Option (Fin m) ≃ Fin (m + 1) :=
    { toFun := fun o ↦ o.elim 0 Fin.succ
      invFun := Fin.cases none some
      left_inv := fun o ↦ by cases o <;> simp
      right_inv := fun i ↦ by induction i using Fin.cases <;> simp }
  have hiso : PartialTransformation (Fin m) ≃* zeroFixSubmonoid (Fin (m + 1)) 0 :=
    mulEquivZeroFixOfEquiv e rfl
  rw [Fintype.card_congr hiso.symm.toEquiv, card_partialTransformation, Fintype.card_fin]

end UnitAndZeroFix

/-! ### 3. Four-Generator Set and Rank of `PartialTransformation (Fin m)` -/

section PartialTransformationGeneration

/-- Standard four-generator evaluation `Fin 4 → PartialTransformation (Fin m)` (`3 ≤ m`) sending
`0 ↦ ofEndOp (op (swap 0 1))`, `1 ↦ ofEndOp (op (finRotate m))`,
`2 ↦ ofEndOp (transCollapse m _)`, and `3 ↦ partialId {⟨0, _⟩}ᶜ`. -/
@[expose] noncomputable def partialTransGenEval (m : ℕ) (hm : 3 ≤ m) :
    Fin 4 → PartialTransformation (Fin m)
  | 0 => ofEndOp (Function.End.transGenEval m hm 0)
  | 1 => ofEndOp (Function.End.transGenEval m hm 1)
  | 2 => ofEndOp (Function.End.transGenEval m hm 2)
  | 3 => partialId ({⟨0, by omega⟩}ᶜ : Set (Fin m))

/-- Definitional expansion of `PaperLib.PartialTransformation.partialTransGenEval`. -/
lemma partialTransGenEval_def (m : ℕ) (hm : 3 ≤ m) (i : Fin 4) :
    partialTransGenEval m hm i = match i with
      | 0 => ofEndOp (Function.End.transGenEval m hm 0)
      | 1 => ofEndOp (Function.End.transGenEval m hm 1)
      | 2 => ofEndOp (Function.End.transGenEval m hm 2)
      | 3 => partialId ({⟨0, by omega⟩}ᶜ : Set (Fin m)) := by
  fin_cases i <;> rfl

@[simp, grind =]
lemma partialTransGenEval_zero (m : ℕ) (hm : 3 ≤ m) :
    partialTransGenEval m hm 0 = ofEndOp (Function.End.transGenEval m hm 0) := rfl

@[simp, grind =]
lemma partialTransGenEval_one (m : ℕ) (hm : 3 ≤ m) :
    partialTransGenEval m hm 1 = ofEndOp (Function.End.transGenEval m hm 1) := rfl

@[simp, grind =]
lemma partialTransGenEval_two (m : ℕ) (hm : 3 ≤ m) :
    partialTransGenEval m hm 2 = ofEndOp (Function.End.transGenEval m hm 2) := rfl

@[simp, grind =]
lemma partialTransGenEval_three (m : ℕ) (hm : 3 ≤ m) :
    partialTransGenEval m hm 3 = partialId ({⟨0, by omega⟩}ᶜ : Set (Fin m)) := rfl

private lemma ofEndOp_mem_closure_partialTransGenEval {m : ℕ} (hm : 3 ≤ m)
    (α : (Function.End (Fin m))ᵐᵒᵖ) :
    ofEndOp α ∈ Submonoid.closure (Set.range (partialTransGenEval m hm)) := by
  have hcl := Function.End.closure_range_transGenEval_eq_top hm
  have hmem : α ∈ Submonoid.closure (Set.range (Function.End.transGenEval m hm)) := by
    rw [hcl]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hi : partialTransGenEval m hm i.castSucc =
        ofEndOp (Function.End.transGenEval m hm i) := by
      fin_cases i <;> rfl
    exact hi ▸ Submonoid.subset_closure ⟨i.castSucc, rfl⟩
  | one =>
    rw [map_one]
    exact Submonoid.one_mem _
  | mul a b _ _ iha ihb =>
    rw [map_mul]
    exact Submonoid.mul_mem _ iha ihb

private lemma partialId_compl_singleton_mem_closure {m : ℕ} (hm : 3 ≤ m) (x₀ : Fin m) :
    partialId ({x₀}ᶜ : Set (Fin m)) ∈
      Submonoid.closure (Set.range (partialTransGenEval m hm)) := by
  let τ : Equiv.Perm (Fin m) := Equiv.swap x₀ ⟨0, by omega⟩
  let fτ : Function.End (Fin m) := ⇑τ
  have hτ : ofEndOp (MulOpposite.op fτ) ∈
      Submonoid.closure (Set.range (partialTransGenEval m hm)) :=
    ofEndOp_mem_closure_partialTransGenEval hm _
  have hc : partialId ({⟨0, by omega⟩}ᶜ : Set (Fin m)) ∈
      Submonoid.closure (Set.range (partialTransGenEval m hm)) :=
    Submonoid.subset_closure ⟨3, rfl⟩
  have heq : partialId ({x₀}ᶜ : Set (Fin m)) =
      ofEndOp (MulOpposite.op fτ) *
        partialId ({⟨0, by omega⟩}ᶜ : Set (Fin m)) *
        ofEndOp (MulOpposite.op fτ) := by
    refine ext_apply fun a ↦ ?_
    rw [mul_apply, mul_apply, ofEndOp_apply, Option.bind_some]
    by_cases hax : a = x₀
    · subst hax
      have h0 : (MulOpposite.op fτ).unop a = ⟨0, by omega⟩ :=
        Equiv.swap_apply_left a ⟨0, by omega⟩
      have hnot : (MulOpposite.op fτ).unop a ∉ ({⟨0, by omega⟩}ᶜ : Set (Fin m)) := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not]
        exact h0
      rw [partialId_apply_of_not_mem (by simp), partialId_apply_of_not_mem hnot, Option.bind_none]
    · have hne0 : (MulOpposite.op fτ).unop a ≠ ⟨0, by omega⟩ := by
        change Equiv.swap x₀ ⟨0, by omega⟩ a ≠ ⟨0, by omega⟩
        intro h0
        apply hax
        calc a = Equiv.swap x₀ ⟨0, by omega⟩ (Equiv.swap x₀ ⟨0, by omega⟩ a) :=
              (Equiv.swap_apply_self x₀ ⟨0, by omega⟩ a).symm
          _ = Equiv.swap x₀ ⟨0, by omega⟩ ⟨0, by omega⟩ := congrArg _ h0
          _ = x₀ := Equiv.swap_apply_right x₀ ⟨0, by omega⟩
      have hmem0 : (MulOpposite.op fτ).unop a ∈ ({⟨0, by omega⟩}ᶜ : Set (Fin m)) := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact hne0
      rw [partialId_apply_of_mem (by simp [hax]), partialId_apply_of_mem hmem0,
        Option.bind_some, ofEndOp_apply]
      congr 1
      exact (Equiv.swap_apply_self x₀ ⟨0, by omega⟩ a).symm
  rw [heq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hτ hc) hτ

private lemma partialId_mem_closure_of_compl_card {m : ℕ} (hm : 3 ≤ m) :
    ∀ (k : ℕ) (S : Finset (Fin m)), (Finset.univ \ S).card ≤ k →
      partialId (S : Set (Fin m)) ∈ Submonoid.closure (Set.range (partialTransGenEval m hm))
  | 0, S, hcard => by
    have hdiff : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hS : (S : Set (Fin m)) = Set.univ := by
      ext x; simp only [Finset.mem_coe, Set.mem_univ, iff_true]
      by_contra hx; have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hdiff] at this; simp at this
    rw [hS, partialId_univ]; exact Submonoid.one_mem _
  | k + 1, S, hcard => by
    by_cases h0 : (Finset.univ \ S).card = 0
    · exact partialId_mem_closure_of_compl_card hm 0 S (by omega)
    · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [Finset.mem_sdiff] at hx₀
      let S' : Finset (Fin m) := insert x₀ S
      have hcard' : (Finset.univ \ S').card ≤ k := by
        have hsub : Finset.univ \ S' = (Finset.univ \ S).erase x₀ := by
          ext x; simp [S']
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx₀)]
        omega
      have hS_eq : (S : Set (Fin m)) = (S' : Set (Fin m)) ∩ ({x₀}ᶜ : Set (Fin m)) := by
        ext x; simp only [S', Finset.coe_insert, Set.mem_insert_iff, Set.mem_inter_iff,
          Finset.mem_coe, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ ⟨Or.inr hx, fun h ↦ hx₀.2 (h ▸ hx)⟩,
          fun ⟨hx, hne⟩ ↦ hx.resolve_left hne⟩
      rw [hS_eq, ← partialId_mul_partialId]
      exact Submonoid.mul_mem _
        (partialId_mem_closure_of_compl_card hm k S' hcard')
        (partialId_compl_singleton_mem_closure hm x₀)

/-- For every `3 ≤ m`, `{a, b, e, c}` generates `PartialTransformation (Fin m)`. -/
theorem closure_range_partialTransGenEval_eq_top {m : ℕ} (hm : 3 ≤ m) :
    Submonoid.closure (Set.range (partialTransGenEval m hm)) = ⊤ := by
  classical
  rw [Submonoid.eq_top_iff']; intro α
  let S : Finset (Fin m) := Finset.univ.filter fun x ↦ x ∈ α.dom
  let f : Function.End (Fin m) := fun x ↦
    if hx : x ∈ α.dom then (mem_dom_iff.mp hx).choose else ⟨0, by omega⟩
  have hα_eq : α = partialId (S : Set (Fin m)) * ofEndOp (MulOpposite.op f) := by
    refine ext_apply fun x ↦ ?_
    rw [mul_apply]
    by_cases hx : x ∈ α.dom
    · have hxS : x ∈ (S : Set (Fin m)) :=
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      rw [partialId_apply_of_mem hxS, Option.bind_some, ofEndOp_apply]
      change α x = some (f x)
      simp only [f, hx, ↓reduceDIte]
      exact (mem_dom_iff.mp hx).choose_spec
    · have hxS : x ∉ (S : Set (Fin m)) := fun h ↦
        hx (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
      rw [partialId_apply_of_not_mem hxS, Option.bind_none]
      by_contra hne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      exact hx (mem_dom_iff.mpr ⟨y, hy⟩)
  have hcardS : (Finset.univ \ S).card ≤ m :=
    (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  rw [hα_eq]
  exact Submonoid.mul_mem _
    (partialId_mem_closure_of_compl_card hm m S hcardS)
    (ofEndOp_mem_closure_partialTransGenEval hm _)

private noncomputable def unitsPartialTransMulEquivPermOp (m : ℕ) :
    (PartialTransformation (Fin m))ˣ ≃* (Equiv.Perm (Fin m))ᵐᵒᵖ where
  toFun u :=
    let h := (isUnit_iff_exists_equiv.mp u.isUnit)
    MulOpposite.op h.choose
  invFun σ :=
    let f : Function.End (Fin m) := ⇑σ.unop
    let g : Function.End (Fin m) := ⇑σ.unop⁻¹
    { val := ofEndOp (MulOpposite.op f)
      inv := ofEndOp (MulOpposite.op g)
      val_inv := by
        have h : MulOpposite.op f * MulOpposite.op g = 1 :=
          @MulOpposite.unop_injective (Function.End (Fin m)) _ _
            (funext fun x ↦ Equiv.symm_apply_apply σ.unop x)
        rw [← map_mul, h, map_one]
      inv_val := by
        have h : MulOpposite.op g * MulOpposite.op f = 1 :=
          @MulOpposite.unop_injective (Function.End (Fin m)) _ _
            (funext fun x ↦ Equiv.apply_symm_apply σ.unop x)
        rw [← map_mul, h, map_one] }
  left_inv u := Units.ext (isUnit_iff_exists_equiv.mp u.isUnit).choose_spec.symm
  right_inv σ := MulOpposite.unop_injective.{0} (Equiv.ext fun x ↦ by
    let f : Function.End (Fin m) := ⇑σ.unop
    have h := isUnit_iff_exists_equiv.mp (isUnit_iff_exists_equiv.mpr ⟨σ.unop, rfl⟩)
    let g : Function.End (Fin m) := ⇑h.choose
    have hspec : ofEndOp (MulOpposite.op f) = ofEndOp (MulOpposite.op g) := h.choose_spec
    have h1 := congrArg (fun α : PartialTransformation (Fin m) ↦ α x) hspec
    simp only [ofEndOp_apply, Option.some.injEq] at h1
    exact h1.symm)
  map_mul' u v := MulOpposite.unop_injective.{0} (Equiv.ext fun x ↦ by
    have hu := isUnit_iff_exists_equiv.mp u.isUnit
    have hv := isUnit_iff_exists_equiv.mp v.isUnit
    have huv := isUnit_iff_exists_equiv.mp (u.isUnit.mul v.isUnit)
    let fu : Function.End (Fin m) := ⇑hu.choose
    let fv : Function.End (Fin m) := ⇑hv.choose
    let fuv : Function.End (Fin m) := ⇑huv.choose
    let fprod : Function.End (Fin m) := ⇑(hv.choose * hu.choose)
    have hprod : ofEndOp (MulOpposite.op fuv) = ofEndOp (MulOpposite.op fprod) :=
      calc ofEndOp (MulOpposite.op fuv)
          = u.val * v.val := huv.choose_spec.symm
        _ = ofEndOp (MulOpposite.op fu) * ofEndOp (MulOpposite.op fv) := by
            rw [hu.choose_spec, hv.choose_spec]
        _ = ofEndOp (MulOpposite.op fu * MulOpposite.op fv) := (map_mul _ _ _).symm
        _ = ofEndOp (MulOpposite.op fprod) := rfl
    have h1 := congrArg (fun α : PartialTransformation (Fin m) ↦ α x) hprod
    simp only [ofEndOp_apply, Option.some.injEq] at h1
    exact h1)

private lemma isUnit_of_isUnit_mul_of_dom_eq_univ {m : ℕ}
    {α β : PartialTransformation (Fin m)} (hα : IsUnit α) (hαβ : (α * β).dom = Set.univ) :
    β.dom = Set.univ := by
  obtain ⟨σ, rfl⟩ := isUnit_iff_exists_equiv.mp hα
  ext y; simp only [Set.mem_univ, iff_true]
  have hx : σ⁻¹ y ∈ (ofEndOp (MulOpposite.op (⇑σ : Function.End (Fin m))) * β).dom :=
    hαβ ▸ Set.mem_univ (σ⁻¹ y)
  obtain ⟨z, hz⟩ := mem_dom_iff.mp hx
  rw [mul_apply, ofEndOp_apply, Option.bind_some] at hz
  change β (σ (σ⁻¹ y)) = some z at hz
  have hy : σ (σ⁻¹ y) = y := Equiv.apply_symm_apply σ y
  rw [hy] at hz
  exact mem_dom_iff.mpr ⟨z, hz⟩

private lemma rank_partialTransformation_ge {m r : ℕ} (hm : 2 ≤ m)
    (hr : Monoid.rank (Equiv.Perm (Fin m))ᵐᵒᵖ = r)
    (S : Finset (PartialTransformation (Fin m)))
    (hS : Submonoid.closure (S : Set (PartialTransformation (Fin m))) = ⊤) :
    r + 2 ≤ S.card := by
  classical
  let Su : Finset (PartialTransformation (Fin m))ˣ :=
    S.attach.biUnion fun s ↦ if hu : IsUnit s.val then {hu.unit} else ∅
  have hSu_gen : Submonoid.closure (Su : Set (PartialTransformation (Fin m))ˣ) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro u
    have hu_mem : (u : PartialTransformation (Fin m)) ∈
        Submonoid.closure (S : Set (PartialTransformation (Fin m))) := by
      rw [hS]; trivial
    have hgen : ∀ x : PartialTransformation (Fin m),
        x ∈ Submonoid.closure (S : Set (PartialTransformation (Fin m))) →
        ∀ hxu : IsUnit x,
          hxu.unit ∈ Submonoid.closure (Su : Set (PartialTransformation (Fin m))ˣ) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        intro hyu
        refine Submonoid.subset_closure ?_
        simp only [Finset.mem_coe, Su, Finset.mem_biUnion, Finset.mem_attach, true_and]
        exact ⟨⟨y, hy⟩, by simp [hyu]⟩
      | one =>
        intro h1u
        have h1 : h1u.unit = 1 := Units.ext rfl
        rw [h1]; exact Submonoid.one_mem _
      | mul a b _ _ iha ihb =>
        intro habu
        have hau : IsUnit a := isUnit_of_mul_isUnit_left habu
        have hbu : IsUnit b := isUnit_of_mul_isUnit_right habu
        have hmul : habu.unit = hau.unit * hbu.unit := Units.ext rfl
        rw [hmul]; exact Submonoid.mul_mem _ (iha hau) (ihb hbu)
    have heq : u = u.isUnit.unit := Units.ext rfl
    rw [heq]; exact hgen u.val hu_mem u.isUnit
  have hrank_u : Monoid.rank (PartialTransformation (Fin m))ˣ = r :=
    (Monoid.rank_congr (unitsPartialTransMulEquivPermOp m)).trans hr
  have hSu_ge : r ≤ Su.card := hrank_u ▸ Monoid.rank_le hSu_gen
  let SuVal : Finset (PartialTransformation (Fin m)) :=
    Su.image (Units.val : (PartialTransformation (Fin m))ˣ → _)
  have hSuVal_sub : SuVal ⊆ S := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    simp only [Su, Finset.mem_biUnion, Finset.mem_attach, true_and] at hu
    obtain ⟨s, hs⟩ := hu; split_ifs at hs with hiu
    · rw [Finset.mem_singleton] at hs; exact hs ▸ s.property
    · simp at hs
  have hSuVal_card : SuVal.card = Su.card :=
    Finset.card_image_of_injective _ Units.val_injective
  have hex_tot_nu : ∃ s₁ ∈ S, s₁.dom = Set.univ ∧ ¬ IsUnit s₁ := by
    by_contra hall; push Not at hall
    have himp : ∀ x : PartialTransformation (Fin m),
        x ∈ Submonoid.closure (S : Set (PartialTransformation (Fin m))) →
        x.dom = Set.univ → IsUnit x := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy => exact hall y hy
      | one => intro _; exact isUnit_one
      | mul a b _ _ iha ihb =>
        intro habd
        have had : a.dom = Set.univ := Set.eq_univ_of_subset (dom_mul_subset a b) habd
        have hau : IsUnit a := iha had
        have hbd : b.dom = Set.univ := isUnit_of_isUnit_mul_of_dom_eq_univ hau habd
        exact hau.mul (ihb hbd)
    let e₀ : PartialTransformation (Fin m) := ofEndOp (Function.End.transCollapse m hm)
    have he₀_mem : e₀ ∈ Submonoid.closure (S : Set (PartialTransformation (Fin m))) := by
      rw [hS]; trivial
    have he₀_u := himp e₀ he₀_mem (dom_ofEndOp _)
    obtain ⟨σ, hσ⟩ := isUnit_iff_exists_equiv.mp he₀_u
    have h0 := congrArg (fun α : PartialTransformation (Fin m) ↦ α ⟨0, by omega⟩) hσ
    have h1 := congrArg (fun α : PartialTransformation (Fin m) ↦ α ⟨1, by omega⟩) hσ
    simp only [e₀, ofEndOp_apply, Function.End.transCollapse_apply, Option.some.injEq] at h0 h1
    have h0ne1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp only [h0ne1, ↓reduceIte] at h0
    simp only [↓reduceIte] at h1
    change ⟨0, by omega⟩ = σ ⟨0, by omega⟩ at h0
    change ⟨0, by omega⟩ = σ ⟨1, by omega⟩ at h1
    have h01_eq : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := σ.injective (h0.symm.trans h1)
    simp at h01_eq
  have hex_part : ∃ s₂ ∈ S, s₂.dom ≠ Set.univ := by
    by_contra hall; push Not at hall
    have himp : ∀ x : PartialTransformation (Fin m),
        x ∈ Submonoid.closure (S : Set (PartialTransformation (Fin m))) →
        x.dom = Set.univ := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy => exact hall y hy
      | one => exact dom_one
      | mul a b _ _ iha ihb =>
        ext z; simp only [Set.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := mem_dom_iff.mp (iha ▸ Set.mem_univ z)
        obtain ⟨w, hw⟩ := mem_dom_iff.mp (ihb ▸ Set.mem_univ y)
        exact mem_dom_iff.mpr ⟨w, mul_apply_eq_some_iff.mpr ⟨y, hy, hw⟩⟩
    have hc_dom := himp (partialId (∅ : Set (Fin m))) (by rw [hS]; trivial)
    rw [dom_partialId] at hc_dom
    have h0 : (⟨0, by omega⟩ : Fin m) ∈ (∅ : Set (Fin m)) := hc_dom ▸ Set.mem_univ _
    simp at h0
  obtain ⟨s₁, hs₁S, hs₁_dom, hs₁_nu⟩ := hex_tot_nu
  obtain ⟨s₂, hs₂S, hs₂_ndom⟩ := hex_part
  have hs₁_not_SuVal : s₁ ∉ SuVal := fun h ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
    exact hs₁_nu u.isUnit
  have hs₂_not_SuVal : s₂ ∉ SuVal := fun h ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨σ, hσ⟩ := isUnit_iff_exists_equiv.mp u.isUnit
    exact hs₂_ndom (hσ ▸ dom_ofEndOp _)
  have hs₁_ne_s₂ : s₁ ≠ s₂ := fun h ↦ hs₂_ndom (h ▸ hs₁_dom)
  have hsub2 : insert s₁ (insert s₂ SuVal) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hs₁S
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs₂S
      · exact hSuVal_sub hx
  have hcard2 : (insert s₁ (insert s₂ SuVal)).card = SuVal.card + 2 := by
    have hs₁_not_ins : s₁ ∉ insert s₂ SuVal := by
      simp [hs₁_ne_s₂, hs₁_not_SuVal]
    rw [Finset.card_insert_of_notMem hs₁_not_ins, Finset.card_insert_of_notMem hs₂_not_SuVal]
  have hle_S := Finset.card_le_card hsub2
  omega

/-- For every `3 ≤ m`, the monoid generating rank of `PartialTransformation (Fin m)` is `4`. -/
theorem monoidRank_partialTransformation {m : ℕ} (hm : 3 ≤ m) :
    Monoid.rank (PartialTransformation (Fin m)) = 4 := by
  have hle : Monoid.rank (PartialTransformation (Fin m)) ≤ 4 := by
    simpa only [Fintype.card_fin] using
      Monoid.rank_le_card_of_closure_range (closure_range_partialTransGenEval_eq_top hm)
  have hge : 4 ≤ Monoid.rank (PartialTransformation (Fin m)) :=
    Monoid.le_rank_iff.mpr (rank_partialTransformation_ge (by omega)
      (Equiv.Perm.monoidRank_perm_op hm))
  omega

/-- Sharpness witness at `m = 2`: `Monoid.rank (PartialTransformation (Fin 2)) = 3`. -/
theorem monoidRank_partialTransformation_fin2 :
    Monoid.rank (PartialTransformation (Fin 2)) = 3 := by
  let a : PartialTransformation (Fin 2) :=
    ofEndOp (MulOpposite.op (⇑(Equiv.swap (0 : Fin 2) 1) : Function.End (Fin 2)))
  let e : PartialTransformation (Fin 2) := ofEndOp (Function.End.transCollapse 2 le_rfl)
  let c : PartialTransformation (Fin 2) := partialId ({(0 : Fin 2)}ᶜ : Set (Fin 2))
  have ha0 : a 0 = some 1 := rfl
  have ha1 : a 1 = some 0 := rfl
  have he0 : e 0 = some 0 := rfl
  have he1 : e 1 = some 0 := rfl
  have hc0 : c 0 = none := partialId_apply_of_not_mem (by simp)
  have hc1 : c 1 = some 1 := partialId_apply_of_mem (by simp)
  have hcl : Submonoid.closure ({a, e, c} : Set (PartialTransformation (Fin 2))) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro x
    have ha : a ∈ Submonoid.closure ({a, e, c} : Set _) := Submonoid.subset_closure (by simp)
    have he : e ∈ Submonoid.closure ({a, e, c} : Set _) := Submonoid.subset_closure (by simp)
    have hc : c ∈ Submonoid.closure ({a, e, c} : Set _) := Submonoid.subset_closure (by simp)
    obtain ⟨v0, hv0⟩ : ∃ v : Option (Fin 2), x 0 = v := ⟨_, rfl⟩
    obtain ⟨v1, hv1⟩ : ∃ v : Option (Fin 2), x 1 = v := ⟨_, rfl⟩
    rcases v0 with _ | w0 <;> rcases v1 with _ | w1
    · have hx : x = c * (a * c * a) := ext_apply fun i ↦ by
        fin_cases i <;> simp [mul_apply, hv0, hv1, ha1, hc0, hc1]
      rw [hx]; exact Submonoid.mul_mem _ hc (Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hc) ha)
    · fin_cases w1
      · have hx : x = c * e := ext_apply fun i ↦ by
          fin_cases i <;> simp [mul_apply, hv0, hv1, he1, hc0, hc1]
        rw [hx]; exact Submonoid.mul_mem _ hc he
      · have hx : x = c := ext_apply fun i ↦ by
          fin_cases i <;> simp [hv0, hv1, hc0, hc1]
        rwa [hx]
    · fin_cases w0
      · have hx : x = a * c * a := ext_apply fun i ↦ by
          fin_cases i <;> simp [mul_apply, hv0, hv1, ha0, ha1, hc0, hc1]
        rw [hx]; exact Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hc) ha
      · have hx : x = (a * c * a) * a := ext_apply fun i ↦ by
          fin_cases i <;> simp [mul_apply, hv0, hv1, ha0, ha1, hc0, hc1]
        rw [hx]; exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hc) ha) ha
    · fin_cases w0 <;> fin_cases w1
      · have hx : x = e := ext_apply fun i ↦ by
          fin_cases i <;> simp [hv0, hv1, he0, he1]
        rwa [hx]
      · have hx : x = 1 := ext_apply fun i ↦ by
          fin_cases i <;> simp [hv0, hv1]
        rw [hx]; exact Submonoid.one_mem _
      · have hx : x = a := ext_apply fun i ↦ by
          fin_cases i <;> simp [hv0, hv1, ha0, ha1]
        rwa [hx]
      · have hx : x = e * a := ext_apply fun i ↦ by
          fin_cases i <;> simp [mul_apply, hv0, hv1, ha0, he0, he1]
        rw [hx]; exact Submonoid.mul_mem _ he ha
  have hle : Monoid.rank (PartialTransformation (Fin 2)) ≤ 3 := by
    have hcard : ({a, e, c} : Finset (PartialTransformation (Fin 2))).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    exact (Monoid.rank_le (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hcl)).trans
      hcard
  have hge : 3 ≤ Monoid.rank (PartialTransformation (Fin 2)) :=
    Monoid.le_rank_iff.mpr (rank_partialTransformation_ge le_rfl
      Equiv.Perm.monoidRank_perm_fin2)
  omega

/-- Sharpness witness for unit criteria in `PartialTransformation (Fin 2)`: the constant map `0`
has `dom = Set.univ` yet is not a unit. -/
theorem not_isUnit_const_partialTransformation_fin2 :
    ∃ α : PartialTransformation (Fin 2), α.dom = Set.univ ∧ ¬ IsUnit α := by
  let f₀ : Function.End (Fin 2) := fun _ ↦ 0
  let c₀ : PartialTransformation (Fin 2) := ofEndOp (MulOpposite.op f₀)
  refine ⟨c₀, dom_ofEndOp _, fun hu ↦ ?_⟩
  have hran : c₀.ran = Set.univ := (isUnit_iff_dom_eq_univ_and_ran_eq_univ.mp hu).2
  obtain ⟨x, hx⟩ := mem_ran_iff.mp (hran ▸ Set.mem_univ (1 : Fin 2))
  simp only [c₀, ofEndOp_apply, Option.some.injEq] at hx
  change (0 : Fin 2) = 1 at hx
  exact absurd hx (by decide)

end PartialTransformationGeneration

end PartialTransformation

end PaperLib
