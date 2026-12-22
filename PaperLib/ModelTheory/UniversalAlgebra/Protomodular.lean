module

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety

/-!
# Bourn–Janelidze–Roque Characterization of Protomodular Quasivarieties

Syntactic Bourn–Janelidze–Roque characterization of Bourn protomodularity for categories of models
of quasivarieties and varieties over an algebraic first-order language `L : Language.{u, v}`:

- Syntactic Bourn terms `L.BournTerms` (`arity`, closed constants `const`, binary terms `bin`, and
  `(arity + 1)`-ary reconstruction term `recon`), `BournTerms.HoldsIn`, `SatisfiesBournTerms`
  (equivalent to `bt.HoldsIn (Q.freeObj (Fin 2))`, transferring to any carrier universe `w`), and
  `Quasivariety.HasBournTerms`.
- **Sufficiency** (`SatisfiesBournTerms.isBournProtomodular`): holds in every carrier universe `w`.
- **Necessity** (`Quasivariety.hasBournTerms_of_isBournProtomodular`): holds in `max u w` (in
  particular `u`), proved via the split epimorphism `p : F₂ ⟶ F₁` on free `Q`-algebras and its
  pullback along `F₀ ⟶ F₁`.
- **Group-term sufficiency**: arity-`1` Bourn terms from `(e, inv, mul)` satisfying left inversion
  and left cancellation, plus `Group` and `AddGroup` reduct corollaries.
- **Concrete witnesses**: `ringVariety`, `twoTorsionFreeRingQuasivariety` (regular, protomodular,
  non-Barr-exact), `subCancelVariety` (minimal subtraction-cancellation variety), and
  `emptyVariety` over `Language.empty` (not protomodular in any universe `w`).

## Main declarations

- `FirstOrder.Language.BournTerms`, `BournTerms.HoldsIn`, `SatisfiesBournTerms`,
  `Quasivariety.HasBournTerms`, `SatisfiesBournTerms.holdsIn`,
  `satisfiesBournTerms_iff_holdsIn_freeObj_fin2`.
- `SatisfiesBournTerms.isBournProtomodular`, `Quasivariety.hasBournTerms_of_isBournProtomodular`,
  `Quasivariety.isBournProtomodular_max_iff_hasBournTerms`,
  `Quasivariety.isBournProtomodular_iff_hasBournTerms`, `Quasivariety.isBournProtomodular_of_max`,
  `Variety.isBournProtomodular_max_iff_hasBournTerms`,
  `Variety.isBournProtomodular_iff_hasBournTerms`,
  `Variety.isBournProtomodular_of_satisfiesBournTerms`,
  `Quasivariety.isBournProtomodular_of_subquasivariety`,
  `Quasivariety.isBournProtomodular_of_variety`.
- `Quasivariety.bournTermsOfGroupTerms`, `Quasivariety.satisfiesBournTerms_of_groupTerms`,
  `Quasivariety.hasBournTerms_of_groupTerms`, `Quasivariety.isBournProtomodular_of_groupTerms`,
  `Quasivariety.isBournProtomodular_of_exists_group`,
  `Quasivariety.isBournProtomodular_of_exists_addGroup`.
- `ringBournTerms`, `ringVariety_hasBournTerms`, `ringVariety_isBournProtomodular`,
  `twoTorsionFreeRingQuasivariety_hasBournTerms`,
  `twoTorsionFreeRingQuasivariety_isBournProtomodular`, `SubZeroFunc`, `subZeroLanguage`,
  `subZeroClosedTerm`, `subCancelVariety`, `subCancelVariety_hasBournTerms`,
  `isBournProtomodular_subCancelVariety`, `emptyVariety`, `not_hasBournTerms_emptyVariety`,
  `not_isBournProtomodular_emptyVariety`, `exists_nontrivial_variety_isBournProtomodular`,
  `exists_nontrivial_quasivariety_protomodular_not_isBarrExact`,
  `exists_nontrivial_variety_not_isBournProtomodular`.

## References

* Dali Zangurashvili, *Right-cancellable protomodular algebras*, arXiv:2103.00278 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w'

open CategoryTheory CategoryTheory.Limits FirstOrder

namespace FirstOrder.Language

/-! ### Bourn–Janelidze–Roque Syntactic Terms -/

section Syntax
variable {L : Language.{u, v}}

private theorem hom_realize_closed {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (φ : M →[L] N) (c : L.Term Empty) : φ (c.realize Empty.elim) = c.realize Empty.elim := by
  rw [← HomClass.realize_term φ]; congr 1; funext e; exact e.elim

private theorem hom_comp_pair {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (φ : M →[L] N) (x y : M) : (φ ∘ ![x, y]) = ![φ x, φ y] := by
  funext j; fin_cases j <;> rfl

/-- Syntactic Bourn–Janelidze–Roque terms over `L`: an arity `n`, `n` closed constant terms `eᵢ`,
`n` binary terms `tᵢ(x, y)`, and an `(n + 1)`-ary reconstruction term `t(x, z₁, …, zₙ)`. -/
structure BournTerms (L : Language.{u, v}) : Type u where
  /-- Number `n` of closed constants and binary terms. -/
  arity : ℕ
  /-- Closed constant terms `eᵢ : L.Term Empty`. -/
  const : Fin arity → L.Term Empty
  /-- Binary terms `tᵢ(x, y) : L.Term (Fin 2)`. -/
  bin : Fin arity → L.Term (Fin 2)
  /-- Reconstruction `(arity + 1)`-ary term `t(x, z₁, …, zₙ)`. -/
  recon : L.Term (Fin (arity + 1))

namespace BournTerms

/-- `bt` holds in `M` iff `tᵢ(x, x) = eᵢ` for all `i, x` and
`t(x, t₁(x, y), …, tₙ(x, y)) = y` for all `x, y : M`. -/
def HoldsIn (bt : L.BournTerms) (M : Type w) [L.Structure M] : Prop :=
  (∀ (i : Fin bt.arity) (x : M), (bt.bin i).realize ![x, x] = (bt.const i).realize Empty.elim) ∧
  (∀ (x y : M), bt.recon.realize (Fin.cons x fun i ↦ (bt.bin i).realize ![x, y]) = y)

/-- Definitional equality for `BournTerms.HoldsIn`. -/
theorem holdsIn_def (bt : L.BournTerms) (M : Type w) [L.Structure M] :
    bt.HoldsIn M =
      ((∀ (i : Fin bt.arity) (x : M), (bt.bin i).realize ![x, x] = (bt.const i).realize Empty.elim)
        ∧ (∀ (x y : M), bt.recon.realize (Fin.cons x fun i ↦ (bt.bin i).realize ![x, y]) = y)) :=
  rfl

/-- Unfolding lemma for `BournTerms.HoldsIn`. -/
@[grind =] theorem holdsIn_iff (bt : L.BournTerms) (M : Type w) [L.Structure M] :
    bt.HoldsIn M ↔
      (∀ (i : Fin bt.arity) (x : M), (bt.bin i).realize ![x, x] = (bt.const i).realize Empty.elim) ∧
      (∀ (x y : M), bt.recon.realize (Fin.cons x fun i ↦ (bt.bin i).realize ![x, y]) = y) :=
  Iff.rfl

/-- Every subsingleton `L`-structure satisfies any `BournTerms`. -/
theorem HoldsIn.of_subsingleton (bt : L.BournTerms) (M : Type w) [L.Structure M]
    [Subsingleton M] : bt.HoldsIn M :=
  ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

section Maps
variable {bt : L.BournTerms} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Diagonal constant identity `tᵢ(x, x) = eᵢ` extracted from `bt.HoldsIn M`. -/
theorem HoldsIn.bin_diag (h : bt.HoldsIn M) (i : Fin bt.arity) (x : M) :
    (bt.bin i).realize ![x, x] = (bt.const i).realize Empty.elim := h.1 i x

/-- Reconstruction identity `t(x, t₁(x, y), …, tₙ(x, y)) = y` extracted from `bt.HoldsIn M`. -/
theorem HoldsIn.recon_eq (h : bt.HoldsIn M) (x y : M) :
    bt.recon.realize (Fin.cons x fun i ↦ (bt.bin i).realize ![x, y]) = y := h.2 x y

private theorem map_recon_arg (φ : M →[L] N) (x y : M) :
    (φ ∘ Fin.cons x fun i ↦ (bt.bin i).realize ![x, y]) =
      Fin.cons (φ x) fun i ↦ (bt.bin i).realize ![φ x, φ y] := by
  funext j; refine Fin.cases rfl (fun i ↦ ?_) j
  simp only [Function.comp_apply, Fin.cons_succ]; rw [← HomClass.realize_term φ, hom_comp_pair]

/-- `HoldsIn` pushes forward along surjective `L`-homomorphisms. -/
theorem HoldsIn.of_surjective (φ : M →[L] N) (hφ : Function.Surjective φ)
    (hM : bt.HoldsIn M) : bt.HoldsIn N := by
  refine ⟨fun i y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hφ y; have h0 := congrArg φ (hM.bin_diag i x)
    rwa [← HomClass.realize_term φ, hom_comp_pair, hom_realize_closed] at h0
  · obtain ⟨a, rfl⟩ := hφ x; obtain ⟨b, rfl⟩ := hφ y
    have h0 := congrArg φ (hM.recon_eq a b)
    rwa [← HomClass.realize_term φ, map_recon_arg] at h0

/-- `HoldsIn` pulls back along injective `L`-homomorphisms. -/
theorem HoldsIn.of_injective (φ : N →[L] M) (hφ : Function.Injective φ)
    (hM : bt.HoldsIn M) : bt.HoldsIn N := by
  refine ⟨fun i x ↦ hφ ?_, fun x y ↦ hφ ?_⟩
  · rw [← HomClass.realize_term φ, hom_comp_pair, hom_realize_closed, hM.bin_diag i (φ x)]
  · rw [← HomClass.realize_term φ, map_recon_arg, hM.recon_eq (φ x) (φ y)]

/-- `HoldsIn` transfers across `L`-isomorphisms. -/
theorem HoldsIn.of_equiv (e : M ≃[L] N) (hM : bt.HoldsIn M) : bt.HoldsIn N :=
  hM.of_surjective e.toHom e.surjective

end Maps
end BournTerms

/-- A quasivariety `Q` satisfies `bt : L.BournTerms` iff `bt` holds in every `Q`-model in `Type u`.
Via `Q.freeObj (Fin 2)`, this implies `bt.HoldsIn M` for every `Q`-model in any universe `w`. -/
def SatisfiesBournTerms (Q : L.Quasivariety) (bt : L.BournTerms) : Prop :=
  ∀ (M : Type u) [L.Structure M], Q.Models M → bt.HoldsIn M

/-- Definitional equality for `SatisfiesBournTerms`. -/
theorem satisfiesBournTerms_def (Q : L.Quasivariety) (bt : L.BournTerms) :
    SatisfiesBournTerms Q bt = (∀ (M : Type u) [L.Structure M], Q.Models M → bt.HoldsIn M) := rfl

/-- Unfolding lemma for `SatisfiesBournTerms`. -/
@[grind =] theorem satisfiesBournTerms_iff (Q : L.Quasivariety) (bt : L.BournTerms) :
    SatisfiesBournTerms Q bt ↔ ∀ (M : Type u) [L.Structure M], Q.Models M → bt.HoldsIn M := Iff.rfl

private theorem holdsIn_of_freeObj_fin2 {Q : L.Quasivariety} {bt : L.BournTerms}
    (hF : bt.HoldsIn (Q.freeObj (Fin 2))) (M : Type w) [L.Structure M] (hM : Q.Models M) :
    bt.HoldsIn M := by
  let B : Quasivariety.ModelCat.{u, v, w} Q := Quasivariety.ModelCat.of Q M hM
  let g0 := Q.freeVar (Fin 2) 0; let g1 := Q.freeVar (Fin 2) 1
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · let φ : Q.freeObj (Fin 2) →[L] B := Quasivariety.freeLift (B := B) ![x, x]
    have h0 := congrArg φ (hF.bin_diag i g0)
    rwa [← HomClass.realize_term φ, hom_comp_pair, hom_realize_closed,
      Quasivariety.freeLift_freeVar (B := B) ![x, x] 0] at h0
  · let φ : Q.freeObj (Fin 2) →[L] B := Quasivariety.freeLift (B := B) ![x, y]
    have h0 := congrArg φ (hF.recon_eq g0 g1)
    rwa [← HomClass.realize_term φ, BournTerms.map_recon_arg,
      Quasivariety.freeLift_freeVar (B := B) ![x, y] 0,
      Quasivariety.freeLift_freeVar (B := B) ![x, y] 1] at h0

/-- Universe-polymorphic transfer: if `SatisfiesBournTerms Q bt`, then `bt.HoldsIn M` holds for
every `Q`-model `M` in any carrier universe `w`. -/
theorem SatisfiesBournTerms.holdsIn {Q : L.Quasivariety} {bt : L.BournTerms}
    (h : SatisfiesBournTerms Q bt) (M : Type w) [L.Structure M] (hM : Q.Models M) :
    bt.HoldsIn M :=
  holdsIn_of_freeObj_fin2 (h (Q.freeObj (Fin 2)) (Q.freeObj (Fin 2)).models) M hM

/-- `SatisfiesBournTerms Q bt` holds iff `bt` holds in the free `Q`-algebra on two generators. -/
theorem satisfiesBournTerms_iff_holdsIn_freeObj_fin2 (Q : L.Quasivariety) (bt : L.BournTerms) :
    SatisfiesBournTerms Q bt ↔ bt.HoldsIn (Q.freeObj (Fin 2)) :=
  ⟨fun h ↦ h (Q.freeObj (Fin 2)) (Q.freeObj (Fin 2)).models,
    fun hF M _ hM ↦ holdsIn_of_freeObj_fin2 hF M hM⟩

/-- Satisfaction of Bourn terms transfers to any subquasivariety. -/
theorem SatisfiesBournTerms.mono {Q₁ Q₂ : L.Quasivariety} {bt : L.BournTerms}
    (hsub : ∀ (M : Type u) [L.Structure M], Q₁.Models M → Q₂.Models M)
    (h : SatisfiesBournTerms Q₂ bt) : SatisfiesBournTerms Q₁ bt := fun M _ hM ↦ h M (hsub M hM)

/-- A quasivariety `Q` admits Bourn–Janelidze–Roque terms iff `∃ bt, SatisfiesBournTerms Q bt`. -/
def Quasivariety.HasBournTerms (Q : L.Quasivariety) : Prop :=
  ∃ bt : L.BournTerms, SatisfiesBournTerms Q bt

/-- Definitional equality for `Quasivariety.HasBournTerms`. -/
theorem Quasivariety.hasBournTerms_def (Q : L.Quasivariety) :
    Q.HasBournTerms = ∃ bt : L.BournTerms, SatisfiesBournTerms Q bt := rfl

/-- Unfolding lemma for `Quasivariety.HasBournTerms`. -/
@[grind =] theorem Quasivariety.hasBournTerms_iff (Q : L.Quasivariety) :
    Q.HasBournTerms ↔ ∃ bt : L.BournTerms, SatisfiesBournTerms Q bt := Iff.rfl

/-- Having Bourn terms is downward closed under inclusion of model classes. -/
theorem Quasivariety.HasBournTerms.mono {Q₁ Q₂ : L.Quasivariety}
    (hsub : ∀ (M : Type u) [L.Structure M], Q₁.Models M → Q₂.Models M)
    (h : Q₂.HasBournTerms) : Q₁.HasBournTerms := let ⟨bt, hbt⟩ := h; ⟨bt, hbt.mono hsub⟩

end Syntax

/-! ### Auxiliary Closure and Pullback Bridges -/

section Helpers
variable {L : Language.{u, v}}

private def closureFinSub {M : Type w} [L.Structure M] (a : M) (K : Set M) :
    L.Substructure M where
  carrier := {m : M | ∃ (n : ℕ) (t : L.Term (Fin (n + 1))) (k : Fin n → M),
    (∀ i, k i ∈ K) ∧ t.realize (Fin.cons a k) = m}
  fun_mem {m} f x hx := by
    choose n t k hk ht using hx
    let I := Σ j : Fin m, Fin (n j)
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    refine ⟨Fintype.card I, Term.func f fun j ↦
      (t j).relabel (Fin.cases 0 fun i ↦ (e ⟨j, i⟩).succ),
      fun r ↦ k (e.symm r).1 (e.symm r).2, fun r ↦ hk _ _, ?_⟩
    simp only [Term.realize_func]
    refine congrArg (Structure.funMap f) (funext fun j ↦ ?_)
    rw [Term.realize_relabel, ← ht j]; congr 1; funext i
    exact Fin.cases rfl (fun r ↦ congrArg (fun p : I ↦ k p.1 p.2) (e.symm_apply_apply ⟨j, r⟩)) i

private theorem mem_closure_insert_exists_term {M : Type w} [L.Structure M]
    (a : M) (K : Set M) {m : M} (hm : m ∈ Substructure.closure L (insert a K)) :
    ∃ (n : ℕ) (t : L.Term (Fin (n + 1))) (k : Fin n → M),
      (∀ i, k i ∈ K) ∧ t.realize (Fin.cons a k) = m :=
  ((Substructure.closure_le.mpr <| by
    rintro x (rfl | hx)
    · exact ⟨0, Term.var 0, Fin.elim0, fun i ↦ i.elim0, rfl⟩
    · exact ⟨1, Term.var 1, ![x], fun i ↦ by fin_cases i; exact hx, rfl⟩) :
    Substructure.closure L (insert a K) ≤ closureFinSub (L := L) a K) hm

private theorem quotMk_eq_realize_freeVar {Q : L.Quasivariety} {α : Type w} (t : L.Term α) :
    (Q.qCong (⊥ : L.Congruence (L.Term α))).quotMk t = t.realize (Q.freeVar α) := by
  have h := HomClass.realize_term (Q.qCong (⊥ : L.Congruence (L.Term α))).quotMk
    (t := t) (v := (Term.var : α → L.Term α))
  rw [Term.realize_var_id] at h; exact h.symm

section PullbackBridge
variable [L.IsAlgebraic] {Q : L.Quasivariety}
open Quasivariety.ModelCat

private def explicitPullbackMap {E B : Quasivariety.ModelCat.{u, v, w} Q} (f : E ⟶ B)
    {P R : PtCat B} (u : P ⟶ R) : explicitPullbackObj P.p f ⟶ explicitPullbackObj R.p f :=
  ofHom ⟨fun x ↦ ⟨(u.hom.hom x.val.1, x.val.2), (congr_hom u.w_p x.val.1).trans x.property⟩,
    fun op x ↦ Subtype.ext (Prod.ext (u.hom.hom.map_fun op fun i ↦ (x i).val.1) rfl),
    fun {_} r _ _ ↦ isEmptyElim r⟩

private theorem isIso_pullback_map_iff_bijective {E B : Quasivariety.ModelCat.{u, v, w} Q}
    (f : E ⟶ B) {P R : PtCat B} (u : P ⟶ R) :
    IsIso ((PtCat.pullback f).map u) ↔ Function.Bijective (explicitPullbackMap f u).hom := by
  let g : Limits.pullback P.p f ⟶ Limits.pullback R.p f :=
    pullback.lift (pullback.fst P.p f ≫ u.hom) (pullback.snd P.p f)
      (by rw [Category.assoc, u.w_p, pullback.condition])
  let eP : explicitPullbackObj P.p f ≅ Limits.pullback P.p f :=
    (explicitPullbackIsLimit P.p f).conePointUniqueUpToIso (limit.isLimit _)
  let eR : explicitPullbackObj R.p f ≅ Limits.pullback R.p f :=
    (explicitPullbackIsLimit R.p f).conePointUniqueUpToIso (limit.isLimit _)
  have hfstP : eP.hom ≫ pullback.fst P.p f = explicitPullbackFst P.p f :=
    (explicitPullbackIsLimit P.p f).conePointUniqueUpToIso_hom_comp (limit.isLimit _) .left
  have hsndP : eP.hom ≫ pullback.snd P.p f = explicitPullbackSnd P.p f :=
    (explicitPullbackIsLimit P.p f).conePointUniqueUpToIso_hom_comp (limit.isLimit _) .right
  have hfstR : eR.hom ≫ pullback.fst R.p f = explicitPullbackFst R.p f :=
    (explicitPullbackIsLimit R.p f).conePointUniqueUpToIso_hom_comp (limit.isLimit _) .left
  have hsndR : eR.hom ≫ pullback.snd R.p f = explicitPullbackSnd R.p f :=
    (explicitPullbackIsLimit R.p f).conePointUniqueUpToIso_hom_comp (limit.isLimit _) .right
  have hsq : explicitPullbackMap f u ≫ eR.hom = eP.hom ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc, hfstR, Category.assoc, pullback.lift_fst, ← Category.assoc, hfstP]
      exact hom_ext fun _ ↦ rfl
    · rw [Category.assoc, hsndR, Category.assoc, pullback.lift_snd, hsndP]
      exact hom_ext fun _ ↦ rfl
  rw [PtCat.isIso_iff_isIso_hom, ← isIso_iff_bijective (explicitPullbackMap f u)]
  change IsIso g ↔ IsIso (explicitPullbackMap f u)
  have h1 : explicitPullbackMap f u = eP.hom ≫ g ≫ eR.inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, eR.hom_inv_id, Category.comp_id]
  have h2 : g = eP.inv ≫ explicitPullbackMap f u ≫ eR.hom := by
    rw [hsq, ← Category.assoc, eP.inv_hom_id, Category.id_comp]
  exact ⟨fun _ ↦ by rw [h1]; infer_instance, fun _ ↦ by rw [h2]; infer_instance⟩

end PullbackBridge
end Helpers

/-! ### Bourn–Janelidze–Roque Theorem: Sufficiency and Necessity -/

section BournJanelidzeRoque
open Quasivariety (freeLift freeLift_freeVar)
open Quasivariety.ModelCat (ofHom hom_ext congr_hom)
variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- **Sufficiency of Bourn–Janelidze–Roque terms**: if a quasivariety `Q` over an algebraic
language `L` satisfies syntactic Bourn terms `bt`, then `Quasivariety.ModelCat.{u, v, w} Q` is
Bourn-protomodular in every carrier universe `w`. -/
theorem SatisfiesBournTerms.isBournProtomodular {Q : L.Quasivariety} {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms Q bt) :
    IsBournProtomodular (Quasivariety.ModelCat.{u, v, w} Q) := by
  intro E B f; refine ⟨fun {P R} u hu ↦ ?_⟩
  have hbij := (isIso_pullback_map_iff_bijective f u).mp hu
  have hP := hbt.holdsIn P.obj P.obj.models; have hR := hbt.holdsIn R.obj R.obj.models
  have hB := hbt.holdsIn B B.models
  have huIso : IsIso u.hom := by
    rw [Quasivariety.ModelCat.isIso_iff_bijective]
    refine ⟨fun x₁ x₂ hux ↦ ?_, fun y ↦ ?_⟩
    · have hp : P.p.hom x₁ = P.p.hom x₂ := by
        rw [← congr_hom u.w_p x₁, ← congr_hom u.w_p x₂]; exact congrArg R.p.hom hux
      have hbin (i : Fin bt.arity) :
          (bt.bin i).realize ![x₁, x₂] = (bt.const i).realize Empty.elim := by
        let cE : E := (bt.const i).realize Empty.elim
        let cP : P.obj := (bt.const i).realize Empty.elim
        let a : P.obj := (bt.bin i).realize ![x₁, x₂]
        have hpa : P.p.hom a = f.hom cE := by
          rw [hom_realize_closed f.hom, ← HomClass.realize_term P.p.hom, hom_comp_pair, ← hp,
            hB.bin_diag i (P.p.hom x₁)]
        have hpc : P.p.hom cP = f.hom cE := by
          rw [hom_realize_closed P.p.hom, hom_realize_closed f.hom]
        have hua : u.hom.hom a = u.hom.hom cP := by
          rw [hom_realize_closed u.hom.hom, ← HomClass.realize_term u.hom.hom, hom_comp_pair,
            ← hux, hR.bin_diag i (u.hom.hom x₁)]
        exact congrArg (fun z ↦ z.val.1)
          (hbij.1 (a₁ := ⟨(a, cE), hpa⟩) (a₂ := ⟨(cP, cE), hpc⟩) (Subtype.ext (Prod.ext hua rfl)))
      have harg : (fun i ↦ (bt.bin i).realize ![x₁, x₂]) =
          (fun i ↦ (bt.bin i).realize ![x₁, x₁]) :=
        funext fun i ↦ (hbin i).trans (hP.bin_diag i x₁).symm
      calc x₁ = bt.recon.realize (Fin.cons x₁ fun i ↦ (bt.bin i).realize ![x₁, x₁]) :=
            (hP.recon_eq x₁ x₁).symm
        _ = bt.recon.realize (Fin.cons x₁ fun i ↦ (bt.bin i).realize ![x₁, x₂]) := by rw [harg]
        _ = x₂ := hP.recon_eq x₁ x₂
    · let x₀ : P.obj := P.s.hom (R.p.hom y); let y₀ : R.obj := R.s.hom (R.p.hom y)
      have hx₀ : u.hom.hom x₀ = y₀ := congr_hom u.w_s (R.p.hom y)
      have hy₀ : R.p.hom y₀ = R.p.hom y := congr_hom R.sec (R.p.hom y)
      have hlift (i : Fin bt.arity) : ∃ w : P.obj, u.hom.hom w = (bt.bin i).realize ![y₀, y] := by
        let cE : E := (bt.const i).realize Empty.elim; let z : R.obj := (bt.bin i).realize ![y₀, y]
        have hqz : R.p.hom z = f.hom cE := by
          rw [hom_realize_closed f.hom, ← HomClass.realize_term R.p.hom, hom_comp_pair, hy₀,
            hB.bin_diag i (R.p.hom y)]
        obtain ⟨⟨⟨w, _⟩, _⟩, hw⟩ := hbij.2 ⟨(z, cE), hqz⟩
        exact ⟨w, congrArg (fun p ↦ p.val.1) hw⟩
      choose w hw using hlift
      refine ⟨bt.recon.realize (Fin.cons x₀ w), ?_⟩
      rw [← HomClass.realize_term u.hom.hom]
      have hvec : (u.hom.hom ∘ Fin.cons x₀ w) =
          Fin.cons y₀ fun i ↦ (bt.bin i).realize ![y₀, y] :=
        funext fun j ↦ Fin.cases hx₀ (fun i ↦ hw i) j
      rw [hvec, hR.recon_eq y₀ y]
  exact PtCat.isIso_of_isIso_hom u

/-- **Necessity of Bourn–Janelidze–Roque terms**: if `ModelCat.{u, v, max u w} Q` is
Bourn-protomodular over an algebraic language `L`, then `Q` admits syntactic Bourn terms
(`Q.HasBournTerms`). -/
theorem Quasivariety.hasBournTerms_of_isBournProtomodular {Q : L.Quasivariety}
    (hPM : IsBournProtomodular (Quasivariety.ModelCat.{u, v, max u w} Q)) : Q.HasBournTerms := by
  let F₀ := Q.freeObj (ULift.{w} Empty); let F₁ := Q.freeObj (ULift.{w} (Fin 1))
  let F₂ := Q.freeObj (ULift.{w} (Fin 2))
  let g₁ : F₁ := Q.freeVar (ULift.{w} (Fin 1)) ⟨0⟩
  let x₂ : F₂ := Q.freeVar (ULift.{w} (Fin 2)) ⟨0⟩
  let y₂ : F₂ := Q.freeVar (ULift.{w} (Fin 2)) ⟨1⟩
  let p : F₂ ⟶ F₁ := ofHom (freeLift (B := F₁) fun _ ↦ g₁)
  let s : F₁ ⟶ F₂ := ofHom (freeLift (B := F₂) fun _ ↦ x₂)
  have hsec : s ≫ p = 𝟙 F₁ := hom_ext fun a ↦ DFunLike.congr_fun
    (Quasivariety.freeObj_hom_ext fun j ↦ by rcases j with ⟨j⟩; fin_cases j; rfl) a
  let f : F₀ ⟶ F₁ := ofHom (freeLift (B := F₁) fun e ↦ e.down.elim)
  let K : Set F₂ := {t : F₂ | ∃ c : F₀, p.hom t = f.hom c}
  let S : L.Substructure F₂ := Substructure.closure L (insert x₂ K)
  have hx₂S : x₂ ∈ S := Substructure.subset_closure (Set.mem_insert _ _)
  have hs_mem : ∀ a : F₁, s.hom a ∈ S := fun a ↦ by
    induction a using Congruence.induction_on with | h t =>
    exact t.realize_mem (fun _ : ULift.{w} (Fin 1) ↦ x₂) fun _ ↦ hx₂S
  let SObj : Quasivariety.ModelCat.{u, v, max u w} Q :=
    Quasivariety.ModelCat.of Q S (F₂.models.substructure S)
  let ι : SObj ⟶ F₂ := ofHom S.subtype.toHom
  let sS : F₁ ⟶ SObj := ofHom (s.hom.codRestrict S hs_mem)
  have hsS_ι : sS ≫ ι = s := hom_ext fun _ ↦ rfl
  let PtS : PtCat F₁ := ⟨SObj, ι ≫ p, sS, by rw [← Category.assoc, hsS_ι, hsec]⟩
  let PtF₂ : PtCat F₁ := ⟨F₂, p, s, hsec⟩; let u : PtS ⟶ PtF₂ := ⟨ι, rfl, hsS_ι⟩
  have hpb_iso : IsIso ((PtCat.pullback f).map u) := by
    rw [isIso_pullback_map_iff_bijective]
    refine ⟨fun a b hab ↦ Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z ↦ z.val.1) hab))
        (congrArg (fun z ↦ z.val.2) hab)), fun ⟨⟨t, c⟩, ht⟩ ↦
      ⟨⟨(⟨t, Substructure.subset_closure (Set.mem_insert_of_mem _ ⟨c, ht⟩)⟩, c), ht⟩,
        Subtype.ext rfl⟩⟩
  have : (PtCat.pullback f).ReflectsIsomorphisms := hPM f
  have hu_iso : IsIso u := isIso_of_reflects_iso u (PtCat.pullback f)
  have hι_surj : Function.Surjective ι.hom :=
    ((Quasivariety.ModelCat.isIso_iff_bijective ι).mp ((PtCat.isIso_iff_isIso_hom u).mp hu_iso)).2
  obtain ⟨⟨y', hy'⟩, hy_eq⟩ := hι_surj y₂; have hy_eq' : y' = y₂ := hy_eq
  obtain ⟨n, recon, k, hkK, hrecon⟩ := mem_closure_insert_exists_term x₂ K (hy_eq' ▸ hy')
  choose t_bin ht_bin using fun i : Fin n ↦ Congruence.quotMk_surjective
    (Q.qCong (⊥ : L.Congruence (L.Term (ULift.{w} (Fin 2))))) (k i)
  have hlift_c : ∀ i : Fin n, ∃ c : L.Term (ULift.{w} Empty),
      p.hom (k i) = f.hom ((Q.qCong (⊥ : L.Congruence (L.Term (ULift.{w} Empty)))).quotMk c) := by
    intro i; obtain ⟨c₀, hc₀⟩ := hkK i
    obtain ⟨c, rfl⟩ := Congruence.quotMk_surjective
      (Q.qCong (⊥ : L.Congruence (L.Term (ULift.{w} Empty)))) c₀; exact ⟨c, hc₀⟩
  choose t_const ht_const using hlift_c
  let bt : L.BournTerms :=
    ⟨n, fun i ↦ (t_const i).relabel ULift.down, fun i ↦ (t_bin i).relabel ULift.down, recon⟩
  refine ⟨bt, fun M _ hM ↦ ?_⟩
  let BM : Quasivariety.ModelCat.{u, v, u} Q := Quasivariety.ModelCat.of Q M hM
  have hbin_eq (i : Fin n) : (bt.bin i).realize ![x₂, y₂] = k i := by
    rw [← ht_bin i, quotMk_eq_realize_freeVar]
    change ((t_bin i).relabel ULift.down).realize ![x₂, y₂] = _
    rw [Term.realize_relabel]; congr 1; funext j; rcases j with ⟨j⟩; fin_cases j <;> rfl
  have hconst_eq (i : Fin n) :
      (bt.const i).realize (Empty.elim : Empty → F₀) =
        (Q.qCong (⊥ : L.Congruence (L.Term (ULift.{w} Empty)))).quotMk (t_const i) := by
    rw [quotMk_eq_realize_freeVar]
    change ((t_const i).relabel ULift.down).realize (Empty.elim : Empty → F₀) = _
    rw [Term.realize_relabel]; congr 1; funext e; exact e.down.elim
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · let φ₁ : F₁ →[L] BM := freeLift (B := BM) fun _ ↦ x
    have hdiag : p.hom ((bt.bin i).realize ![x₂, y₂]) =
        f.hom ((bt.const i).realize (Empty.elim : Empty → F₀)) := by
      rw [hbin_eq i, hconst_eq i]; exact ht_const i
    have h0 := congrArg φ₁ hdiag
    rw [hom_realize_closed f.hom, hom_realize_closed φ₁, ← HomClass.realize_term p.hom,
      hom_comp_pair, ← HomClass.realize_term φ₁, hom_comp_pair] at h0
    have hpx : φ₁ (p.hom x₂) = x :=
      (congrArg φ₁ (freeLift_freeVar (B := F₁) (fun _ ↦ g₁) (ULift.up 0))).trans
        (freeLift_freeVar (B := BM) (fun _ ↦ x) (ULift.up 0))
    have hpy : φ₁ (p.hom y₂) = x :=
      (congrArg φ₁ (freeLift_freeVar (B := F₁) (fun _ ↦ g₁) (ULift.up 1))).trans
        (freeLift_freeVar (B := BM) (fun _ ↦ x) (ULift.up 0))
    rwa [hpx, hpy] at h0
  · let v : ULift.{w} (Fin 2) → BM := fun j ↦ ![x, y] j.down
    let φ₂ : F₂ →[L] BM := freeLift (B := BM) v
    have h0 := congrArg φ₂ hrecon; rw [← HomClass.realize_term φ₂] at h0
    have hvec : (φ₂ ∘ Fin.cons x₂ k) = Fin.cons x fun i ↦ (bt.bin i).realize ![x, y] := by
      funext j; refine Fin.cases (freeLift_freeVar (B := BM) v (ULift.up 0)) (fun i ↦ ?_) j
      simp only [Function.comp_apply, Fin.cons_succ]
      rw [← hbin_eq i, ← HomClass.realize_term φ₂, hom_comp_pair,
        freeLift_freeVar (B := BM) v (ULift.up 0), freeLift_freeVar (B := BM) v (ULift.up 1)]; rfl
    rwa [hvec, freeLift_freeVar (B := BM) v (ULift.up 1)] at h0

/-- **Bourn–Janelidze–Roque Theorem** (universe `max u w`). -/
theorem Quasivariety.isBournProtomodular_max_iff_hasBournTerms (Q : L.Quasivariety) :
    IsBournProtomodular (Quasivariety.ModelCat.{u, v, max u w} Q) ↔ Q.HasBournTerms :=
  ⟨Quasivariety.hasBournTerms_of_isBournProtomodular, fun ⟨_, hbt⟩ ↦ hbt.isBournProtomodular⟩

/-- **Bourn–Janelidze–Roque Theorem** (universe `u`). -/
theorem Quasivariety.isBournProtomodular_iff_hasBournTerms (Q : L.Quasivariety) :
    IsBournProtomodular (Quasivariety.ModelCat.{u, v, u} Q) ↔ Q.HasBournTerms :=
  Quasivariety.isBournProtomodular_max_iff_hasBournTerms.{u, v, 0} Q

/-- Universe-transfer for Bourn protomodularity of quasivarieties. -/
theorem Quasivariety.isBournProtomodular_of_max {Q : L.Quasivariety}
    (h : IsBournProtomodular (Quasivariety.ModelCat.{u, v, max u w} Q)) :
    IsBournProtomodular (Quasivariety.ModelCat.{u, v, w'} Q) :=
  let ⟨_, hbt⟩ := Quasivariety.hasBournTerms_of_isBournProtomodular h; hbt.isBournProtomodular

/-- **Bourn–Janelidze–Roque Theorem for varieties** (universe `max u w`). -/
theorem Variety.isBournProtomodular_max_iff_hasBournTerms (V : L.Variety) :
    IsBournProtomodular (Variety.ModelCat.{u, v, max u w} V) ↔ V.toQuasivariety.HasBournTerms :=
  Quasivariety.isBournProtomodular_max_iff_hasBournTerms V.toQuasivariety

/-- **Bourn–Janelidze–Roque Theorem for varieties** (universe `u`). -/
theorem Variety.isBournProtomodular_iff_hasBournTerms (V : L.Variety) :
    IsBournProtomodular (Variety.ModelCat.{u, v, u} V) ↔ V.toQuasivariety.HasBournTerms :=
  Quasivariety.isBournProtomodular_iff_hasBournTerms V.toQuasivariety

/-- Variety sufficiency in every carrier universe `w`. -/
theorem Variety.isBournProtomodular_of_satisfiesBournTerms {V : L.Variety} {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) :
    IsBournProtomodular (Variety.ModelCat.{u, v, w} V) := hbt.isBournProtomodular

/-- Any subquasivariety of a Bourn-protomodular quasivariety is Bourn-protomodular in every `w`. -/
theorem Quasivariety.isBournProtomodular_of_subquasivariety {Q₁ Q₂ : L.Quasivariety}
    (hsub : ∀ (M : Type u) [L.Structure M], Q₁.Models M → Q₂.Models M)
    (hPM : IsBournProtomodular (Quasivariety.ModelCat.{u, v, u} Q₂)) :
    IsBournProtomodular (Quasivariety.ModelCat.{u, v, w} Q₁) :=
  let ⟨_, hbt⟩ := ((Quasivariety.isBournProtomodular_iff_hasBournTerms Q₂).mp hPM).mono hsub
  hbt.isBournProtomodular

/-- Any quasivariety contained in a Bourn-protomodular variety `V` is Bourn-protomodular in `w`. -/
theorem Quasivariety.isBournProtomodular_of_variety {Q : L.Quasivariety} {V : L.Variety}
    (hQV : ∀ (M : Type u) [L.Structure M], Q.Models M → V.Models M)
    (hPM : IsBournProtomodular (Variety.ModelCat.{u, v, u} V)) :
    IsBournProtomodular (Quasivariety.ModelCat.{u, v, w} Q) :=
  Quasivariety.isBournProtomodular_of_subquasivariety
    (fun M _ hM ↦ (V.toQuasivariety_models_iff M).mpr (hQV M hM)) hPM

end BournJanelidzeRoque

/-! ### Group-Term Sufficiency -/

namespace Quasivariety
variable {L : Language.{u, v}}

/-- Arity-`1` Bourn terms built from `(e, inv, mul)`: `const 0 = e`, `bin 0 = mul(inv(x), y)`,
and `recon = mul(x, z)`. -/
def bournTermsOfGroupTerms (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2)) :
    L.BournTerms where
  arity := 1; const _ := e; bin _ := mul.subst ![inv.subst ![Term.var 0], Term.var 1]; recon := mul

/-- Definitional equality for `Quasivariety.bournTermsOfGroupTerms`. -/
theorem bournTermsOfGroupTerms_def (e : L.Term Empty) (inv : L.Term (Fin 1))
    (mul : L.Term (Fin 2)) : bournTermsOfGroupTerms e inv mul =
      ⟨1, fun _ ↦ e, fun _ ↦ mul.subst ![inv.subst ![Term.var 0], Term.var 1], mul⟩ := rfl

/-- Arity of `bournTermsOfGroupTerms` is `1`. -/
@[simp, grind =] theorem bournTermsOfGroupTerms_arity (e : L.Term Empty) (inv : L.Term (Fin 1))
    (mul : L.Term (Fin 2)) : (bournTermsOfGroupTerms e inv mul).arity = 1 := rfl

/-- Constant term of `bournTermsOfGroupTerms` is `e`. -/
@[simp, grind =] theorem bournTermsOfGroupTerms_const (e : L.Term Empty) (inv : L.Term (Fin 1))
    (mul : L.Term (Fin 2)) (i : Fin (bournTermsOfGroupTerms e inv mul).arity) :
    (bournTermsOfGroupTerms e inv mul).const i = e := rfl

/-- Binary term of `bournTermsOfGroupTerms` is `mul(inv(x), y)`. -/
@[simp, grind =] theorem bournTermsOfGroupTerms_bin (e : L.Term Empty) (inv : L.Term (Fin 1))
    (mul : L.Term (Fin 2)) (i : Fin (bournTermsOfGroupTerms e inv mul).arity) :
    (bournTermsOfGroupTerms e inv mul).bin i = mul.subst ![inv.subst ![Term.var 0], Term.var 1] :=
  rfl

/-- Reconstruction term of `bournTermsOfGroupTerms` is `mul`. -/
@[simp, grind =] theorem bournTermsOfGroupTerms_recon (e : L.Term Empty) (inv : L.Term (Fin 1))
    (mul : L.Term (Fin 2)) : (bournTermsOfGroupTerms e inv mul).recon = mul := rfl

private theorem realize_bin_of_groupTerms {M : Type w} [L.Structure M]
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2))
    (i : Fin (bournTermsOfGroupTerms e inv mul).arity) (x y : M) :
    ((bournTermsOfGroupTerms e inv mul).bin i).realize ![x, y] =
      mul.realize ![inv.realize ![x], y] := by
  change (mul.subst ![inv.subst ![Term.var 0], Term.var 1]).realize ![x, y] = _
  rw [Term.realize_subst]; congr 1; funext j; fin_cases j
  · change (inv.subst ![Term.var 0]).realize ![x, y] = inv.realize ![x]
    rw [Term.realize_subst]; congr 1; funext k; fin_cases k; rfl
  · rfl

/-- If `(e, inv, mul)` satisfy left inversion and left cancellation in every `Q`-model in `Type u`,
then `Q` satisfies `bournTermsOfGroupTerms e inv mul`. -/
theorem satisfiesBournTerms_of_groupTerms {Q : L.Quasivariety}
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2))
    (hInvLeft : ∀ (A : Type u) [L.Structure A], Q.Models A → ∀ x : A,
      mul.realize ![inv.realize ![x], x] = e.realize Empty.elim)
    (hCancelLeft : ∀ (A : Type u) [L.Structure A], Q.Models A → ∀ x y : A,
      mul.realize ![x, mul.realize ![inv.realize ![x], y] ] = y) :
    SatisfiesBournTerms Q (bournTermsOfGroupTerms e inv mul) := by
  intro A _ hA; refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · rw [realize_bin_of_groupTerms]; exact hInvLeft A hA x
  · change mul.realize (Fin.cons x fun i : Fin 1 ↦
      ((bournTermsOfGroupTerms e inv mul).bin i).realize ![x, y]) = y
    have hvec : (Fin.cons x fun i : Fin 1 ↦
        ((bournTermsOfGroupTerms e inv mul).bin i).realize ![x, y]) =
        ![x, mul.realize ![inv.realize ![x], y] ] := by
      funext j; fin_cases j
      · rfl
      · exact realize_bin_of_groupTerms e inv mul (⟨0, by decide⟩ : Fin 1) x y
    rw [hvec]; exact hCancelLeft A hA x y

/-- If `(e, inv, mul)` satisfy left inversion and left cancellation, then `Q.HasBournTerms`. -/
theorem hasBournTerms_of_groupTerms {Q : L.Quasivariety}
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2))
    (hInvLeft : ∀ (A : Type u) [L.Structure A], Q.Models A → ∀ x : A,
      mul.realize ![inv.realize ![x], x] = e.realize Empty.elim)
    (hCancelLeft : ∀ (A : Type u) [L.Structure A], Q.Models A → ∀ x y : A,
      mul.realize ![x, mul.realize ![inv.realize ![x], y] ] = y) : Q.HasBournTerms :=
  ⟨_, satisfiesBournTerms_of_groupTerms e inv mul hInvLeft hCancelLeft⟩

/-- Group-term sufficiency for Bourn protomodularity in every carrier universe `w`. -/
theorem isBournProtomodular_of_groupTerms [L.IsAlgebraic] {Q : L.Quasivariety}
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2))
    (hInvLeft : ∀ (A : Type u) [L.Structure A], Q.Models A → ∀ x : A,
      mul.realize ![inv.realize ![x], x] = e.realize Empty.elim)
    (hCancelLeft : ∀ (A : Type u) [L.Structure A], Q.Models A → ∀ x y : A,
      mul.realize ![x, mul.realize ![inv.realize ![x], y] ] = y) :
    IsBournProtomodular (ModelCat.{u, v, w} Q) :=
  (satisfiesBournTerms_of_groupTerms e inv mul hInvLeft hCancelLeft).isBournProtomodular

/-- If every `Q`-model carries a `Group` reduct realized by `(e, inv, mul)`, then
`ModelCat.{u, v, w} Q` is Bourn-protomodular in every carrier universe `w`. -/
theorem isBournProtomodular_of_exists_group [L.IsAlgebraic] {Q : L.Quasivariety}
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2))
    (hGrp : ∀ (A : Type u) [L.Structure A], Q.Models A →
      ∃ inst : Group A, e.realize Empty.elim = @One.one A inst.toOne ∧
        (∀ x : A, inv.realize ![x] = @Inv.inv A inst.toInv x) ∧
        (∀ x y : A, mul.realize ![x, y] = @Mul.mul A inst.toMul x y)) :
    IsBournProtomodular (ModelCat.{u, v, w} Q) := by
  refine isBournProtomodular_of_groupTerms e inv mul (fun A _ hA x ↦ ?_) (fun A _ hA x y ↦ ?_)
  · obtain ⟨inst, he, hinv, hmul⟩ := hGrp A hA; rw [hmul, hinv, he]; exact @inv_mul_cancel A inst x
  · obtain ⟨inst, _, hinv, hmul⟩ := hGrp A hA; rw [hmul, hmul, hinv]
    exact @mul_inv_cancel_left A inst x y

/-- Additive-group variant: if every `Q`-model carries an `AddGroup` reduct realized by
`(z, neg, add)`, then `ModelCat.{u, v, w} Q` is Bourn-protomodular in every universe `w`. -/
theorem isBournProtomodular_of_exists_addGroup [L.IsAlgebraic] {Q : L.Quasivariety}
    (z : L.Term Empty) (neg : L.Term (Fin 1)) (add : L.Term (Fin 2))
    (hGrp : ∀ (A : Type u) [L.Structure A], Q.Models A →
      ∃ inst : AddGroup A, z.realize Empty.elim = @Zero.zero A inst.toZero ∧
        (∀ x : A, neg.realize ![x] = @Neg.neg A inst.toNeg x) ∧
        (∀ x y : A, add.realize ![x, y] = @Add.add A inst.toAdd x y)) :
    IsBournProtomodular (ModelCat.{u, v, w} Q) := by
  refine isBournProtomodular_of_groupTerms z neg add (fun A _ hA x ↦ ?_) (fun A _ hA x y ↦ ?_)
  · obtain ⟨inst, hz, hneg, hadd⟩ := hGrp A hA; rw [hadd, hneg, hz]; exact @neg_add_cancel A inst x
  · obtain ⟨inst, _, hneg, hadd⟩ := hGrp A hA; rw [hadd, hadd, hneg]
    exact @add_neg_cancel_left A inst x y

end Quasivariety

/-! ### Concrete Non-Vacuity and Separating Witnesses -/

private theorem nontrivial_modelCat_of_nontrivial_carrier {L : Language.{u, v}}
    {Q : L.Quasivariety} {M : Type w} [L.Structure M] [Nontrivial M] (hM : Q.Models M) :
    Nontrivial (Quasivariety.ModelCat.{u, v, w} Q) := by
  refine ⟨⟨Quasivariety.ModelCat.punitObj Q, Quasivariety.ModelCat.of Q M hM, fun h ↦ ?_⟩⟩
  have hcar : PUnit.{w + 1} = M := congrArg Quasivariety.ModelCat.carrier h
  have hsub : Subsingleton M := hcar ▸ (inferInstance : Subsingleton PUnit.{w + 1})
  obtain ⟨a, b, hab⟩ := exists_pair_ne M; exact hab (hsub.elim a b)

section RingWitnesses

/-- Syntactic Bourn terms for `ringVariety` built from the additive group operations `(0, -, +)`. -/
def ringBournTerms : Language.ring.BournTerms :=
  Quasivariety.bournTermsOfGroupTerms (0 : Language.ring.Term Empty)
    (-Term.var 0 : Language.ring.Term (Fin 1))
    (Term.var 0 + Term.var 1 : Language.ring.Term (Fin 2))

/-- Definitional equality for `ringBournTerms`. -/
theorem ringBournTerms_def : ringBournTerms =
    Quasivariety.bournTermsOfGroupTerms (0 : Language.ring.Term Empty)
      (-Term.var 0 : Language.ring.Term (Fin 1))
      (Term.var 0 + Term.var 1 : Language.ring.Term (Fin 2)) := rfl

/-- Arity of `ringBournTerms` is `1`. -/
@[simp, grind =] theorem ringBournTerms_arity : ringBournTerms.arity = 1 := rfl

private theorem ringVariety_exists_ring {A : Type} [str : Language.ring.Structure A]
    (hA : ringVariety.toQuasivariety.Models A) :
    ∃ inst : Ring A, (@FirstOrder.Ring.compatibleRingOfRing A inst.toAdd inst.toMul inst.toNeg
      inst.toOne inst.toZero).toStructure = str :=
  mem_ringClass_iff.mp (show Bundled.mk A str ∈ ringClass.{0} by
    rw [ringClass_def, mem_modelsFinEquations_iff]
    exact (ringVariety.toQuasivariety_models_iff A).mp hA)

/-- `ringVariety` satisfies `ringBournTerms`. -/
theorem ringVariety_satisfiesBournTerms :
    SatisfiesBournTerms ringVariety.toQuasivariety ringBournTerms := by
  refine Quasivariety.satisfiesBournTerms_of_groupTerms _ _ _ (fun A _ hA x ↦ ?_)
    (fun A _ hA x y ↦ ?_)
  · obtain ⟨inst, hstr⟩ := ringVariety_exists_ring hA; subst hstr
    let _ : Ring A := inst; let _ := FirstOrder.Ring.compatibleRingOfRing A; exact neg_add_cancel x
  · obtain ⟨inst, hstr⟩ := ringVariety_exists_ring hA; subst hstr
    let _ : Ring A := inst; let _ := FirstOrder.Ring.compatibleRingOfRing A
    exact add_neg_cancel_left x y

/-- `ringVariety` admits syntactic Bourn–Janelidze–Roque terms. -/
theorem ringVariety_hasBournTerms : ringVariety.toQuasivariety.HasBournTerms :=
  ⟨ringBournTerms, ringVariety_satisfiesBournTerms⟩

/-- `Variety.ModelCat.{0, 0, w} ringVariety` is Bourn-protomodular in every universe `w`. -/
theorem ringVariety_isBournProtomodular :
    IsBournProtomodular (Variety.ModelCat.{0, 0, w} ringVariety) :=
  ringVariety_satisfiesBournTerms.isBournProtomodular

/-- `twoTorsionFreeRingQuasivariety` admits syntactic Bourn–Janelidze–Roque terms. -/
theorem twoTorsionFreeRingQuasivariety_hasBournTerms :
    twoTorsionFreeRingQuasivariety.HasBournTerms :=
  ringVariety_hasBournTerms.mono fun _ _ hM q hq ↦ hM q (Set.mem_insert_of_mem _ hq)

/-- `Quasivariety.ModelCat.{0, 0, w} twoTorsionFreeRingQuasivariety` is Bourn-protomodular in
every carrier universe `w` (while failing Barr-exactness). -/
theorem twoTorsionFreeRingQuasivariety_isBournProtomodular :
    IsBournProtomodular (Quasivariety.ModelCat.{0, 0, w} twoTorsionFreeRingQuasivariety) :=
  Quasivariety.isBournProtomodular_of_variety
    (fun M _ hM ↦ (ringVariety.toQuasivariety_models_iff M).mp
      fun q hq ↦ hM q (Set.mem_insert_of_mem _ hq)) ringVariety_isBournProtomodular

end RingWitnesses

section SubCancelWitness

/-- Function symbols for the minimal subtraction-cancellation language (`zero`, `sub`). -/
inductive SubZeroFunc : ℕ → Type
  /-- Nullary constant symbol `0`. -/ | zero : SubZeroFunc 0
  /-- Binary subtraction symbol `sub`. -/ | sub : SubZeroFunc 2

/-- Algebraic language with a single constant `zero` and binary operation `sub`. -/
def subZeroLanguage : Language.{0, 0} := ⟨SubZeroFunc, fun _ ↦ PEmpty⟩

/-- Definitional equality for `subZeroLanguage`. -/
theorem subZeroLanguage_def : subZeroLanguage = ⟨SubZeroFunc, fun _ ↦ PEmpty⟩ := rfl

/-- `subZeroLanguage` is an algebraic language (empty relation symbols). -/
instance instIsAlgebraicSubZeroLanguage : subZeroLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Binary subtraction term constructor in `subZeroLanguage`. -/
abbrev subZeroSubTerm {α : Type} (a b : subZeroLanguage.Term α) : subZeroLanguage.Term α :=
  Term.func (L := subZeroLanguage) SubZeroFunc.sub ![a, b]

/-- Realizing `subZeroSubTerm a b` evaluates `SubZeroFunc.sub` on `![a.realize v, b.realize v]`. -/
@[simp, grind =] theorem realize_subZeroSubTerm {M : Type w} [subZeroLanguage.Structure M]
    {α : Type} (a b : subZeroLanguage.Term α) (v : α → M) :
    (subZeroSubTerm a b).realize v = Structure.funMap (L := subZeroLanguage) SubZeroFunc.sub
      ![a.realize v, b.realize v] := by
  change Structure.funMap (L := subZeroLanguage) SubZeroFunc.sub
      (fun j : Fin 2 ↦ (![a, b] j).realize v) = _
  congr 1; funext j; fin_cases j <;> rfl

/-- The closed constant term `0 : subZeroLanguage.Term Empty`. -/
def subZeroClosedTerm : subZeroLanguage.Term Empty :=
  Term.func (L := subZeroLanguage) SubZeroFunc.zero Fin.elim0

/-- Definitional equality for `subZeroClosedTerm`. -/
theorem subZeroClosedTerm_def :
    subZeroClosedTerm = Term.func (L := subZeroLanguage) SubZeroFunc.zero Fin.elim0 := rfl

/-- Equational axiom `sub(x, x) ≈ 0`. -/
def subCancelEqDiag : subZeroLanguage.FinEquation :=
  ⟨1, subZeroSubTerm (Term.var 0) (Term.var 0),
    Term.func (L := subZeroLanguage) SubZeroFunc.zero Fin.elim0⟩

/-- Definitional equality for `subCancelEqDiag`. -/
theorem subCancelEqDiag_def : subCancelEqDiag =
    ⟨1, subZeroSubTerm (Term.var 0) (Term.var 0),
      Term.func (L := subZeroLanguage) SubZeroFunc.zero Fin.elim0⟩ := rfl

/-- Equational axiom `sub(x, sub(x, y)) ≈ y`. -/
def subCancelEqInv : subZeroLanguage.FinEquation :=
  ⟨2, subZeroSubTerm (Term.var 0) (subZeroSubTerm (Term.var 0) (Term.var 1)), Term.var 1⟩

/-- Definitional equality for `subCancelEqInv`. -/
theorem subCancelEqInv_def : subCancelEqInv =
    ⟨2, subZeroSubTerm (Term.var 0) (subZeroSubTerm (Term.var 0) (Term.var 1)), Term.var 1⟩ := rfl

/-- Minimal subtraction-cancellation variety: `sub(x, x) ≈ 0` and `sub(x, sub(x, y)) ≈ y`. -/
def subCancelVariety : subZeroLanguage.Variety := ⟨{subCancelEqDiag, subCancelEqInv}⟩

/-- Definitional equality for `subCancelVariety`. -/
theorem subCancelVariety_def : subCancelVariety = ⟨{subCancelEqDiag, subCancelEqInv}⟩ := rfl

/-- Canonical arity-`1` Bourn terms for `subCancelVariety`. -/
def subCancelBournTerms : subZeroLanguage.BournTerms where
  arity := 1; const _ := subZeroClosedTerm
  bin _ := subZeroSubTerm (Term.var 0) (Term.var 1)
  recon := subZeroSubTerm (Term.var 0) (Term.var 1)

/-- Definitional equality for `subCancelBournTerms`. -/
theorem subCancelBournTerms_def : subCancelBournTerms =
    ⟨1, fun _ ↦ subZeroClosedTerm, fun _ ↦ subZeroSubTerm (Term.var 0) (Term.var 1),
      subZeroSubTerm (Term.var 0) (Term.var 1)⟩ := rfl

/-- Arity of `subCancelBournTerms` is `1`. -/
@[simp, grind =] theorem subCancelBournTerms_arity : subCancelBournTerms.arity = 1 := rfl

/-- `subCancelVariety` satisfies `subCancelBournTerms`. -/
theorem subCancelVariety_satisfiesBournTerms :
    SatisfiesBournTerms subCancelVariety.toQuasivariety subCancelBournTerms := by
  intro M _ hM
  have hV := (subCancelVariety.toQuasivariety_models_iff M).mp hM
  have hdiag := hV subCancelEqDiag (Set.mem_insert _ _)
  have hinv := hV subCancelEqInv (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases i
    have h0 : (subZeroSubTerm (Term.var 0) (Term.var 0)).realize ![x] =
        (Term.func (L := subZeroLanguage) SubZeroFunc.zero Fin.elim0).realize ![x] := hdiag ![x]
    rw [realize_subZeroSubTerm] at h0
    change (subZeroSubTerm (Term.var 0) (Term.var 1)).realize ![x, x] =
      subZeroClosedTerm.realize Empty.elim
    rw [realize_subZeroSubTerm]
    exact h0.trans (congrArg (Structure.funMap (L := subZeroLanguage) SubZeroFunc.zero)
      (Subsingleton.elim _ _))
  · have h0 : (subZeroSubTerm (Term.var 0)
        (subZeroSubTerm (Term.var 0) (Term.var 1))).realize ![x, y] = y := hinv ![x, y]
    rw [realize_subZeroSubTerm, realize_subZeroSubTerm] at h0
    change (subZeroSubTerm (Term.var 0) (Term.var 1)).realize
      (Fin.cons x fun _ : Fin 1 ↦ (subZeroSubTerm (Term.var 0) (Term.var 1)).realize ![x, y]) = y
    rw [realize_subZeroSubTerm, realize_subZeroSubTerm]; exact h0

/-- `subCancelVariety` admits syntactic Bourn–Janelidze–Roque terms. -/
theorem subCancelVariety_hasBournTerms : subCancelVariety.toQuasivariety.HasBournTerms :=
  ⟨subCancelBournTerms, subCancelVariety_satisfiesBournTerms⟩

/-- `Variety.ModelCat.{0, 0, w} subCancelVariety` is Bourn-protomodular in every universe `w`. -/
theorem isBournProtomodular_subCancelVariety :
    IsBournProtomodular (Variety.ModelCat.{0, 0, w} subCancelVariety) :=
  subCancelVariety_satisfiesBournTerms.isBournProtomodular

/-- Standard `subZeroLanguage`-structure on any `AddCommGroup` (`zero ↦ 0`, `sub ↦ (-)`). -/
@[instance_reducible]
def subZeroStructureOfAddCommGroup (G : Type w) [AddCommGroup G] : subZeroLanguage.Structure G where
  funMap {n} f x := match n, f with | 0, .zero => 0 | 2, .sub => x 0 - x 1
  RelMap r _ := PEmpty.elim r

/-- Definitional equality for `subZeroStructureOfAddCommGroup`. -/
theorem subZeroStructureOfAddCommGroup_def (G : Type w) [AddCommGroup G] :
    subZeroStructureOfAddCommGroup G =
      ⟨fun {n} f x ↦ match n, f with | 0, .zero => 0 | 2, .sub => x 0 - x 1,
        fun r _ ↦ PEmpty.elim r⟩ := rfl

/-- Evaluating `SubZeroFunc.zero` in `subZeroStructureOfAddCommGroup G` returns `0`. -/
@[simp, grind =] theorem subZeroStructureOfAddCommGroup_zero (G : Type w) [AddCommGroup G]
    (x : Fin 0 → G) : (subZeroStructureOfAddCommGroup G).funMap SubZeroFunc.zero x = 0 := rfl

/-- Evaluating `SubZeroFunc.sub` in `subZeroStructureOfAddCommGroup G` returns `x 0 - x 1`. -/
@[simp, grind =] theorem subZeroStructureOfAddCommGroup_sub (G : Type w) [AddCommGroup G]
    (x : Fin 2 → G) : (subZeroStructureOfAddCommGroup G).funMap SubZeroFunc.sub x = x 0 - x 1 :=
  rfl

/-- Local `subZeroLanguage`-structure instance on `ℤ`. -/
local instance instSubZeroInt : subZeroLanguage.Structure ℤ :=
  subZeroStructureOfAddCommGroup ℤ

/-- Local `subZeroLanguage`-structure instance on `ULift.{w} ℤ`. -/
local instance instSubZeroULiftInt : subZeroLanguage.Structure (ULift.{w} ℤ) :=
  subZeroStructureOfAddCommGroup (ULift.{w} ℤ)

/-- Every `AddCommGroup` with `subZeroStructureOfAddCommGroup` models `subCancelVariety`. -/
theorem models_subCancelVariety_of_addCommGroup (G : Type w) [AddCommGroup G] :
    @Variety.Models subZeroLanguage subCancelVariety G (subZeroStructureOfAddCommGroup G) := by
  let _ : subZeroLanguage.Structure G := subZeroStructureOfAddCommGroup G
  rintro e (rfl | rfl)
  · intro v; dsimp only [subCancelEqDiag] at v ⊢; change v 0 - v 0 = 0; exact sub_self (v 0)
  · intro v; dsimp only [subCancelEqInv] at v ⊢
    change v 0 - (v 0 - v 1) = v 1; exact sub_sub_cancel (v 0) (v 1)

/-- `ℤ` models `subCancelVariety`. -/
theorem models_subCancelVariety_int : subCancelVariety.Models ℤ :=
  models_subCancelVariety_of_addCommGroup ℤ

/-- `ULift.{w} ℤ` models `subCancelVariety`. -/
theorem models_subCancelVariety_uliftInt : subCancelVariety.Models (ULift.{w} ℤ) :=
  models_subCancelVariety_of_addCommGroup (ULift.{w} ℤ)

/-- `Variety.ModelCat.{0, 0, w} subCancelVariety` is nontrivial (contains `PUnit` and `ULift ℤ`).
-/
instance instNontrivialSubCancelVarietyModelCat :
    Nontrivial (Variety.ModelCat.{0, 0, w} subCancelVariety) :=
  nontrivial_modelCat_of_nontrivial_carrier (M := ULift.{w} ℤ)
    ((subCancelVariety.toQuasivariety_models_iff _).mpr models_subCancelVariety_uliftInt)

end SubCancelWitness

section EmptyWitness

/-- The unconstrained (axiom-free) variety over the empty language `Language.empty`. -/
def emptyVariety : Language.empty.Variety := ⟨∅⟩

/-- Definitional equality for `emptyVariety`. -/
theorem emptyVariety_def : emptyVariety = ⟨∅⟩ := rfl

/-- The equation set of `emptyVariety` is empty. -/
@[simp, grind =] theorem emptyVariety_equations : emptyVariety.equations = ∅ := rfl

/-- `Language.empty` has no closed terms. -/
theorem isEmpty_empty_term_empty : IsEmpty (Language.empty.Term Empty) :=
  ⟨fun t ↦ by cases t with | var e => exact e.elim | func f _ => exact f.elim⟩

/-- Negative witness: `emptyVariety` admits no syntactic Bourn–Janelidze–Roque terms. -/
theorem not_hasBournTerms_emptyVariety : ¬ emptyVariety.toQuasivariety.HasBournTerms := by
  rintro ⟨bt, hbt⟩
  have h0 : bt.arity = 0 := by
    by_contra hne; exact isEmpty_empty_term_empty.false (bt.const ⟨0, Nat.pos_of_ne_zero hne⟩)
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  have hBool : bt.HoldsIn Bool := hbt Bool ((emptyVariety.toQuasivariety_models_iff _).mpr
    fun _ he ↦ False.elim he)
  have hfn : (fun i : Fin bt.arity ↦ (bt.bin i).realize ![false, false]) =
      (fun i : Fin bt.arity ↦ (bt.bin i).realize ![false, true]) :=
    funext fun i ↦ (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim
  have hff := hBool.recon_eq false false
  rw [hfn, hBool.recon_eq false true] at hff; exact Bool.noConfusion hff

/-- Negative witness: `Variety.ModelCat.{0, 0, w} emptyVariety` is NOT Bourn-protomodular in any
carrier universe `w`. -/
theorem not_isBournProtomodular_emptyVariety :
    ¬ IsBournProtomodular (Variety.ModelCat.{0, 0, w} emptyVariety) := fun hPM ↦
  not_hasBournTerms_emptyVariety
    ((Variety.isBournProtomodular_max_iff_hasBournTerms.{0, 0, w} emptyVariety).mp hPM)

/-- `Variety.ModelCat.{0, 0, w} emptyVariety` is nontrivial (contains `PUnit` and `ULift Bool`). -/
instance instNontrivialEmptyVarietyModelCat :
    Nontrivial (Variety.ModelCat.{0, 0, w} emptyVariety) := by
  let _ : Language.empty.Structure (ULift.{w} Bool) := Language.emptyStructure
  exact nontrivial_modelCat_of_nontrivial_carrier (M := ULift.{w} Bool)
    ((emptyVariety.toQuasivariety_models_iff _).mpr fun _ he ↦ False.elim he)

/-- Positive non-vacuity witness: there exists a nontrivial Bourn-protomodular variety over
`Language.ring`. -/
theorem exists_nontrivial_variety_isBournProtomodular :
    ∃ V : Language.ring.Variety,
      Nontrivial (Variety.ModelCat.{0, 0, w} V) ∧
        V.toQuasivariety.HasBournTerms ∧ IsBournProtomodular (Variety.ModelCat.{0, 0, w} V) :=
  ⟨ringVariety, inferInstance, ringVariety_hasBournTerms, ringVariety_isBournProtomodular⟩

/-- Separation witness: there exists a nontrivial quasivariety over `Language.ring` that is regular
and Bourn-protomodular in every universe `w`, yet NOT Barr-exact. -/
theorem exists_nontrivial_quasivariety_protomodular_not_isBarrExact :
    ∃ Q : Language.ring.Quasivariety,
      Nontrivial (Quasivariety.ModelCat.{0, 0, w} Q) ∧
        Nonempty (Regular (Quasivariety.ModelCat.{0, 0, w} Q)) ∧ Q.HasBournTerms ∧
        IsBournProtomodular (Quasivariety.ModelCat.{0, 0, w} Q) ∧
        ¬ IsBarrExact (Quasivariety.ModelCat.{0, 0, w} Q) :=
  ⟨twoTorsionFreeRingQuasivariety, inferInstance, ⟨inferInstance⟩,
    twoTorsionFreeRingQuasivariety_hasBournTerms,
    twoTorsionFreeRingQuasivariety_isBournProtomodular,
    not_isBarrExact_twoTorsionFreeRingQuasivariety⟩

/-- Negative separation witness: there exists a nontrivial variety over `Language.empty` that has
no Bourn terms and is NOT Bourn-protomodular in any universe `w`. -/
theorem exists_nontrivial_variety_not_isBournProtomodular :
    ∃ V : Language.empty.Variety,
      Nontrivial (Variety.ModelCat.{0, 0, w} V) ∧
        ¬ V.toQuasivariety.HasBournTerms ∧ ¬ IsBournProtomodular (Variety.ModelCat.{0, 0, w} V) :=
  ⟨emptyVariety, inferInstance, not_hasBournTerms_emptyVariety,
    not_isBournProtomodular_emptyVariety⟩

end EmptyWitness

end FirstOrder.Language
