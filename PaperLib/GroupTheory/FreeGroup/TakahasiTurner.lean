module

public import PaperLib.GroupTheory.FreeGroup.FreeFactor
public import PaperLib.GroupTheory.FreeGroup.SchreierRank
public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import TauCeti.Combinatorics.Graph.Serre.Basic
import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import TauCeti.Combinatorics.Graph.Stallings.Basis
import TauCeti.Combinatorics.Graph.Stallings.Construction
import TauCeti.Combinatorics.Graph.Stallings.Coset.Comparison
import TauCeti.Combinatorics.Graph.Stallings.Coset.Containment
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Takahasi's Theorem, Imrich–Turner Stable Images, and Turner Groups

This module proves the free-factor restriction property `Subgroup.IsFreeFactor.of_le` via
Stallings graphs, **Takahasi's Theorem (1951)** (`IsFreeGroup.takahasi`, `FreeGroup.takahasi`) on
bounded-rank descending chains of subgroups of a free group, the **Imrich–Turner Stable Image
Theorem (1989)** (`MonoidHom.stableImage`,
`IsFreeGroup.exists_isFreeFactor_stableImage_subgroupOf_range_pow`,
`IsFreeGroup.map_stableImage_eq`, `IsFreeGroup.stableImageMulEquiv`,
`IsFreeGroup.isRetract_stableImage`, `IsFreeGroup.isFreeFactor_stableImage_of_injective`),
**Turner's Retract and Free-Factor Theorem (1996)**
(`IsFreeGroup.isTestElement_iff_forall_not_mem_isProperRetract`,
`IsFreeGroup.isMonoTestElement_iff_not_isSimpleElement`, `IsFreeGroup.isTurnerGroup`), and
**O'Neill's counterexample (2019)** (`BaumslagSolitar.not_isTurnerGroup_one_two`) showing that
the Baumslag–Solitar group $\mathrm{BS}(1, 2)$ is not a Turner group.

## Main declarations

- `Subgroup.IsFreeFactor.of_le`, `IsFreeGroup.takahasi`, `FreeGroup.takahasi`: free-factor
  restriction and Takahasi's theorem for bounded-rank antitone subgroup chains.
- `MonoidHom.endPow`, `MonoidHom.stableImage`,
  `IsFreeGroup.exists_isFreeFactor_stableImage_subgroupOf_range_pow`,
  `IsFreeGroup.map_stableImage_eq`, `IsFreeGroup.stableImageMulEquiv`,
  `IsFreeGroup.isRetract_stableImage`, `IsFreeGroup.isFreeFactor_stableImage_of_injective`,
  `IsFreeGroup.isProperFreeFactor_stableImage_of_injective_of_not_bijective`:
  endomorphism iterates and Imrich–Turner stable image theorems.
- `IsFreeGroup.isTestElement_iff_forall_not_mem_isProperRetract`,
  `IsFreeGroup.isMonoTestElement_iff_not_isSimpleElement`, `IsFreeGroup.isTurnerGroup`,
  `BaumslagSolitar.not_isTurnerGroup_one_two`: Turner's retract/free-factor theorems and O'Neill's
  non-Turner witness on `BaumslagSolitar 1 2`.

## References

* Dongxiao Zhao, Qiang Zhang, *A note on test elements for monomorphisms of free groups*,
  arXiv:2408.13449 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

section TakahasiTheorem

private lemma group_fg_of_surjective {G : Type u} {H : Type v} [Group G] [Group H]
    [Group.FG G] (f : G →* H) (hf : Function.Surjective f) : Group.FG H := by
  obtain ⟨S, hS_cl, hS_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  exact Group.fg_iff.mpr ⟨f '' S, by
    rw [← MonoidHom.map_closure, hS_cl, Subgroup.map_top_of_surjective _ hf], hS_fin.image _⟩

private lemma subgroup_fg_map {G : Type u} {H : Type v} [Group G] [Group H]
    {K : Subgroup G} (hK : K.FG) (f : G →* H) : (K.map f).FG := by
  have : Group.FG ↥K := hK
  let f' : ↥K →* ↥(K.map f) :=
    { toFun := fun x ↦ ⟨f x.val, Subgroup.mem_map_of_mem f x.property⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.val y.val) }
  exact group_fg_of_surjective f' fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private lemma rank_le_of_surjective {G : Type u} {H : Type v} [Group G] [Group H]
    [IsFreeGroup G] [Group.FG G] [IsFreeGroup H] [Group.FG H]
    {f : G →* H} (hf : Function.Surjective f) : Group.rank H ≤ Group.rank G := by
  let bG := IsFreeGroup.basis G
  have : Finite (IsFreeGroup.Generators G) := bG.finite_of_fg
  let bH := IsFreeGroup.basis H
  have hle := bH.card_le_of_surjective (f := f.comp bG.repr.symm.toMonoidHom)
    (hf.comp bG.repr.symm.surjective)
  rwa [← bH.rank_eq_nat_card, ← bG.rank_eq_nat_card] at hle

private noncomputable def mulEquiv_of_rank_eq {G : Type u} {H : Type v} [Group G] [Group H]
    [IsFreeGroup G] [Group.FG G] [IsFreeGroup H] [Group.FG H]
    (hrk : Group.rank G = Group.rank H) : G ≃* H := by
  let bG := IsFreeGroup.basis G; let bH := IsFreeGroup.basis H
  have : Finite (IsFreeGroup.Generators G) := bG.finite_of_fg
  have : Finite (IsFreeGroup.Generators H) := bH.finite_of_fg
  have : Fintype (IsFreeGroup.Generators G) := Fintype.ofFinite _
  have : Fintype (IsFreeGroup.Generators H) := Fintype.ofFinite _
  have hcard : Fintype.card (IsFreeGroup.Generators G) =
      Fintype.card (IsFreeGroup.Generators H) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← IsFreeGroup.rank_eq_card_generators G, ← IsFreeGroup.rank_eq_card_generators H, hrk]
  exact bG.repr.trans ((FreeGroup.freeGroupCongr (Fintype.equivOfCardEq hcard)).trans bH.repr.symm)

private lemma actionCategory_unique_lift {M : Type u} [Group M] {ι : Type u}
    (b : FreeGroupBasis ι M) (L : Subgroup M) {X : Type u} [Group X]
    (f : @Quiver.Labelling (CategoryTheory.ActionCategory M (M ⧸ L))
      ⟨fun a b' ↦ { i : ι // b i • a.back = b'.back }⟩ X) :
    ∃! F : CategoryTheory.Functor (CategoryTheory.ActionCategory M (M ⧸ L))
      (CategoryTheory.SingleObj X),
      ∀ (a b' : CategoryTheory.ActionCategory M (M ⧸ L))
        (g : { i : ι // b i • a.back = b'.back }),
        F.map (⟨b g.val, g.property⟩ : a ⟶ b') = f g := by
  classical
  let f' : ι → ((M ⧸ L) → X) ⋊[mulAutArrow] M := fun i ↦
    ⟨fun q ↦ (@f (CategoryTheory.Functor.elementsMk _ () _)
        (CategoryTheory.Functor.elementsMk _ () q) ⟨i, smul_inv_smul _ q⟩),
      b i⟩
  let F' : M →* ((M ⧸ L) → X) ⋊[mulAutArrow] M := b.lift f'
  have hF' : ∀ i : ι, F' (b i) = f' i := fun i ↦ by simp [F', FreeGroupBasis.lift]
  have uF' : ∀ G' : M →* ((M ⧸ L) → X) ⋊[mulAutArrow] M,
      (∀ i : ι, G' (b i) = f' i) → G' = F' := by
    intro G' hG'
    refine MonoidHom.ext fun x ↦ ?_
    rw [← b.repr.symm_apply_apply x]
    induction b.repr x using FreeGroup.induction_on with
    | one => simp
    | of i => rw [b.repr_symm_apply_of, hG' i, hF' i]
    | inv_of i _ => rw [map_inv, b.repr_symm_apply_of, map_inv, map_inv, hG' i, hF' i]
    | mul u v ihu ihv => rw [map_mul, map_mul, map_mul, ihu, ihv]
  refine ⟨CategoryTheory.ActionCategory.uncurry F' ?_, ?_, ?_⟩
  · suffices SemidirectProduct.rightHom.comp F' = MonoidHom.id _ from DFunLike.ext_iff.mp this
    refine MonoidHom.ext fun x ↦ ?_
    rw [← b.repr.symm_apply_apply x]
    induction b.repr x using FreeGroup.induction_on with
    | one => simp
    | of i => rw [b.repr_symm_apply_of, MonoidHom.comp_apply, hF' i]; rfl
    | inv_of i _ =>
      rw [map_inv, b.repr_symm_apply_of, map_inv, map_inv, MonoidHom.comp_apply, hF' i]; rfl
    | mul u v ihu ihv => rw [map_mul, map_mul, map_mul, ihu, ihv]
  · intro a b' e
    induction a with | mk a
    induction b' with | mk b'
    induction e with | mk i h
    change M ⧸ L at a b'
    change b i • a = b' at h
    change (F' (b i)).left _ = _
    rw [hF' i]
    cases inv_smul_eq_iff.mpr h.symm
    rfl
  · intro E hE
    have hcurry : CategoryTheory.ActionCategory.curry E = F' := by
      apply uF'
      intro i
      ext
      · convert! hE _ _ _
        rfl
      · rfl
    apply CategoryTheory.Functor.hext
    · intro; apply Unit.ext
    · have hF'_eq : ∀ (t : M ⧸ L) (g : M),
          (F' g).left t = E.map (CategoryTheory.ActionCategory.homOfPair t g) := by
        intro t g; rw [← hcurry]; rfl
      refine CategoryTheory.ActionCategory.cases ?_
      intro t g
      exact heq_of_eq (hF'_eq t g).symm

private lemma actionCategory_end_basis_of_subset {M : Type u} [Group M] {ι : Type u}
    (b : FreeGroupBasis ι M) {L : Subgroup M} {S : Set ι}
    (hJL : Subgroup.closure (b '' S) ≤ L) :
    ∃ (κ : Type u)
      (bE : FreeGroupBasis κ
        (CategoryTheory.End (CategoryTheory.ActionCategory.objEquiv M (M ⧸ L) ↑(1 : M))))
      (e_s : S → κ),
      ∀ s : S,
        (CategoryTheory.ActionCategory.endMulEquivSubgroup L (bE (e_s s))).val = b s.val := by
  classical
  let instFG : IsFreeGroupoid (CategoryTheory.ActionCategory M (M ⧸ L)) :=
    { quiverGenerators := ⟨fun a b' ↦ { i : ι // b i • a.back = b'.back }⟩
      of := fun e ↦ ⟨b e.val, e.property⟩
      unique_lift := fun f ↦ actionCategory_unique_lift b L f }
  let r₀ : CategoryTheory.ActionCategory M (M ⧸ L) :=
    CategoryTheory.ActionCategory.objEquiv M (M ⧸ L) ↑(1 : M)
  let r₀Gen : @IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _ := r₀
  let r₀' : Quiver.Symmetrify
      (@IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _) := r₀Gen
  have : Quiver.RootedConnected r₀' :=
    ⟨fun q ↦ @IsFreeGroupoid.path_nonempty_of_hom _ _ instFG r₀ q
      (CategoryTheory.nonempty_hom_of_preconnected_groupoid r₀ q)⟩
  let T := Quiver.geodesicSubtree r₀'
  let ginv : ∀ {a b' : CategoryTheory.ActionCategory M (M ⧸ L)}, (a ⟶ b') → (b' ⟶ a) :=
    fun {a b'} f ↦
      ⟨f.hom⁻¹, show f.hom⁻¹ • b'.back = a.back from inv_smul_eq_iff.mpr f.map_val.symm⟩
  have hginv_comp : ∀ {a b' : CategoryTheory.ActionCategory M (M ⧸ L)} (f : a ⟶ b'),
      CategoryTheory.CategoryStruct.comp (ginv f) f = CategoryTheory.CategoryStruct.id b' := by
    intro a b' f; change (⟨f.hom * f.hom⁻¹, _⟩ : b' ⟶ b') = ⟨1, _⟩; congr 1
    exact mul_inv_cancel f.hom
  have hcomp_ginv : ∀ {a b' : CategoryTheory.ActionCategory M (M ⧸ L)} (f : a ⟶ b'),
      CategoryTheory.CategoryStruct.comp f (ginv f) = CategoryTheory.CategoryStruct.id a := by
    intro a b' f; change (⟨f.hom⁻¹ * f.hom, _⟩ : a ⟶ a) = ⟨1, _⟩; congr 1
    exact inv_mul_cancel f.hom
  have hginv_id : ∀ x : CategoryTheory.ActionCategory M (M ⧸ L),
      ginv (CategoryTheory.CategoryStruct.id x) = CategoryTheory.CategoryStruct.id x := by
    intro x; change (⟨(1 : M)⁻¹, _⟩ : x ⟶ x) = ⟨1, _⟩; congr 1; exact inv_one
  let instArb : Quiver.Arborescence T :=
    show Quiver.Arborescence (Quiver.geodesicSubtree r₀') from inferInstance
  let V := WideSubquiver.toType
    (Quiver.Symmetrify (@IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _)) T
  let pathHom : ∀ {a : V}, Quiver.Path (Quiver.root T) a → (r₀ ⟶ a) :=
    @Quiver.Path.rec V _ (Quiver.root T) (fun (a : V) _ ↦ (r₀ ⟶ a))
      (CategoryTheory.CategoryStruct.id _)
      (fun _ f ih ↦ CategoryTheory.CategoryStruct.comp ih
        (Sum.recOn f.val (fun e ↦ @IsFreeGroupoid.of _ _ instFG _ _ e)
          (fun e ↦ ginv (@IsFreeGroupoid.of _ _ instFG _ _ e))))
  let treeHom : ∀ (a : CategoryTheory.ActionCategory M (M ⧸ L)), r₀ ⟶ a :=
    fun a ↦ pathHom (instArb.uniquePath a).default
  have htree_r₀ : treeHom r₀ = CategoryTheory.CategoryStruct.id r₀ := by
    dsimp only [treeHom]
    rw [((instArb.uniquePath r₀).uniq Quiver.Path.nil).symm]
  let loopAt : ∀ {a b' : CategoryTheory.ActionCategory M (M ⧸ L)},
      (a ⟶ b') → CategoryTheory.End r₀ :=
    fun {a b'} q ↦ CategoryTheory.End.of (CategoryTheory.CategoryStruct.comp (treeHom a)
      (CategoryTheory.CategoryStruct.comp q (ginv (treeHom b'))))
  have hloop_r₀ : ∀ q : r₀ ⟶ r₀, loopAt q = CategoryTheory.End.of q := by
    intro q; ext : 1
    change CategoryTheory.CategoryStruct.comp (treeHom r₀)
      (CategoryTheory.CategoryStruct.comp q (ginv (treeHom r₀))) = q
    rw [htree_r₀, hginv_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  have hloop_tree :
      ∀ {a b' : @IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _}
      (e : @Quiver.Hom _ instFG.quiverGenerators a b'),
      e ∈ Quiver.wideSubquiverSymmetrify T a b' →
      loopAt (@IsFreeGroupoid.of _ _ instFG a b' e) = 1 := by
    intro a b' e h
    let a₀ : CategoryTheory.ActionCategory M (M ⧸ L) := a
    let b₀ : CategoryTheory.ActionCategory M (M ⧸ L) := b'
    let q₀ : a₀ ⟶ b₀ := @IsFreeGroupoid.of _ _ instFG a b' e
    ext : 1
    change CategoryTheory.CategoryStruct.comp (treeHom a₀)
      (CategoryTheory.CategoryStruct.comp q₀ (ginv (treeHom b₀))) =
      CategoryTheory.CategoryStruct.id r₀
    have hstep : CategoryTheory.CategoryStruct.comp (treeHom a₀) q₀ = treeHom b₀ := by
      rcases h with h | h
      · have hp : (instArb.uniquePath b').default =
            Quiver.Path.cons (instArb.uniquePath a).default ⟨Sum.inl e, h⟩ :=
          ((instArb.uniquePath b').uniq _).symm
        dsimp only [treeHom]; rw [hp]
      · have hp : (instArb.uniquePath a).default =
            Quiver.Path.cons (instArb.uniquePath b').default ⟨Sum.inr e, h⟩ :=
          ((instArb.uniquePath a).uniq _).symm
        dsimp only [treeHom]; rw [hp]
        change CategoryTheory.CategoryStruct.comp
          (CategoryTheory.CategoryStruct.comp (treeHom b₀) (ginv q₀)) q₀ = treeHom b₀
        rw [CategoryTheory.Category.assoc, hginv_comp, CategoryTheory.Category.comp_id]
    rw [← CategoryTheory.Category.assoc, hstep, hcomp_ginv]
  let κ := ((Quiver.wideSubquiverEquivSetTotal <| Quiver.wideSubquiverSymmetrify T)ᶜ : Set _)
  let bT : FreeGroupBasis κ (CategoryTheory.End r₀) :=
    FreeGroupBasis.ofUniqueLift κ
      (fun e ↦ loopAt (@IsFreeGroupoid.of _ _ instFG e.val.left e.val.right e.val.hom))
      (by
        intro X _ f
        let f' : Quiver.Labelling
            (@IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _) X :=
          fun a b' e ↦
            if h : e ∈ Quiver.wideSubquiverSymmetrify T a b' then 1 else f ⟨⟨a, b', e⟩, h⟩
        rcases @IsFreeGroupoid.unique_lift _ _ instFG X _ f' with ⟨F', hF', uF'⟩
        have hmap_ginv : ∀ {x y : CategoryTheory.ActionCategory M (M ⧸ L)} (q : x ⟶ y),
            (F'.map (ginv q) : X) = (F'.map q : X)⁻¹ := by
          intro x y q
          apply (mul_eq_one_iff_inv_eq.mp _).symm
          have h := congrArg (fun m ↦ (F'.map m : X)) (hginv_comp q)
          rw [F'.map_comp, F'.map_id, CategoryTheory.SingleObj.comp_as_mul,
            CategoryTheory.SingleObj.id_as_one] at h
          exact h
        refine ⟨(CategoryTheory.SingleObj.toEnd X).symm.toMonoidHom.comp (F'.mapEnd _), ?_, ?_⟩
        · suffices ∀ {x y : CategoryTheory.ActionCategory M (M ⧸ L)} (q : x ⟶ y),
              F'.map (loopAt q).asHom = (F'.map q : X) by
            rintro ⟨⟨a, b', e⟩, h⟩
            let a₀ : CategoryTheory.ActionCategory M (M ⧸ L) := a
            let b₀ : CategoryTheory.ActionCategory M (M ⧸ L) := b'
            let q₀ : a₀ ⟶ b₀ := @IsFreeGroupoid.of _ _ instFG a b' e
            change (CategoryTheory.SingleObj.toEnd X).symm (F'.mapEnd r₀ (loopAt q₀)) =
              f ⟨⟨a, b', e⟩, h⟩
            rw [CategoryTheory.SingleObj.toEnd_symm_apply]
            change F'.map (loopAt q₀).asHom = f ⟨⟨a, b', e⟩, h⟩
            rw [this q₀, hF']
            exact dite_eq_right h
          intro x y q
          suffices ∀ {a : V} (p : Quiver.Path (Quiver.root T) a), F'.map (@pathHom a p) = 1 by
            have hx : F'.map (treeHom x) = 1 := @this x (instArb.uniquePath x).default
            have hy : F'.map (treeHom y) = 1 := @this y (instArb.uniquePath y).default
            change F'.map (CategoryTheory.CategoryStruct.comp (treeHom x)
              (CategoryTheory.CategoryStruct.comp q (ginv (treeHom y)))) = _
            rw [F'.map_comp, F'.map_comp, CategoryTheory.SingleObj.comp_as_mul,
              CategoryTheory.SingleObj.comp_as_mul, hx, hmap_ginv, hy,
              inv_one, mul_one, one_mul]
          intro a p
          induction p with
          | nil => exact F'.map_id _
          | @cons b₀ c₀ p e ih =>
            have hcm : (F'.map (CategoryTheory.CategoryStruct.comp (@pathHom _ p)
                (Sum.recOn e.val (fun e' ↦ @IsFreeGroupoid.of _ _ instFG _ _ e')
                  (fun e' ↦ ginv (@IsFreeGroupoid.of _ _ instFG _ _ e')))) : X) =
                (F'.map (Sum.recOn e.val (fun e' ↦ @IsFreeGroupoid.of _ _ instFG _ _ e')
                  (fun e' ↦ ginv (@IsFreeGroupoid.of _ _ instFG _ _ e'))) : X) *
                  (F'.map (@pathHom _ p) : X) :=
              (@CategoryTheory.Functor.map_comp (CategoryTheory.ActionCategory M (M ⧸ L)) _
                (CategoryTheory.SingleObj X) _ F' r₀
                (b₀ : CategoryTheory.ActionCategory M (M ⧸ L))
                (c₀ : CategoryTheory.ActionCategory M (M ⧸ L))
                (@pathHom _ p) _).trans
                (CategoryTheory.SingleObj.comp_as_mul (M := X) (F'.map (@pathHom _ p)) _)
            change (F'.map (CategoryTheory.CategoryStruct.comp (@pathHom _ p) _) : X) = 1
            rw [hcm, ih, mul_one]
            let b₁ : @IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _ := b₀
            let c₁ : @IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _ := c₀
            rcases e with ⟨e | e, eT⟩
            · dsimp only; exact (hF' b₁ c₁ e).trans (dite_eq_left (Or.inl eT))
            · let c₂ : CategoryTheory.ActionCategory M (M ⧸ L) := c₀
              let b₂ : CategoryTheory.ActionCategory M (M ⧸ L) := b₀
              let q₀ : c₂ ⟶ b₂ := @IsFreeGroupoid.of _ _ instFG c₁ b₁ e
              change (F'.map (ginv q₀) : X) = 1
              rw [hmap_ginv q₀, inv_eq_one]
              exact (hF' c₁ b₁ e).trans (dite_eq_left (Or.inr eT))
        · intro E hE
          let G_E : CategoryTheory.Functor (CategoryTheory.ActionCategory M (M ⧸ L))
              (CategoryTheory.SingleObj X) :=
            { obj := fun _ ↦ ()
              map := fun q ↦ E (loopAt q)
              map_id := fun a ↦ by
                have hid : loopAt (CategoryTheory.CategoryStruct.id a) = 1 := by
                  ext : 1
                  change CategoryTheory.CategoryStruct.comp (treeHom a)
                    (CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id a)
                      (ginv (treeHom a))) = CategoryTheory.CategoryStruct.id r₀
                  rw [CategoryTheory.Category.id_comp, hcomp_ginv]
                change E (loopAt (CategoryTheory.CategoryStruct.id a)) = 1
                rw [hid]; exact map_one E
              map_comp := fun p q ↦ by
                have hcomp : loopAt (CategoryTheory.CategoryStruct.comp p q) =
                    loopAt q * loopAt p := by
                  ext : 1
                  change CategoryTheory.CategoryStruct.comp (treeHom _)
                    (CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp p q)
                      (ginv (treeHom _))) = CategoryTheory.CategoryStruct.comp
                    (CategoryTheory.CategoryStruct.comp (treeHom _)
                      (CategoryTheory.CategoryStruct.comp p (ginv (treeHom _))))
                    (CategoryTheory.CategoryStruct.comp (treeHom _)
                      (CategoryTheory.CategoryStruct.comp q (ginv (treeHom _))))
                  simp only [CategoryTheory.Category.assoc]
                  rw [← CategoryTheory.Category.assoc (ginv (treeHom _)),
                    hginv_comp, CategoryTheory.Category.id_comp]
                change E (loopAt (CategoryTheory.CategoryStruct.comp p q)) =
                  E (loopAt q) * E (loopAt p)
                rw [hcomp, map_mul] }
          have hfun : G_E = F' := uF' G_E fun a b' e ↦ by
            change E (loopAt (@IsFreeGroupoid.of _ _ instFG a b' e)) = dite _ _ _
            split_ifs with h
            · rw [hloop_tree e h]; exact map_one E
            · exact hE ⟨⟨a, b', e⟩, h⟩
          ext x
          have hmap := congrArg (fun G ↦ G.map x.asHom) hfun
          change E (loopAt x.asHom) = F'.map x.asHom at hmap
          rwa [hloop_r₀] at hmap)
  have hbT : ∀ e : κ,
      bT e = loopAt (@IsFreeGroupoid.of _ _ instFG e.val.left e.val.right e.val.hom) := fun e ↦
    FreeGroup.lift_apply_of
  let genOf :
      S → @Quiver.Hom (@IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _)
        instFG.quiverGenerators r₀Gen r₀Gen := fun s ↦
    ⟨s.val, Quot.sound (by
      simp only [QuotientGroup.leftRel_apply, smul_eq_mul, mul_one, inv_mem_iff]
      exact hJL (Subgroup.subset_closure ⟨s.val, s.property, rfl⟩))⟩
  let eEnd := CategoryTheory.ActionCategory.endMulEquivSubgroup L
  have heEnd_loop : ∀ s : S,
      (eEnd (loopAt (@IsFreeGroupoid.of _ _ instFG r₀Gen r₀Gen (genOf s)))).val = b s.val :=
          fun s ↦ by
    rw [hloop_r₀]; rfl
  have hnot_tree : ∀ s : S,
      (⟨r₀Gen, r₀Gen, genOf s⟩ : Quiver.Total
        (@IsFreeGroupoid.Generators (CategoryTheory.ActionCategory M (M ⧸ L)) _)) ∈
        ((Quiver.wideSubquiverEquivSetTotal <|
          Quiver.wideSubquiverSymmetrify T)ᶜ : Set _) := fun s hmem ↦ by
    have h1 : b s.val = (1 : M) := by rw [← heEnd_loop s, hloop_tree (genOf s) hmem, map_one]; rfl
    have h2 := congrArg b.repr h1
    rw [b.repr_apply_coe, map_one] at h2
    exact FreeGroup.of_ne_one s.val h2
  let e_s : S → κ := fun s ↦ ⟨⟨r₀Gen, r₀Gen, genOf s⟩, hnot_tree s⟩
  exact ⟨κ, bT, e_s, fun s ↦ by rw [hbT (e_s s)]; exact heEnd_loop s⟩

/-- A free factor `J` of a free group `M` contained in an intermediate subgroup `J ≤ L ≤ M` is
also a free factor of `L`. -/
theorem Subgroup.IsFreeFactor.of_le {M : Type u} [Group M]
    {J L : Subgroup M} (hJL : J ≤ L) (hJM : J.IsFreeFactor) :
    (J.subgroupOf L).IsFreeFactor := by
  classical
  obtain ⟨ι, b, S, rfl⟩ := Subgroup.isFreeFactor_iff.mp hJM
  obtain ⟨κ, bT, e_s, heEnd_bT⟩ := actionCategory_end_basis_of_subset b hJL
  let eEnd := CategoryTheory.ActionCategory.endMulEquivSubgroup L
  have hsub_eq : (Subgroup.closure (bT '' Set.range e_s)).map eEnd.toMonoidHom =
      (Subgroup.closure (b '' S)).subgroupOf L := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      change (eEnd (bT (e_s s))).val ∈ Subgroup.closure (b '' S)
      rw [heEnd_bT]; exact Subgroup.subset_closure ⟨s.val, s.property, rfl⟩
    · rintro ⟨x, hxL⟩ hxJ
      have hmem_all : ∀ y ∈ Subgroup.closure (b '' S), ∀ hyL : y ∈ L,
          (⟨y, hyL⟩ : L) ∈ (Subgroup.closure (bT '' Set.range e_s)).map eEnd.toMonoidHom := by
        intro y hy
        induction hy using Subgroup.closure_induction with
        | mem z hz =>
          intro _; rcases hz with ⟨i, hi, rfl⟩
          exact ⟨bT (e_s ⟨i, hi⟩), Subgroup.subset_closure ⟨e_s ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, rfl⟩,
            Subtype.ext (heEnd_bT ⟨i, hi⟩)⟩
        | one =>
          intro h1L; rw [show (⟨1, h1L⟩ : L) = eEnd 1 from (map_one eEnd).symm]
          exact Subgroup.mem_map_of_mem _ (Subgroup.one_mem _)
        | mul a b' ha hb iha ihb =>
          intro _
          obtain ⟨pa, hpa, hpa_eq⟩ := iha (hJL ha)
          obtain ⟨pb, hpb, hpb_eq⟩ := ihb (hJL hb)
          exact ⟨pa * pb, Subgroup.mul_mem _ hpa hpb, by rw [map_mul, hpa_eq, hpb_eq]; rfl⟩
        | inv a ha iha =>
          intro _
          obtain ⟨pa, hpa, hpa_eq⟩ := iha (hJL ha)
          exact ⟨pa⁻¹, Subgroup.inv_mem _ hpa, by rw [map_inv, hpa_eq]; rfl⟩
      exact hmem_all x hxJ hxL
  rw [← hsub_eq]
  exact (eEnd.isFreeFactor_map_iff).mpr (bT.isFreeFactor_closure_image (Set.range e_s))

namespace IsFreeGroup

private def homMapPathCast {α : Type u} {Δ₀ Γ : TauCeti.StallingsGraph.{u, 0, 0} α}
    (ψk : Δ₀.Hom Γ) {a b : Δ₀.graph.V} {a' b' : Γ.graph.V}
    (ha : ψk.graphHom.mapV a = a') (hb : ψk.graphHom.mapV b = b')
    (p : Δ₀.graph.Path a b) : Γ.graph.Path a' b' :=
  ha ▸ hb ▸ (ψk.graphHom.toPrefunctor.mapPath p :
    Γ.graph.Path (ψk.graphHom.mapV a) (ψk.graphHom.mapV b))

private lemma homMapPathCast_isReduced {α : Type u} {Δ₀ Γ : TauCeti.StallingsGraph.{u, 0, 0} α}
    (ψk : Δ₀.Hom Γ) (hinjE : Function.Injective ψk.graphHom.mapE)
    {a b : Δ₀.graph.V} {a' b' : Γ.graph.V}
    (ha : ψk.graphHom.mapV a = a') (hb : ψk.graphHom.mapV b = b')
    (p : Δ₀.graph.Path a b) (hp : TauCeti.SerreGraph.Path.IsReduced Δ₀.graph p) :
    TauCeti.SerreGraph.Path.IsReduced Γ.graph (homMapPathCast ψk ha hb p) := by
  subst ha hb; exact (TauCeti.SerreGraph.Hom.isReduced_mapPath_iff Δ₀.graph ψk.graphHom
    (fun _ _ _ h ↦ hinjE h) p).mpr hp

private lemma homMapPathCast_darts {α : Type u} {Δ₀ Γ : TauCeti.StallingsGraph.{u, 0, 0} α}
    (ψk : Δ₀.Hom Γ) {a b : Δ₀.graph.V} {a' b' : Γ.graph.V}
    (ha : ψk.graphHom.mapV a = a') (hb : ψk.graphHom.mapV b = b')
    (p : Δ₀.graph.Path a b) :
    TauCeti.SerreGraph.Path.darts Γ.graph (homMapPathCast ψk ha hb p) =
      (TauCeti.SerreGraph.Path.darts Δ₀.graph p).map ψk.graphHom.mapE := by
  subst ha hb; exact TauCeti.SerreGraph.Hom.darts_mapPath Δ₀.graph ψk.graphHom p

private lemma homMapPathCast_read {α : Type u} {Δ₀ Γ : TauCeti.StallingsGraph.{u, 0, 0} α}
    (ψk : Δ₀.Hom Γ) {a b : Δ₀.graph.V} {a' b' : Γ.graph.V}
    (ha : ψk.graphHom.mapV a = a') (hb : ψk.graphHom.mapV b = b')
    (p : Δ₀.graph.Path a b) :
    Γ.read (homMapPathCast ψk ha hb p) = Δ₀.read p := by
  subst ha hb; exact ψk.read_mapPath p

private lemma freeFactor_of_injective_stallingsHom {α : Type u}
    {Δ₀ Γ : TauCeti.StallingsGraph.{u, 0, 0} α} (hΔ₀_fold : Δ₀.IsFolded)
    (hΔ₀_conn : Δ₀.graph.Connected) (hΓ_fold : Γ.IsFolded) (hΓ_conn : Γ.graph.Connected)
    (ψk : Δ₀.Hom Γ) (hinjV : Function.Injective ψk.graphHom.mapV) :
    ((Δ₀.subgroup Δ₀.base).subgroupOf (Γ.subgroup Γ.base)).IsFreeFactor := by
  have hinjE : Function.Injective ψk.graphHom.mapE :=
    ψk.injective_mapE_of_injective_mapV hΔ₀_fold hinjV
  obtain ⟨T_Δ⟩ := Δ₀.graph.exists_spanningTree hΔ₀_conn
  let S : Set Γ.graph.E := ψk.graphHom.mapE '' T_Δ.darts
  have hS_rev : ∀ e ∈ S, Γ.graph.rev e ∈ S := by
    rintro _ ⟨e, he, rfl⟩; exact ⟨Δ₀.graph.rev e, T_Δ.rev_mem e he, ψk.graphHom.map_rev e⟩
  have hlift : ∀ {b : Γ.graph.V} {va : Δ₀.graph.V} (p : Γ.graph.Path (ψk.graphHom.mapV va) b),
      (∀ d ∈ TauCeti.SerreGraph.Path.darts Γ.graph p, d ∈ S) →
      ∃ (vb : Δ₀.graph.V) (q : Δ₀.graph.Path va vb), ψk.graphHom.mapV vb = b ∧
        (∀ d ∈ TauCeti.SerreGraph.Path.darts Δ₀.graph q, d ∈ T_Δ.darts) ∧
        (TauCeti.SerreGraph.Path.darts Δ₀.graph q).map ψk.graphHom.mapE =
          TauCeti.SerreGraph.Path.darts Γ.graph p := by
    intro b va p
    induction p with
    | nil => intro _; exact ⟨va, Quiver.Path.nil, rfl, by simp, by simp⟩
    | @cons mid tgt p e ih =>
      intro hpS
      obtain ⟨vmid, q, hvmid, hqT, hq_darts⟩ := ih fun d hd ↦ hpS d
        (by rw [TauCeti.SerreGraph.Path.darts_cons]; exact List.mem_append_left _ hd)
      obtain ⟨e₀, he₀T, he₀_eq⟩ := hpS e.val (by rw [TauCeti.SerreGraph.Path.darts_cons]; simp)
      have hsrc_eq : Δ₀.graph.src e₀ = vmid :=
        hinjV (by rw [← ψk.graphHom.map_src, he₀_eq, e.property.1, hvmid])
      refine ⟨Δ₀.graph.tgt e₀, q.cons ⟨e₀, hsrc_eq, rfl⟩,
        by rw [← ψk.graphHom.map_tgt, he₀_eq, e.property.2], fun d hd ↦ ?_, by
          rw [TauCeti.SerreGraph.Path.darts_cons, TauCeti.SerreGraph.Path.darts_cons,
            List.map_append, hq_darts, List.map_singleton]
          dsimp only; rw [he₀_eq]⟩
      rw [TauCeti.SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hqT d hd
      · exact he₀T
  have hS_acyc : (Γ.graph.restrict S hS_rev).IsAcyclic := by
    rw [TauCeti.SerreGraph.isAcyclic_restrict_iff]
    intro u p hp_red hpS
    cases p with
    | nil => rfl
    | @cons mid _ p₀ e =>
      have hex_start : ∃ va : Δ₀.graph.V, ψk.graphHom.mapV va = u := by
        cases hd : TauCeti.SerreGraph.Path.darts Γ.graph (p₀.cons e) with
        | nil => exfalso; rw [TauCeti.SerreGraph.Path.darts_cons] at hd; simp at hd
        | cons d₀ _ =>
          have hd₀_head : d₀ ∈ (TauCeti.SerreGraph.Path.darts Γ.graph (p₀.cons e)).head? := by
            simp [hd]
          obtain ⟨e₀, _, rfl⟩ := hpS d₀ (by simp [hd])
          exact ⟨Δ₀.graph.src e₀, (ψk.graphHom.map_src e₀).symm.trans
            (TauCeti.SerreGraph.Path.src_eq_of_mem_head?_darts Γ.graph (p₀.cons e) hd₀_head)⟩
      obtain ⟨va, rfl⟩ := hex_start
      obtain ⟨vb, q, hvb, hqT, hq_darts⟩ := hlift (p₀.cons e) hpS
      let q' : Δ₀.graph.Path va va := q.cast rfl (hinjV hvb)
      have hq'_red : TauCeti.SerreGraph.Path.IsReduced Δ₀.graph q' := by
        dsimp only [q']
        rw [TauCeti.SerreGraph.Path.isReduced_iff_isChain, TauCeti.SerreGraph.Path.darts_cast]
        rw [TauCeti.SerreGraph.Path.isReduced_iff_isChain, ← hq_darts, List.isChain_map] at hp_red
        exact hp_red.imp fun a b hne hrev ↦ hne (by rw [← ψk.graphHom.map_rev, hrev])
      have hq'_eq : q' = Quiver.Path.nil :=
        T_Δ.eq_of_isReduced hq'_red (TauCeti.SerreGraph.Path.isReduced_nil Δ₀.graph va)
          (by dsimp only [q']; rw [TauCeti.SerreGraph.Path.darts_cast]; exact hqT) (by simp)
      have hd_nil : TauCeti.SerreGraph.Path.darts Γ.graph (p₀.cons e) = [] := by
        have h1 : TauCeti.SerreGraph.Path.darts Δ₀.graph q = [] := by
          simpa [q', TauCeti.SerreGraph.Path.darts_cast] using
            congrArg (TauCeti.SerreGraph.Path.darts Δ₀.graph) hq'_eq
        rw [← hq_darts, h1, List.map_nil]
      rw [TauCeti.SerreGraph.Path.darts_cons] at hd_nil
      simp at hd_nil
  obtain ⟨T_H, hT_sub⟩ := Γ.graph.exists_spanningTree_superset hΓ_conn S hS_rev hS_acyc
  let O_Δ : Set Δ₀.graph.E := { e | (Δ₀.label e).2 = true }
  let O_H : Set Γ.graph.E := { e | (Γ.label e).2 = true }
  have hO_Δ : Δ₀.graph.IsOrientation O_Δ := by
    rw [TauCeti.SerreGraph.isOrientation_iff]; intro e; simp [O_Δ, Δ₀.label_rev]
  have hO_H : Γ.graph.IsOrientation O_H := by
    rw [TauCeti.SerreGraph.isOrientation_iff]; intro e; simp [O_H, Γ.label_rev]
  have hnot_tree_map : ∀ e ∈ O_Δ \ T_Δ.darts, ψk.graphHom.mapE e ∈ O_H \ T_H.darts := by
    rintro e ⟨heO, heT⟩
    refine ⟨by change (Γ.label _).2 = true; rw [ψk.map_label]; exact heO, fun hin ↦ heT ?_⟩
    let pΔ := T_Δ.path (Δ₀.graph.src e) (Δ₀.graph.tgt e)
    let pH := homMapPathCast ψk (ψk.graphHom.map_src e).symm
      (ψk.graphHom.map_tgt Δ₀.graph e).symm pΔ
    have hpH_red : TauCeti.SerreGraph.Path.IsReduced Γ.graph pH :=
      homMapPathCast_isReduced ψk hinjE _ _ pΔ (T_Δ.isReduced_path _ _)
    have hpH_T : ∀ d ∈ TauCeti.SerreGraph.Path.darts Γ.graph pH, d ∈ T_H.darts := by
      intro d hd; rw [homMapPathCast_darts, List.mem_map] at hd
      rcases hd with ⟨d₀, hd₀, rfl⟩; exact hT_sub ⟨d₀, T_Δ.mem_of_mem_darts_path hd₀, rfl⟩
    have hp_eq : pH = (Γ.graph.dart (ψk.graphHom.mapE e)).toPath :=
      (T_H.eq_path hpH_red hpH_T).trans (T_H.path_src_tgt hin)
    have hdarts := congrArg (TauCeti.SerreGraph.Path.darts Γ.graph) hp_eq
    rw [homMapPathCast_darts, TauCeti.SerreGraph.Path.darts_toPath,
      TauCeti.SerreGraph.dart_val] at hdarts
    have he_mem : ψk.graphHom.mapE e ∈
        (TauCeti.SerreGraph.Path.darts Δ₀.graph pΔ).map ψk.graphHom.mapE := by
      rw [hdarts]; exact List.mem_singleton_self _
    rcases List.mem_map.mp he_mem with ⟨e', he', he'_eq⟩
    rw [← hinjE he'_eq]; exact T_Δ.mem_of_mem_darts_path he'
  have htreeLoop_eq : ∀ e : Δ₀.graph.E,
      Γ.treeLoopWord T_H Γ.base (ψk.graphHom.mapE e) = Δ₀.treeLoopWord T_Δ Δ₀.base e := by
    intro e
    have hpath_eq : ∀ a : Δ₀.graph.V,
        Γ.read (T_H.path Γ.base (ψk.graphHom.mapV a)) = Δ₀.read (T_Δ.path Δ₀.base a) := fun a ↦ by
      let pH := homMapPathCast ψk ψk.map_base rfl (T_Δ.path Δ₀.base a)
      have hpH_red : TauCeti.SerreGraph.Path.IsReduced Γ.graph pH :=
        homMapPathCast_isReduced ψk hinjE _ _ _ (T_Δ.isReduced_path _ _)
      have hpH_T : ∀ d ∈ TauCeti.SerreGraph.Path.darts Γ.graph pH, d ∈ T_H.darts := by
        intro d hd; rw [homMapPathCast_darts, List.mem_map] at hd
        rcases hd with ⟨d₀, hd₀, rfl⟩; exact hT_sub ⟨d₀, T_Δ.mem_of_mem_darts_path hd₀, rfl⟩
      rw [(T_H.eq_path hpH_red hpH_T).symm, homMapPathCast_read]
    have hpath_eq_rev : ∀ a : Δ₀.graph.V,
        Γ.read (T_H.path (ψk.graphHom.mapV a) Γ.base) = Δ₀.read (T_Δ.path a Δ₀.base) := fun a ↦ by
      rw [← T_H.reverse_path, Γ.read_reverse, hpath_eq a, ← T_Δ.reverse_path, Δ₀.read_reverse,
        inv_inv]
    rw [Γ.treeLoopWord_eq, Δ₀.treeLoopWord_eq, ψk.graphHom.map_src, ψk.graphHom.map_tgt,
      ψk.map_label, hpath_eq (Δ₀.graph.src e), hpath_eq_rev (Δ₀.graph.tgt e)]
  let bH_raw := Γ.freeGroupBasis T_H Γ.base hΓ_fold hO_H
  let bH := bH_raw.reindex (Equiv.ulift.{u}.symm)
  let J_set : Set (ULift.{u} ↥(O_H \ T_H.darts)) :=
    { f | ∃ e ∈ O_Δ \ T_Δ.darts, ψk.graphHom.mapE e = f.down.val }
  have hsub_eq : (Δ₀.subgroup Δ₀.base).subgroupOf (Γ.subgroup Γ.base) =
      Subgroup.closure (bH '' J_set) := by
    let sub_G := Γ.subgroup Γ.base
    apply Subgroup.map_injective sub_G.subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le ψk.subgroup_le]
    have hmap_cl : (Subgroup.closure (bH '' J_set)).map sub_G.subtype =
        Subgroup.closure ((fun e : ↥(O_Δ \ T_Δ.darts) ↦ Δ₀.treeLoopWord T_Δ Δ₀.base e.val) ''
          Set.univ) := by
      rw [MonoidHom.map_closure, Set.image_image]; congr 1; ext g
      simp only [Set.mem_image, J_set, Set.mem_ofPred_eq, Set.mem_univ, true_and, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨f, ⟨e, he, heq⟩, rfl⟩
        refine ⟨e, he, ?_⟩
        have hb : bH f = bH_raw f.down := rfl
        rw [hb, Γ.freeGroupBasis_apply, Subgroup.coe_subtype]
        simpa only [heq] using (htreeLoop_eq e).symm
      · rintro ⟨e, he, rfl⟩
        refine ⟨ULift.up ⟨ψk.graphHom.mapE e, hnot_tree_map e he⟩, ⟨e, he, rfl⟩, ?_⟩
        have hb : bH (ULift.up ⟨ψk.graphHom.mapE e, hnot_tree_map e he⟩) =
            bH_raw ⟨ψk.graphHom.mapE e, hnot_tree_map e he⟩ := rfl
        rw [hb, Γ.freeGroupBasis_apply, Subgroup.coe_subtype]; exact htreeLoop_eq e
    rw [hmap_cl, Set.image_univ]
    have hcl_rng : Subgroup.closure
        (Set.range (fun e : ↥(O_Δ \ T_Δ.darts) ↦ Δ₀.treeLoopWord T_Δ Δ₀.base e.val)) =
        (FreeGroup.lift (fun e : ↥(O_Δ \ T_Δ.darts) ↦ Δ₀.treeLoopWord T_Δ Δ₀.base e.val)).range :=
            by
      refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
      · rintro _ ⟨e, rfl⟩; exact ⟨FreeGroup.of e, FreeGroup.lift_apply_of⟩
      · rintro _ ⟨x, rfl⟩
        induction x using FreeGroup.induction_on with
        | one => rw [map_one]; exact Subgroup.one_mem _
        | of e => exact Subgroup.subset_closure ⟨e, FreeGroup.lift_apply_of.symm⟩
        | inv_of e _ =>
          rw [map_inv]
          exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨e, FreeGroup.lift_apply_of.symm⟩)
        | mul u v ihu ihv => rw [map_mul]; exact Subgroup.mul_mem _ ihu ihv
    rw [hcl_rng, Δ₀.range_lift_treeLoopWord T_Δ Δ₀.base hO_Δ]
  exact Subgroup.isFreeFactor_iff.mpr ⟨ULift.{u} ↥(O_H \ T_H.darts), bH, J_set, hsub_eq⟩

private lemma takahasi_step_freeGroup {α : Type u} {r : ℕ}
    {H : ℕ → Subgroup (FreeGroup α)} (hAnti : Antitone H)
    (hFG : ∀ k, (H k).FG) (hrank : ∀ k, Group.rank (H k) ≤ r)
    {I : Set ℕ} (hI : I.Infinite)
    {K : Subgroup (FreeGroup α)} (hK_fg : K.FG) (hK_le : K ≤ ⨅ k : ℕ, H k) :
    ∃ (J : Subgroup (FreeGroup α)) (I' : Set ℕ),
      I' ⊆ I ∧ I'.Infinite ∧ K ≤ J ∧ J ≤ ⨅ k : ℕ, H k ∧
      ∃ (hJ_fg : Group.FG ↥J), @Group.rank ↥J _ hJ_fg ≤ r ∧
      ∀ k ∈ I', (J.subgroupOf (H k)).IsFreeFactor := by
  classical
  obtain ⟨wsK, hwsK⟩ := TauCeti.StallingsGraph.exists_subgroup_stallingsGraph_eq hK_fg
  let Γ_K := TauCeti.StallingsGraph.stallingsGraph wsK
  have hΓ_K_fold : Γ_K.IsFolded := TauCeti.StallingsGraph.stallingsGraph_isFolded wsK
  have hΓ_K_core : Γ_K.graph.IsCore Γ_K.base := TauCeti.StallingsGraph.stallingsGraph_isCore wsK
  have hΓ_K_conn : Γ_K.graph.Connected := TauCeti.StallingsGraph.stallingsGraph_connected wsK
  choose wsH hwsH using fun k ↦ TauCeti.StallingsGraph.exists_subgroup_stallingsGraph_eq (hFG k)
  let Γ_H := fun k ↦ TauCeti.StallingsGraph.stallingsGraph (wsH k)
  have hΓ_H_fold : ∀ k, (Γ_H k).IsFolded := fun _ ↦ TauCeti.StallingsGraph.stallingsGraph_isFolded _
  have hΓ_H_core : ∀ k, (Γ_H k).graph.IsCore (Γ_H k).base := fun _ ↦
    TauCeti.StallingsGraph.stallingsGraph_isCore _
  have hΓ_H_conn : ∀ k, (Γ_H k).graph.Connected := fun _ ↦
    TauCeti.StallingsGraph.stallingsGraph_connected _
  let iso_K := Classical.choice (hwsK ▸
    TauCeti.StallingsGraph.nonempty_iso_subgroupGraph hΓ_K_fold hΓ_K_core)
  let iso_H := fun k ↦ Classical.choice ((hwsH k) ▸
    TauCeti.StallingsGraph.nonempty_iso_subgroupGraph (hΓ_H_fold k) (hΓ_H_core k))
  let φ : ∀ k, Γ_K.Hom (Γ_H k) := fun k ↦
    let hKH : K.subgroupGraph.Hom (H k).subgroupGraph :=
      ((K.nonempty_hom_subgroupGraph_iff (H k)).mpr (le_trans hK_le (iInf_le H k))).some
    ((iso_H k).symm.toHom).comp (hKH.comp iso_K.toHom)
  let relOf : I → (Γ_K.graph.V × Γ_K.graph.V → Prop) := fun k p ↦
    (φ k.val).graphHom.mapV p.1 = (φ k.val).graphHom.mapV p.2
  have : Infinite I := hI.to_subtype
  obtain ⟨R₀, hR₀_inf⟩ := Finite.exists_infinite_fiber relOf
  let I' : Set ℕ := Subtype.val '' { k : I | relOf k = R₀ }
  have hI'_sub : I' ⊆ I := by rintro _ ⟨k, _, rfl⟩; exact k.property
  have hI'_inf : I'.Infinite := (Set.infinite_coe_iff.mp hR₀_inf).image Subtype.val_injective.injOn
  obtain ⟨k₀, hk₀_mem⟩ := hI'_inf.nonempty
  have hk_rel : ∀ k ∈ I', ∀ x y : Γ_K.graph.V,
      (φ k).graphHom.mapV x = (φ k).graphHom.mapV y ↔ R₀ (x, y) := by
    rintro _ ⟨k', hk'_eq, rfl⟩ x y; rw [← hk'_eq]
  have hmapE_compat : ∀ {k₁ k₂ : ℕ}, k₁ ∈ I' → k₂ ∈ I' → ∀ {d₁ d₂ : Γ_K.graph.E},
      (φ k₁).graphHom.mapE d₁ = (φ k₁).graphHom.mapE d₂ →
      (φ k₂).graphHom.mapE d₁ = (φ k₂).graphHom.mapE d₂ := fun {k₁ k₂} hk₁ hk₂ {d₁ d₂} hd ↦ by
    have hsrc₁ := congrArg (Γ_H k₁).graph.src hd
    rw [(φ k₁).graphHom.map_src, (φ k₁).graphHom.map_src] at hsrc₁
    exact ((Γ_H k₂).isFolded_def.mp (hΓ_H_fold k₂)) _ _
      (by rw [(φ k₂).graphHom.map_src, (φ k₂).graphHom.map_src]; exact
        (hk_rel k₂ hk₂ _ _).mpr ((hk_rel k₁ hk₁ _ _).mp hsrc₁))
      (by rw [(φ k₂).map_label, (φ k₂).map_label, ← (φ k₁).map_label d₁,
        ← (φ k₁).map_label d₂, hd])
  let Δ₀ : TauCeti.StallingsGraph α :=
    { graph :=
        { V := Set.range (φ k₀).graphHom.mapV
          E := Set.range (φ k₀).graphHom.mapE
          src := fun e ↦ ⟨(Γ_H k₀).graph.src e.val,
            ⟨Γ_K.graph.src e.property.choose,
              ((φ k₀).graphHom.map_src e.property.choose).symm.trans
                (congrArg (Γ_H k₀).graph.src e.property.choose_spec)⟩⟩
          rev := fun e ↦ ⟨(Γ_H k₀).graph.rev e.val,
            ⟨Γ_K.graph.rev e.property.choose,
              ((φ k₀).graphHom.map_rev e.property.choose).trans
                (congrArg (Γ_H k₀).graph.rev e.property.choose_spec)⟩⟩
          rev_rev := fun e ↦ Subtype.ext ((Γ_H k₀).graph.rev_rev e.val)
          rev_ne := fun e h ↦ (Γ_H k₀).graph.rev_ne e.val (congrArg Subtype.val h) }
      base := ⟨(Γ_H k₀).base, Γ_K.base, (φ k₀).map_base⟩
      label := fun e ↦ (Γ_H k₀).label e.val
      label_rev := fun e ↦ (Γ_H k₀).label_rev e.val }
  have hΔ₀_fold : Δ₀.IsFolded := Δ₀.isFolded_def.mpr fun _ _ hs hl ↦
    Subtype.ext (((Γ_H k₀).isFolded_def.mp (hΓ_H_fold k₀)) _ _
      (congrArg Subtype.val hs) hl)
  let q₀ : Γ_K.Hom Δ₀ :=
    { graphHom :=
        { mapV := fun v ↦ ⟨(φ k₀).graphHom.mapV v, v, rfl⟩
          mapE := fun e ↦ ⟨(φ k₀).graphHom.mapE e, e, rfl⟩
          map_src := fun e ↦ Subtype.ext ((φ k₀).graphHom.map_src e)
          map_rev := fun e ↦ Subtype.ext ((φ k₀).graphHom.map_rev e) }
      map_base := Subtype.ext (φ k₀).map_base
      map_label := fun e ↦ (φ k₀).map_label e }
  have hΔ₀_conn : Δ₀.graph.Connected :=
    q₀.graphHom.connected_of_surjective (fun ⟨_, v, rfl⟩ ↦ ⟨v, rfl⟩) hΓ_K_conn
  let ψ : ∀ k ∈ I', Δ₀.Hom (Γ_H k) := fun k hk ↦
    { graphHom :=
        { mapV := fun v ↦ (φ k).graphHom.mapV v.property.choose
          mapE := fun e ↦ (φ k).graphHom.mapE e.property.choose
          map_src := fun e ↦ by
            rw [(φ k).graphHom.map_src]
            have hsrc_val :
                (Δ₀.graph.src e).val = (φ k₀).graphHom.mapV (Γ_K.graph.src e.property.choose) :=
              (congrArg (Γ_H k₀).graph.src e.property.choose_spec.symm).trans
                ((φ k₀).graphHom.map_src e.property.choose)
            exact (hk_rel k hk _ _).mpr ((hk_rel k₀ hk₀_mem _ _).mp
              (hsrc_val.symm.trans (Δ₀.graph.src e).property.choose_spec.symm))
          map_rev := fun e ↦ by
            have hrev_val : (φ k₀).graphHom.mapE (Δ₀.graph.rev e).property.choose =
                (φ k₀).graphHom.mapE (Γ_K.graph.rev e.property.choose) :=
              ((Δ₀.graph.rev e).property.choose_spec.trans
                (congrArg (Γ_H k₀).graph.rev e.property.choose_spec.symm)).trans
                ((φ k₀).graphHom.map_rev e.property.choose).symm
            exact (hmapE_compat hk₀_mem hk hrev_val).trans
                ((φ k).graphHom.map_rev e.property.choose) }
      map_base := ((hk_rel k hk _ _).mpr ((hk_rel k₀ hk₀_mem _ _).mp
        (Δ₀.base.property.choose_spec.trans (φ k₀).map_base.symm))).trans (φ k).map_base
      map_label := fun e ↦
        ((φ k).map_label e.property.choose).trans
          (((φ k₀).map_label e.property.choose).symm.trans
            (congrArg (Γ_H k₀).label e.property.choose_spec)) }
  have hψ_injV : ∀ k (hk : k ∈ I'), Function.Injective (ψ k hk).graphHom.mapV :=
    fun k hk v₁ v₂ h ↦ Subtype.ext (v₁.property.choose_spec.symm.trans
      (((hk_rel k₀ hk₀_mem _ _).mpr ((hk_rel k hk _ _).mp h)).trans v₂.property.choose_spec))
  have hΔ₀_ff_k : ∀ k ∈ I', ((Δ₀.subgroup Δ₀.base).subgroupOf (H k)).IsFreeFactor := fun k hk ↦ by
    rw [← hwsH k]
    exact freeFactor_of_injective_stallingsHom hΔ₀_fold hΔ₀_conn (hΓ_H_fold k) (hΓ_H_conn k)
      (ψ k hk) (hψ_injV k hk)
  let J := Δ₀.subgroup Δ₀.base
  have hKJ : K ≤ J := by
    rw [← hwsK]
    exact q₀.subgroup_le
  have hJ_le : J ≤ ⨅ k : ℕ, H k := by
    refine le_iInf fun m ↦ ?_; obtain ⟨k, hk, hmk⟩ := hI'_inf.exists_gt m
    have hJk : J ≤ H k := by
      rw [← hwsH k]
      exact (ψ k hk).subgroup_le
    exact le_trans hJk (hAnti (le_of_lt hmk))
  have hJ_fg_and_rank : ∃ (hJ_fg : Group.FG ↥J), @Group.rank ↥J _ hJ_fg ≤ r := by
    obtain ⟨ρ, hρ_rng, _⟩ := Subgroup.isRetract_iff_exists_end.mp (hΔ₀_ff_k k₀ hk₀_mem).isRetract
    have : Group.FG (H k₀) := hFG k₀
    have hJ_Hk₀ : J ≤ H k₀ := le_trans hJ_le (iInf_le H k₀)
    have hρ_mem : ∀ x : H k₀, (ρ x).val ∈ J := fun x ↦ by
      have hx : ρ x ∈ J.subgroupOf (H k₀) := hρ_rng ▸ ⟨x, rfl⟩
      exact hx
    let f : H k₀ →* J :=
      { toFun := fun x ↦ ⟨(ρ x).val, hρ_mem x⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y ↦ Subtype.ext (by simp) }
    have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
      have hy_sub : (⟨y, hJ_Hk₀ hy⟩ : H k₀) ∈ J.subgroupOf (H k₀) := hy
      obtain ⟨x, hx⟩ := hρ_rng.symm ▸ hy_sub
      exact ⟨x, Subtype.ext (congrArg (Subtype.val : ↥(H k₀) → FreeGroup α) hx)⟩
    have hJ_fg : Group.FG ↥J := group_fg_of_surjective f hf_surj
    exact ⟨hJ_fg, le_trans (rank_le_of_surjective hf_surj) (hrank k₀)⟩
  obtain ⟨hJ_fg, hJ_rank⟩ := hJ_fg_and_rank
  exact ⟨J, I', hI'_sub, hI'_inf, hKJ, hJ_le, hJ_fg, hJ_rank, hΔ₀_ff_k⟩

end IsFreeGroup

namespace FreeGroup

/-- **Takahasi's Theorem (Free-Group Form)**: if `H : ℕ → Subgroup (FreeGroup α)` is an antitone
chain of finitely generated subgroups with `Group.rank (H k) ≤ r`, then `⨅ k, H k` is finitely
generated of rank `≤ r`, and for all sufficiently large `k`, `(⨅ i, H i).subgroupOf (H k)` is a
free factor of `H k`. -/
theorem takahasi {α : Type u} {r : ℕ}
    {H : ℕ → Subgroup (FreeGroup α)} (hAnti : Antitone H)
    (hFG : ∀ k, (H k).FG) (hrank : ∀ k, Group.rank (H k) ≤ r) :
    ∃ (hfg : Group.FG ↥(⨅ k : ℕ, H k)),
      @Group.rank ↥(⨅ k : ℕ, H k) _ hfg ≤ r ∧
      ∃ N : ℕ, ∀ k ≥ N, ((⨅ i : ℕ, H i).subgroupOf (H k)).IsFreeFactor := by
  classical
  have hbuild : ∀ d : ℕ,
      ∃ (J : Subgroup (FreeGroup α)) (I : Set ℕ),
        I.Infinite ∧ J ≤ ⨅ k : ℕ, H k ∧
        ∃ (hJ_fg : Group.FG ↥J), @Group.rank ↥J _ hJ_fg ≤ r ∧
        (∀ k ∈ I, (J.subgroupOf (H k)).IsFreeFactor) ∧
        (J = ⨅ k : ℕ, H k ∨ d ≤ @Group.rank ↥J _ hJ_fg) := by
    intro d; induction d with
    | zero =>
      obtain ⟨J, I, _, hI, _, hJ_le, hJ_fg, hJ_rk, hJ_ff⟩ :=
        IsFreeGroup.takahasi_step_freeGroup hAnti hFG hrank Set.infinite_univ (K := ⊥)
          inferInstance bot_le
      exact ⟨J, I, hI, hJ_le, hJ_fg, hJ_rk, hJ_ff, Or.inr (Nat.zero_le _)⟩
    | succ d ih =>
      obtain ⟨J, I, hI, hJ_le, hJ_fg, hJ_rk, hJ_ff, hcase⟩ := ih
      rcases hcase with hJ_eq | hd
      · exact ⟨J, I, hI, hJ_le, hJ_fg, hJ_rk, hJ_ff, Or.inl hJ_eq⟩
      · by_cases heq : J = ⨅ k : ℕ, H k
        · exact ⟨J, I, hI, hJ_le, hJ_fg, hJ_rk, hJ_ff, Or.inl heq⟩
        · have hex : ∃ g ∈ ⨅ k : ℕ, H k, g ∉ J := by
            by_contra! hsub; exact heq (le_antisymm hJ_le fun x hx ↦ hsub x hx)
          obtain ⟨g, hg_inf, hg_nJ⟩ := hex
          have : Group.FG ↥J := hJ_fg
          have hzg : (Subgroup.zpowers g).FG := inferInstance
          have hK_fg : (J ⊔ Subgroup.zpowers g).FG := Subgroup.FG.sup hJ_fg hzg
          have hK_le : J ⊔ Subgroup.zpowers g ≤ ⨅ k : ℕ, H k :=
            sup_le hJ_le (Subgroup.zpowers_le.mpr hg_inf)
          obtain ⟨J', I', hI'_sub, hI'_inf, hKJ', hJ'_le, hJ'_fg, hJ'_rk, hJ'_ff⟩ :=
            IsFreeGroup.takahasi_step_freeGroup hAnti hFG hrank hI hK_fg hK_le
          refine ⟨J', I', hI'_inf, hJ'_le, hJ'_fg, hJ'_rk, hJ'_ff, Or.inr ?_⟩
          obtain ⟨k, hk'⟩ := hI'_inf.nonempty; have hk : k ∈ I := hI'_sub hk'
          have : Group.FG (H k) := hFG k; have : Group.FG ↥J := hJ_fg; have : Group.FG ↥J' := hJ'_fg
          have : Group.IsHopfian ↥J' := IsFreeGroup.isHopfian ↥J'
          have hJJ' : J ≤ J' := le_trans le_sup_left hKJ'
          have hJ'_Hk : J' ≤ H k := le_trans hJ'_le (iInf_le H k)
          obtain ⟨ρ, hρ_rng, hρ_fix⟩ :=
            Subgroup.isRetract_iff_exists_end.mp (hJ_ff k hk).isRetract
          let incl : J' →* H k := Subgroup.inclusion hJ'_Hk
          have hρ_mem : ∀ x : J', (ρ (incl x)).val ∈ J := fun x ↦ by
            have hx : ρ (incl x) ∈ J.subgroupOf (H k) := hρ_rng ▸ ⟨incl x, rfl⟩
            exact hx
          let ρ' : J' →* J' :=
            { toFun := fun x ↦ ⟨(ρ (incl x)).val, hJJ' (hρ_mem x)⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun x y ↦ Subtype.ext (by simp) }
          have hret_JJ' : (J.subgroupOf J').IsRetract := by
            refine Subgroup.isRetract_iff_exists_end.mpr ⟨ρ', ?_, fun x hx ↦ ?_⟩
            · ext ⟨x, _⟩
              simp only [MonoidHom.mem_range, Subgroup.mem_subgroupOf, ρ', MonoidHom.coe_mk,
                OneHom.coe_mk, Subtype.mk.injEq]
              exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ hρ_mem y, fun hxJ ↦
                ⟨⟨x, hJJ' hxJ⟩, congrArg (Subtype.val : ↥(H k) → FreeGroup α)
                  (hρ_fix ⟨x, hJ'_Hk (hJJ' hxJ)⟩ hxJ)⟩⟩
            · exact Subtype.ext (congrArg (Subtype.val : ↥(H k) → FreeGroup α)
                (hρ_fix ⟨x.val, hJ'_Hk x.property⟩ hx))
          let f' : J' →* J :=
            { toFun := fun x ↦ ⟨(ρ (incl x)).val, hρ_mem x⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun x y ↦ Subtype.ext (by simp) }
          have hf'_surj : Function.Surjective f' := fun ⟨y, hy⟩ ↦
            ⟨⟨y, hJJ' hy⟩, Subtype.ext (congrArg (Subtype.val : ↥(H k) → FreeGroup α)
              (hρ_fix ⟨y, hJ'_Hk (hJJ' hy)⟩ hy))⟩
          have hle_rk : @Group.rank ↥J _ hJ_fg ≤ @Group.rank ↥J' _ hJ'_fg :=
            rank_le_of_surjective hf'_surj
          have hne_rk : @Group.rank ↥J _ hJ_fg ≠ @Group.rank ↥J' _ hJ'_fg := fun hrk_eq ↦ by
            have htop_J : J.subgroupOf J' = ⊤ :=
              Subgroup.IsRetract.eq_top_of_mulEquiv hret_JJ'
                ((Subgroup.subgroupOfEquivOfLe hJJ').trans (mulEquiv_of_rank_eq hrk_eq))
            have hg_in : (⟨g, hKJ' (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))⟩ : J') ∈
                J.subgroupOf J' := htop_J.symm ▸ Subgroup.mem_top _
            exact hg_nJ hg_in
          omega
  obtain ⟨J, I, hI, hJ_le, hJ_fg, hJ_rk, hJ_ff, hcase⟩ := hbuild (r + 1)
  have hJ_eq : J = ⨅ k : ℕ, H k := by
    rcases hcase with h | h
    · exact h
    · exfalso; exact Nat.not_succ_le_self r (le_trans h hJ_rk)
  subst hJ_eq
  refine ⟨hJ_fg, hJ_rk, ?_⟩
  obtain ⟨N, hN⟩ := hI.nonempty
  refine ⟨N, fun k hk ↦ ?_⟩
  have : Group.FG (H N) := hFG N; have : Group.FG (H k) := hFG k
  have hle_kN : H k ≤ H N := hAnti hk
  have hff_N :
      (((⨅ i : ℕ, H i).subgroupOf (H N)).subgroupOf ((H k).subgroupOf (H N))).IsFreeFactor :=
    Subgroup.IsFreeFactor.of_le (Subgroup.subgroupOf_mono (H N) (iInf_le H k)) (hJ_ff N hN)
  let e_k : (H k).subgroupOf (H N) ≃* H k := Subgroup.subgroupOfEquivOfLe hle_kN
  have hmap : (((⨅ i : ℕ, H i).subgroupOf (H N)).subgroupOf ((H k).subgroupOf (H N))).map
      e_k.toMonoidHom = (⨅ i : ℕ, H i).subgroupOf (H k) := by
    ext ⟨x, hx⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
        have hyx' : y.val.val = x := congrArg Subtype.val hyx
        rw [← hyx']; exact hy,
      fun hx_inf ↦ ⟨⟨⟨x, hle_kN hx⟩, hx⟩, hx_inf, rfl⟩⟩
  rw [← hmap]; exact (e_k.isFreeFactor_map_iff).mpr hff_N

end FreeGroup

namespace IsFreeGroup

/-- **Takahasi's Theorem (1951)**: for any antitone chain `H : ℕ → Subgroup G` of finitely generated
subgroups of a free group `G` with `Group.rank (H k) ≤ r`, the intersection `⨅ k, H k` is finitely
generated of rank `≤ r`, and for all sufficiently large `k`, `(⨅ i, H i).subgroupOf (H k)` is a
free factor of `H k`. -/
theorem takahasi {G : Type u} [Group G] [IsFreeGroup G] {r : ℕ}
    {H : ℕ → Subgroup G} (hAnti : Antitone H)
    (hFG : ∀ k, Group.FG (H k)) (hrank : ∀ k, Group.rank (H k) ≤ r) :
    ∃ (hfg : Group.FG ↥(⨅ k : ℕ, H k)),
      @Group.rank ↥(⨅ k : ℕ, H k) _ hfg ≤ r ∧
      ∃ N : ℕ, ∀ k ≥ N, ((⨅ i : ℕ, H i).subgroupOf (H k)).IsFreeFactor := by
  let e : G ≃* FreeGroup (Generators G) := toFreeGroup G
  let H' : ℕ → Subgroup (FreeGroup (Generators G)) := fun k ↦ (H k).map e.toMonoidHom
  have hAnti' : Antitone H' := fun i j hij ↦ Subgroup.map_mono (hAnti hij)
  have hFG' : ∀ k, (H' k).FG := fun k ↦ subgroup_fg_map (hFG k) e.toMonoidHom
  have hrank' : ∀ k, Group.rank (H' k) ≤ r := fun k ↦ by
    have := hFG k
    rw [← Group.rank_congr (Subgroup.equivMapOfInjective (H k) e.toMonoidHom e.injective)]
    exact hrank k
  obtain ⟨hfg', hrk', N, hff'⟩ := FreeGroup.takahasi hAnti' hFG' hrank'
  let H_inf : Subgroup G := ⨅ k : ℕ, H k
  let H'_inf : Subgroup (FreeGroup (Generators G)) := ⨅ k : ℕ, H' k
  have hinf_eq : H_inf.map e.toMonoidHom = H'_inf := by
    ext y
    change (∃ x ∈ ⨅ k : ℕ, H k, e x = y) ↔ y ∈ ⨅ k : ℕ, H' k
    simp only [H', Subgroup.mem_map, Subgroup.mem_iInf]
    exact ⟨fun ⟨x, hx, hxy⟩ k ↦ ⟨x, hx k, hxy⟩, fun hy ↦ ⟨e.symm y, fun k ↦ by
      obtain ⟨x, hxk, hxy⟩ := hy k
      obtain rfl : x = e.symm y := e.injective (by simpa using hxy); exact hxk,
      e.apply_symm_apply y⟩⟩
  let e_inf : H_inf ≃* H'_inf :=
    (Subgroup.equivMapOfInjective H_inf e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr hinf_eq)
  have : Group.FG H'_inf := hfg'
  have hfg : Group.FG H_inf := group_fg_of_surjective e_inf.symm.toMonoidHom e_inf.symm.surjective
  refine ⟨hfg, ?_, N, fun k hk ↦ ?_⟩
  · rw [Group.rank_congr e_inf]; exact hrk'
  · let e_Hk : H k ≃* H' k := Subgroup.equivMapOfInjective (H k) e.toMonoidHom e.injective
    have hmap : ((⨅ i : ℕ, H i).subgroupOf (H k)).map e_Hk.toMonoidHom =
        (⨅ i : ℕ, H' i).subgroupOf (H' k) := by
      ext ⟨y, hy⟩; rw [Subgroup.mem_map]
      simp only [Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hz ↦ ?_⟩
      · have hxy' : e x.val = y := congrArg Subtype.val hxy
        rw [← hxy', Subgroup.mem_iInf] at *; exact fun i ↦ Subgroup.mem_map_of_mem _ (hx i)
      · rcases Subgroup.mem_map.mp hy with ⟨z, hzHk, hzy⟩
        refine ⟨⟨z, hzHk⟩, Subgroup.mem_iInf.mpr fun i ↦ ?_, Subtype.ext hzy⟩
        obtain ⟨w, hwi, hwy⟩ := Subgroup.mem_map.mp (Subgroup.mem_iInf.mp hz i)
        exact e.injective (hwy.trans hzy.symm) ▸ hwi
    exact (e_Hk.isFreeFactor_map_iff).mp (hmap ▸ hff' k hk)

end IsFreeGroup
end TakahasiTheorem

section StableImageAndTurner

/-- The $k$-fold iterate $\varphi^k : G \to^* G$ of a group endomorphism. -/
def MonoidHom.endPow {G : Type*} [Group G] (φ : G →* G) : ℕ → (G →* G)
  | 0 => MonoidHom.id G
  | k + 1 => φ.comp (φ.endPow k)

/-- Zero-th iterate of a group endomorphism is the identity. -/
@[simp] theorem MonoidHom.endPow_zero {G : Type*} [Group G] (φ : G →* G) :
    φ.endPow 0 = MonoidHom.id G := by rfl

/-- Successor iterate of a group endomorphism. -/
@[simp] theorem MonoidHom.endPow_succ {G : Type*} [Group G] (φ : G →* G) (k : ℕ) :
    φ.endPow (k + 1) = φ.comp (φ.endPow k) := by rfl

/-- First iterate of a group endomorphism is the endomorphism itself. -/
theorem MonoidHom.endPow_one {G : Type*} [Group G] (φ : G →* G) :
    φ.endPow 1 = φ := by simp [endPow]

/-- Right-composition form of the successor iterate of a group endomorphism. -/
theorem MonoidHom.endPow_succ_right {G : Type*} [Group G] (φ : G →* G) (k : ℕ) :
    φ.endPow (k + 1) = (φ.endPow k).comp φ := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg φ.comp ih).trans (MonoidHom.comp_assoc _ _ _).symm

/-- Any fixed point of `φ` is fixed by every iterate `φ.endPow k`. -/
theorem MonoidHom.endPow_apply_of_fix {G : Type*} [Group G] {φ : G →* G} {x : G}
    (hx : φ x = x) (k : ℕ) : φ.endPow k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [endPow, ih, hx]

/-- The **stable image** $\bigcap_{k \ge 0} \varphi^k(G)$ of an endomorphism `φ : G →* G`. -/
def MonoidHom.stableImage {G : Type*} [Group G] (φ : G →* G) : Subgroup G :=
  ⨅ k : ℕ, (φ.endPow k).range

/-- Definitional unfolding of `MonoidHom.stableImage`. -/
theorem MonoidHom.stableImage_def {G : Type*} [Group G] (φ : G →* G) :
    φ.stableImage = ⨅ k : ℕ, (φ.endPow k).range := by rfl

/-- Membership characterization for `MonoidHom.stableImage`. -/
@[simp, grind =] theorem MonoidHom.mem_stableImage_iff {G : Type*} [Group G]
    (φ : G →* G) {x : G} : x ∈ φ.stableImage ↔ ∀ k : ℕ, x ∈ (φ.endPow k).range :=
  Subgroup.mem_iInf

/-- The stable image of `φ` is contained in the range of `φ.endPow k` for every `k`. -/
theorem MonoidHom.stableImage_le_range_pow {G : Type*} [Group G] (φ : G →* G) (k : ℕ) :
    φ.stableImage ≤ (φ.endPow k).range := iInf_le (fun n ↦ (φ.endPow n).range) k

/-- The stable image of `φ` is contained in `φ.range`. -/
theorem MonoidHom.stableImage_le_range {G : Type*} [Group G] (φ : G →* G) :
    φ.stableImage ≤ φ.range := by simpa using φ.stableImage_le_range_pow 1

/-- The stable image of `φ` is forward-invariant under `φ`. -/
theorem MonoidHom.map_stableImage_le {G : Type*} [Group G] (φ : G →* G) :
    φ.stableImage.map φ ≤ φ.stableImage := by
  rintro _ ⟨x, hx, rfl⟩; change x ∈ φ.stableImage at hx
  rw [MonoidHom.mem_stableImage_iff] at hx ⊢
  rintro (_ | k); · simp
  · obtain ⟨y, rfl⟩ := hx k; exact ⟨y, rfl⟩

/-- The stable image of the identity endomorphism is `⊤`. -/
@[simp] theorem MonoidHom.stableImage_id (G : Type*) [Group G] :
    (MonoidHom.id G).stableImage = ⊤ := by
  ext x; simp only [MonoidHom.mem_stableImage_iff, Subgroup.mem_top, iff_true]
  intro k; induction k with
  | zero => exact ⟨x, rfl⟩
  | succ _ ih => obtain ⟨y, rfl⟩ := ih; exact ⟨y, rfl⟩

namespace IsFreeGroup

variable {G : Type u} [Group G] [IsFreeGroup G] [Group.FG G]

private lemma antitone_nat_eventually_const {f : ℕ → ℕ} (hf : Antitone f) :
    ∃ N : ℕ, ∀ k ≥ N, f k = f N := by
  have hrec : ∀ m n : ℕ, f n ≤ m → ∃ N ≥ n, ∀ k ≥ N, f k = f N := by
    intro m; induction m with
    | zero =>
      intro n hn
      exact ⟨n, le_rfl, fun k hk ↦
        (Nat.eq_zero_of_le_zero (le_trans (hf hk) hn)).trans (Nat.eq_zero_of_le_zero hn).symm⟩
    | succ m ih =>
      intro n hn
      by_cases hconst : ∀ k ≥ n, f k = f n
      · exact ⟨n, le_rfl, hconst⟩
      · push Not at hconst; obtain ⟨k₀, hnk₀, hne⟩ := hconst
        have hlt : f k₀ ≤ m := by have := hf hnk₀; omega
        obtain ⟨N, hk₀N, hst⟩ := ih k₀ hlt
        exact ⟨N, le_trans hnk₀ hk₀N, hst⟩
  obtain ⟨N, _, hN⟩ := hrec (f 0) 0 le_rfl
  exact ⟨N, hN⟩

/-- **Imrich–Turner Stable Image Theorem (1989)**: for any endomorphism `φ : G →* G` of a finitely
generated free group, `φ.stableImage` is finitely generated of rank `≤ Group.rank G`, and for all
sufficiently large `k`, `(φ.stableImage.subgroupOf (φ.endPow k).range)` is a free factor of
`(φ.endPow k).range`. -/
theorem exists_isFreeFactor_stableImage_subgroupOf_range_pow (φ : G →* G) :
    ∃ (hfg : Group.FG ↥φ.stableImage),
      @Group.rank ↥φ.stableImage _ hfg ≤ Group.rank G ∧
      ∃ N : ℕ, ∀ k ≥ N, (φ.stableImage.subgroupOf (φ.endPow k).range).IsFreeFactor := by
  let H : ℕ → Subgroup G := fun k ↦ (φ.endPow k).range
  have hAnti : Antitone H := antitone_nat_of_succ_le fun k ↦ by
    rintro _ ⟨x, rfl⟩; exact ⟨φ x, by rw [MonoidHom.endPow_succ_right, MonoidHom.comp_apply]⟩
  have hFG : ∀ k, Group.FG (H k) := fun _ ↦ inferInstance
  have hrank : ∀ k, Group.rank (H k) ≤ Group.rank G := fun k ↦
    rank_le_of_surjective (φ.endPow k).rangeRestrict_surjective
  exact IsFreeGroup.takahasi hAnti hFG hrank

/-- For any endomorphism `φ` of a finitely generated free group `G`, `φ` maps `φ.stableImage`
onto itself: `φ.stableImage.map φ = φ.stableImage`. -/
theorem map_stableImage_eq (φ : G →* G) :
    φ.stableImage.map φ = φ.stableImage := by
  classical
  refine le_antisymm φ.map_stableImage_le ?_
  rcases exists_isFreeFactor_stableImage_subgroupOf_range_pow φ with ⟨hfgS, _, N₀, hff⟩
  let H : ℕ → Subgroup G := fun k ↦ (φ.endPow k).range
  have hFG : ∀ k, Group.FG (H k) := fun _ ↦ inferInstance
  have hAnti_rk : Antitone (fun k ↦ @Group.rank (H k) _ (hFG k)) :=
    antitone_nat_of_succ_le fun k ↦ by
      let step : H k →* H (k + 1) :=
        { toFun := fun x ↦ ⟨φ x.val, by obtain ⟨y, hy⟩ := x.property; exact ⟨y, congrArg φ hy⟩⟩
          map_one' := Subtype.ext (map_one φ)
          map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.val y.val) }
      have hstep_surj : Function.Surjective step := by
        rintro ⟨_, ⟨y, rfl⟩⟩; exact ⟨⟨φ.endPow k y, ⟨y, rfl⟩⟩, rfl⟩
      exact rank_le_of_surjective hstep_surj
  obtain ⟨N₁, hN₁⟩ := antitone_nat_eventually_const hAnti_rk
  let N := max N₀ N₁
  have hffN : (φ.stableImage.subgroupOf (H N)).IsFreeFactor := hff N (le_max_left _ _)
  have : Group.FG ↥φ.stableImage := hfgS
  have hrk_eq : Group.rank (H N) = Group.rank (H (N + 1)) :=
    (hN₁ N (le_max_right _ _)).trans
      (hN₁ (N + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))).symm
  let ψ : H N →* H (N + 1) :=
    { toFun := fun x ↦ ⟨φ x.val, by obtain ⟨y, hy⟩ := x.property; exact ⟨y, congrArg φ hy⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.val y.val) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, ⟨y, rfl⟩⟩; exact ⟨⟨φ.endPow N y, ⟨y, rfl⟩⟩, rfl⟩
  have hψ_bij : Function.Bijective ψ := by
    let e_rng : H (N + 1) ≃* H N := mulEquiv_of_rank_eq hrk_eq.symm
    have : Group.IsHopfian (H N) := IsFreeGroup.isHopfian (H N)
    have hcomp_inj := Group.IsHopfian.injective_of_surjective
      (φ := e_rng.toMonoidHom.comp ψ) (e_rng.surjective.comp hψ_surj)
    exact ⟨fun a b h ↦ hcomp_inj (congrArg e_rng h), hψ_surj⟩
  let e_ψ : H N ≃* H (N + 1) := MulEquiv.ofBijective ψ hψ_bij
  let S_N : Subgroup (H N) := φ.stableImage.subgroupOf (H N)
  let S_N1 : Subgroup (H (N + 1)) := φ.stableImage.subgroupOf (H (N + 1))
  have hmap_sub : S_N.map e_ψ.toMonoidHom ≤ S_N1 := by
    rintro _ ⟨x, hx, rfl⟩; exact φ.map_stableImage_le ⟨x.val, hx, rfl⟩
  have hmap_ff : ((S_N.map e_ψ.toMonoidHom).subgroupOf S_N1).IsFreeFactor :=
    Subgroup.IsFreeFactor.of_le hmap_sub (hffN.map_mulEquiv e_ψ)
  have h_eq_S_N1 : (S_N.map e_ψ.toMonoidHom).subgroupOf S_N1 = ⊤ := by
    have he1 := Subgroup.subgroupOfEquivOfLe hmap_sub
    have he2 := Subgroup.equivMapOfInjective S_N e_ψ.toMonoidHom e_ψ.injective
    have he3 := Subgroup.subgroupOfEquivOfLe (φ.stableImage_le_range_pow N)
    have he4 := Subgroup.subgroupOfEquivOfLe (φ.stableImage_le_range_pow (N + 1))
    have : Group.IsHopfian ↥φ.stableImage := IsFreeGroup.isHopfian ↥φ.stableImage
    have : Group.IsHopfian S_N1 :=
      ⟨fun {f} hf a b hab ↦ he4.injective (Group.IsHopfian.injective_of_surjective
        (φ := (he4.toMonoidHom.comp f).comp he4.symm.toMonoidHom)
        (he4.surjective.comp (hf.comp he4.symm.surjective))
        (by
          have h1 : ((he4.toMonoidHom.comp f).comp he4.symm.toMonoidHom) (he4 a) = he4 (f a) :=
            congrArg (fun z ↦ he4 (f z)) (he4.symm_apply_apply a)
          have h2 : ((he4.toMonoidHom.comp f).comp he4.symm.toMonoidHom) (he4 b) = he4 (f b) :=
            congrArg (fun z ↦ he4 (f z)) (he4.symm_apply_apply b)
          exact h1.trans ((congrArg he4 hab).trans h2.symm)))⟩
    exact Subgroup.IsRetract.eq_top_of_mulEquiv hmap_ff.isRetract
      ((he1.trans he2.symm).trans (he3.trans he4.symm))
  intro y hy
  have hy_mem : (⟨⟨y, φ.stableImage_le_range_pow (N + 1) hy⟩, hy⟩ : S_N1) ∈
      (S_N.map e_ψ.toMonoidHom).subgroupOf S_N1 := h_eq_S_N1 ▸ Subgroup.mem_top _
  rcases hy_mem with ⟨x, hx, hxy⟩; exact ⟨x.val, hx, congrArg Subtype.val hxy⟩

/-- For any endomorphism `φ` of a finitely generated free group `G`, restricting `φ` to
`φ.stableImage` yields a group automorphism `φ.stableImage ≃* φ.stableImage`. -/
noncomputable def stableImageMulEquiv (φ : G →* G) :
    φ.stableImage ≃* φ.stableImage :=
  let f : φ.stableImage →* φ.stableImage :=
    { toFun := fun x ↦ ⟨φ x.val, φ.map_stableImage_le ⟨x.val, x.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.val y.val) }
  have hsurj : Function.Surjective f := fun y ↦ by
    have hy' : y.val ∈ φ.stableImage.map φ := (map_stableImage_eq φ).symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hy'; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hbij : Function.Bijective f := by
    obtain ⟨hfgS, -⟩ := exists_isFreeFactor_stableImage_subgroupOf_range_pow φ
    have : Group.FG ↥φ.stableImage := hfgS
    have : Group.IsHopfian ↥φ.stableImage := IsFreeGroup.isHopfian ↥φ.stableImage
    exact ⟨Group.IsHopfian.injective_of_surjective hsurj, hsurj⟩
  MulEquiv.ofBijective f hbij

/-- **Imrich–Turner Retract Theorem (1989)**: the stable image `φ.stableImage` of any endomorphism
`φ` of a finitely generated free group `G` is a retract of `G`. -/
theorem isRetract_stableImage (φ : G →* G) :
    φ.stableImage.IsRetract := by
  obtain ⟨_, _, N, hff⟩ := exists_isFreeFactor_stableImage_subgroupOf_range_pow φ
  obtain ⟨π, hπ_rng, hπ_fix⟩ := Subgroup.isRetract_iff_exists_end.mp (hff N le_rfl).isRetract
  let eN : φ.stableImage ≃* φ.stableImage := (stableImageMulEquiv φ) ^ N
  have heN_val : ∀ (k : ℕ) (x : φ.stableImage),
      (((stableImageMulEquiv φ) ^ k) x).val = φ.endPow k x.val := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [pow_succ']
      change (stableImageMulEquiv φ ((stableImageMulEquiv φ ^ k) x)).val =
        φ (φ.endPow k x.val)
      exact congrArg φ (ih x)
  have hπ_mem : ∀ y : (φ.endPow N).range, (π y).val ∈ φ.stableImage := fun y ↦ by
    have hy : π y ∈ φ.stableImage.subgroupOf (φ.endPow N).range := hπ_rng ▸ ⟨y, rfl⟩
    exact hy
  let π_to_S : (φ.endPow N).range →* φ.stableImage :=
    { toFun := fun y ↦ ⟨(π y).val, hπ_mem y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun y₁ y₂ ↦ Subtype.ext (by simp) }
  let ρ : G →* G :=
    φ.stableImage.subtype.comp (eN.symm.toMonoidHom.comp (π_to_S.comp (φ.endPow N).rangeRestrict))
  have hfix : ∀ x ∈ φ.stableImage, ρ x = x := by
    intro x hx; let z : φ.stableImage := eN ⟨x, hx⟩
    have hz_eq : ((φ.endPow N).rangeRestrict x) =
        ⟨z.val, φ.stableImage_le_range_pow N z.property⟩ :=
      Subtype.ext (heN_val N ⟨x, hx⟩).symm
    have hπz : π_to_S ⟨z.val, φ.stableImage_le_range_pow N z.property⟩ = z :=
      Subtype.ext (congrArg (Subtype.val : ↥(φ.endPow N).range → G)
        (hπ_fix ⟨z.val, φ.stableImage_le_range_pow N z.property⟩ z.property))
    dsimp only [ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
    rw [hz_eq, hπz]
    exact congrArg Subtype.val (eN.symm_apply_apply ⟨x, hx⟩)
  rw [Subgroup.isRetract_iff_exists_end]
  exact ⟨ρ, le_antisymm
    (by rintro _ ⟨g, rfl⟩; exact (eN.symm (π_to_S ((φ.endPow N).rangeRestrict g))).property)
    fun x hx ↦ ⟨x, hfix x hx⟩, hfix⟩

/-- **Imrich–Turner Free-Factor Theorem (1989)**: for any injective endomorphism `φ` of a finitely
generated free group `G`, `φ.stableImage` is a free factor of `G`. -/
theorem isFreeFactor_stableImage_of_injective {φ : G →* G} (hinj : Function.Injective φ) :
    φ.stableImage.IsFreeFactor := by
  obtain ⟨_, _, N, hff⟩ := exists_isFreeFactor_stableImage_subgroupOf_range_pow φ
  have hinj_pow : ∀ k : ℕ, Function.Injective (φ.endPow k) := by
    intro k; induction k with
    | zero => exact Function.injective_id
    | succ _ ih => exact hinj.comp ih
  have hinjN := hinj_pow N
  let e_rng : G ≃* (φ.endPow N).range :=
    MulEquiv.ofBijective (φ.endPow N).rangeRestrict
      ⟨fun a b h ↦ hinjN (congrArg Subtype.val h),
       (φ.endPow N).rangeRestrict_surjective⟩
  have hmap_S : ∀ k : ℕ, φ.stableImage.map (φ.endPow k) = φ.stableImage := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [MonoidHom.endPow_succ_right, ← Subgroup.map_map, map_stableImage_eq, ih]
  have hmap_eq : φ.stableImage.map e_rng.toMonoidHom =
      φ.stableImage.subgroupOf (φ.endPow N).range := by
    ext ⟨y, hy⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hxy⟩
      have hyx : φ.endPow N x = y := congrArg Subtype.val hxy
      rw [← hyx]; exact (hmap_S N) ▸ ⟨x, hx, rfl⟩
    · intro hyS
      obtain ⟨x, hx, hxy⟩ := (hmap_S N).symm ▸ hyS
      exact ⟨x, hx, Subtype.ext hxy⟩
  exact (e_rng.isFreeFactor_map_iff).mp (hmap_eq ▸ hff N le_rfl)

/-- For any injective non-bijective endomorphism `φ` of a finitely generated free group `G`,
`φ.stableImage` is a proper free factor of `G`. -/
theorem isProperFreeFactor_stableImage_of_injective_of_not_bijective {φ : G →* G}
    (hinj : Function.Injective φ) (hnbij : ¬ Function.Bijective φ) :
    φ.stableImage.IsProperFreeFactor := by
  rw [Subgroup.isProperFreeFactor_iff]
  refine ⟨isFreeFactor_stableImage_of_injective hinj, fun htop ↦ hnbij ⟨hinj, ?_⟩⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← htop]; exact φ.stableImage_le_range

/-- **Turner's Retract Theorem (1996)**: an element of a finitely generated free group `G` is a
test element if and only if it belongs to no proper retract of `G`. -/
theorem isTestElement_iff_forall_not_mem_isProperRetract (w : G) :
    Group.IsTestElement w ↔ ∀ R : Subgroup G, R.IsProperRetract → w ∉ R := by
  refine ⟨fun hw R hR hwR ↦ Group.not_isTestElement_of_mem_isProperRetract hR hwR hw, fun hno ↦ ?_⟩
  rw [Group.isTestElement_iff]; intro φ hφw
  have hw_stable : w ∈ φ.stableImage :=
    (MonoidHom.mem_stableImage_iff φ).mpr fun k ↦ ⟨w, φ.endPow_apply_of_fix hφw k⟩
  have htop : φ.stableImage = ⊤ := by
    by_contra hne
    exact hno φ.stableImage
      (Subgroup.isProperRetract_iff.mpr ⟨isRetract_stableImage φ, hne⟩) hw_stable
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← htop]; exact φ.stableImage_le_range
  have : Group.IsHopfian G := IsFreeGroup.isHopfian G
  exact ⟨Group.IsHopfian.injective_of_surjective hsurj, hsurj⟩

/-- **Turner's Monomorphism Test-Element Theorem (1996)**: an element of a finitely generated free
group `G` is a test element for monomorphisms if and only if it is not simple. -/
theorem isMonoTestElement_iff_not_isSimpleElement (a : G) :
    Group.IsMonoTestElement a ↔ ¬ Group.IsSimpleElement a := by
  refine ⟨fun ha hsimp ↦ Group.not_isMonoTestElement_of_isSimpleElement hsimp ha, fun hnsimp ↦ ?_⟩
  rw [Group.isMonoTestElement_iff]; intro φ hinj hφa
  by_contra hnbij
  have ha_stable : a ∈ φ.stableImage :=
    (MonoidHom.mem_stableImage_iff φ).mpr fun k ↦ ⟨a, φ.endPow_apply_of_fix hφa k⟩
  exact hnsimp (Group.isSimpleElement_iff.mpr ⟨φ.stableImage,
    isProperFreeFactor_stableImage_of_injective_of_not_bijective hinj hnbij, ha_stable⟩)

/-- Every finitely generated free group is a Turner group. -/
theorem isTurnerGroup : Group.IsTurnerGroup G :=
  Group.isTurnerGroup_iff.mpr isTestElement_iff_forall_not_mem_isProperRetract

end IsFreeGroup

namespace FreeGroup

variable {α : Type u} [Finite α]

/-- Specialization of Turner's retract theorem to `FreeGroup α` for finite `α`. -/
theorem isTestElement_iff_forall_not_mem_isProperRetract (w : FreeGroup α) :
    Group.IsTestElement w ↔ ∀ R : Subgroup (FreeGroup α), R.IsProperRetract → w ∉ R :=
  IsFreeGroup.isTestElement_iff_forall_not_mem_isProperRetract w

/-- Specialization of Turner's monomorphism test-element theorem to `FreeGroup α` for finite `α`. -/
theorem isMonoTestElement_iff_not_isSimpleElement (a : FreeGroup α) :
    Group.IsMonoTestElement a ↔ ¬ Group.IsSimpleElement a :=
  IsFreeGroup.isMonoTestElement_iff_not_isSimpleElement a

/-- Every finitely generated `FreeGroup α` is a Turner group. -/
theorem isTurnerGroup : Group.IsTurnerGroup (FreeGroup α) :=
  IsFreeGroup.isTurnerGroup

end FreeGroup

end StableImageAndTurner

section BaumslagSolitarNonTurner

namespace BaumslagSolitar

private lemma locAwayTwo_not_three_mul_eq_one (y : Localization.Away (2 : ℤ)) :
    (3 : Localization.Away (2 : ℤ)) * y ≠ 1 := by
  intro h; obtain ⟨r, p, hr⟩ := IsLocalization.Away.surj (2 : ℤ) y
  have halg : algebraMap ℤ (Localization.Away (2 : ℤ)) (3 * p) =
      algebraMap ℤ (Localization.Away (2 : ℤ)) ((2 : ℤ) ^ r) := by
    rw [map_mul, ← hr, map_pow]
    calc (algebraMap ℤ (Localization.Away (2 : ℤ))) 3 *
          (y * (algebraMap ℤ (Localization.Away (2 : ℤ))) 2 ^ r)
        = (3 * y) * (algebraMap ℤ (Localization.Away (2 : ℤ))) 2 ^ r := by simp [mul_assoc]
      _ = (algebraMap ℤ (Localization.Away (2 : ℤ))) 2 ^ r := by rw [h, one_mul]
  obtain ⟨d, hd⟩ := IsLocalization.Away.exists_of_eq (2 : ℤ) halg
  have hdiv : (3 : ℤ) ∣ (2 : ℤ) ^ (r + d) := ⟨p * 2 ^ d, by rw [pow_add]; linarith⟩
  have h32 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow hdiv
  omega

/-- **O'Neill's Non-Turner Witness (2019)**: the solvable Baumslag–Solitar group
$\mathrm{BS}(1, 2)$ is not a Turner group. Specifically, $a t^2 \in \mathrm{BS}(1, 2)$ is fixed by
the non-surjective endomorphism $a \mapsto a^7,\, t \mapsto a^{-2} t$, yet lies in no proper
retract of $\mathrm{BS}(1, 2)$. -/
theorem not_isTurnerGroup_one_two : ¬ Group.IsTurnerGroup (BaumslagSolitar 1 2) := by
  intro hturn
  let w : BaumslagSolitar 1 2 := a 1 2 * (t 1 2) ^ (2 : ℤ)
  have hnot_test : ¬ Group.IsTestElement w := by
    intro htest
    have hrel : ((a 1 2) ^ (-2 : ℤ) * t 1 2) * ((a 1 2) ^ (7 : ℤ)) ^ (1 : ℤ) *
        ((a 1 2) ^ (-2 : ℤ) * t 1 2)⁻¹ = ((a 1 2) ^ (7 : ℤ)) ^ (2 : ℤ) := by
      rw [zpow_one, mul_inv_rev, ← zpow_neg, neg_neg, ← zpow_mul]
      have hconj : t 1 2 * (a 1 2) ^ (7 : ℤ) * (t 1 2)⁻¹ = (a 1 2) ^ (14 : ℤ) := by
        calc t 1 2 * (a 1 2) ^ (7 : ℤ) * (t 1 2)⁻¹
            = (t 1 2 * a 1 2 * (t 1 2)⁻¹) ^ (7 : ℤ) := by simp
          _ = ((a 1 2) ^ (2 : ℤ)) ^ (7 : ℤ) := by
              simpa using congrArg (· ^ (7 : ℤ)) (conj_t_a_zpow 1 2)
          _ = (a 1 2) ^ (14 : ℤ) := by rw [← zpow_mul]; norm_num
      calc (a 1 2) ^ (-2 : ℤ) * t 1 2 * (a 1 2) ^ (7 : ℤ) * ((t 1 2)⁻¹ * (a 1 2) ^ (2 : ℤ))
          = (a 1 2) ^ (-2 : ℤ) * (t 1 2 * (a 1 2) ^ (7 : ℤ) * (t 1 2)⁻¹) *
              (a 1 2) ^ (2 : ℤ) := by group
        _ = (a 1 2) ^ (7 * 2 : ℤ) := by rw [hconj, ← zpow_add, ← zpow_add]; norm_num
    let φ := lift ((a 1 2) ^ (7 : ℤ)) ((a 1 2) ^ (-2 : ℤ) * t 1 2) hrel
    have hφw : φ w = w := by
      have hsq : ((a 1 2) ^ (-2 : ℤ) * t 1 2) ^ (2 : ℤ) =
          (a 1 2) ^ (-6 : ℤ) * (t 1 2) ^ (2 : ℤ) := by
        have htm2 : t 1 2 * (a 1 2) ^ (-2 : ℤ) = (a 1 2) ^ (-4 : ℤ) * t 1 2 := by
          have hc : t 1 2 * (a 1 2) ^ (-2 : ℤ) * (t 1 2)⁻¹ = (a 1 2) ^ (-4 : ℤ) := by
            calc t 1 2 * (a 1 2) ^ (-2 : ℤ) * (t 1 2)⁻¹
                = (t 1 2 * a 1 2 * (t 1 2)⁻¹) ^ (-2 : ℤ) := by simp; group
              _ = ((a 1 2) ^ (2 : ℤ)) ^ (-2 : ℤ) := by
                    simpa using congrArg (· ^ (-2 : ℤ)) (conj_t_a_zpow 1 2)
              _ = (a 1 2) ^ (-4 : ℤ) := by rw [← zpow_mul]; norm_num
          exact eq_mul_of_mul_inv_eq hc
        rw [zpow_two, zpow_two]
        calc (a 1 2) ^ (-2 : ℤ) * t 1 2 * ((a 1 2) ^ (-2 : ℤ) * t 1 2)
            = (a 1 2) ^ (-2 : ℤ) * (t 1 2 * (a 1 2) ^ (-2 : ℤ)) * t 1 2 := by group
          _ = ((a 1 2) ^ (-2 : ℤ) * (a 1 2) ^ (-4 : ℤ)) * (t 1 2 * t 1 2) := by
              rw [htm2]; group
          _ = (a 1 2) ^ (-6 : ℤ) * (t 1 2 * t 1 2) := by rw [← zpow_add]; norm_num
      simp only [w, φ, map_mul, map_zpow, lift_a, lift_t, hsq, ← mul_assoc, ← zpow_add]; norm_num
    have hsurj := (Group.isTestElement_iff.mp htest φ hφw).surjective
    let u2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let ga : TauCeti.AffineGroup (ZMod 7) :=
      SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7))
    let gt : TauCeti.AffineGroup (ZMod 7) := SemidirectProduct.inr u2
    have hrel_aff : gt * ga ^ (1 : ℤ) * gt⁻¹ = ga ^ (2 : ℤ) := by
      rw [zpow_one, zpow_two]; refine mul_inv_eq_of_eq_mul ?_; ext
      · simp only [ga, gt, u2, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
          SemidirectProduct.inl, SemidirectProduct.inr, toAdd_mul,
          TauCeti.affineAction_apply_toAdd]
        decide
      · simp [ga, gt]
    let π : BaumslagSolitar 1 2 →* TauCeti.AffineGroup (ZMod 7) := lift ga gt hrel_aff
    have hga_nat : ∀ n : ℕ,
        ga ^ n = SemidirectProduct.inl (Multiplicative.ofAdd (n : ZMod 7)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih,
          show ga = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7)) from rfl,
          ← SemidirectProduct.inl.map_mul, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
    have hπ_φa : π (φ (a 1 2)) = 1 := by
      simp only [φ, π, lift_a, map_zpow]
      rw [show (7 : ℤ) = (7 : ℕ) from rfl, zpow_natCast, hga_nat,
        show ((7 : ℕ) : ZMod 7) = 0 from by decide, ofAdd_zero, map_one]
    have hcomm_range : ∀ x ∈ (π.comp φ).range, ∀ y ∈ (π.comp φ).range, Commute x y := by
      have hsub_zpow : (π.comp φ).range ≤ Subgroup.zpowers (π (φ (t 1 2))) := by
        rw [MonoidHom.range_eq_map, ← closure_a_t 1 2, MonoidHom.map_closure]
        refine (Subgroup.closure_le _).mpr ?_; rintro _ ⟨g, hg, rfl⟩
        rcases Set.mem_insert_iff.mp hg with rfl | hg2
        · simp [hπ_φa]
        · rw [Set.mem_singleton_iff.mp hg2]; exact Subgroup.mem_zpowers _
      rintro x hx y hy
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hsub_zpow hx)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hsub_zpow hy)
      exact Commute.zpow_zpow_self _ m n
    obtain ⟨xa, hxa⟩ := hsurj (a 1 2); obtain ⟨xt, hxt⟩ := hsurj (t 1 2)
    have hcomm_at : Commute ga gt := by
      simpa [π, hxa, hxt] using hcomm_range (π (φ xa)) ⟨xa, rfl⟩ (π (φ xt)) ⟨xt, rfl⟩
    have hne : gt * ga ≠ ga * gt := by
      intro h; have hl := congrArg (fun p ↦ Multiplicative.toAdd p.left) h
      simp only [ga, gt, u2, SemidirectProduct.mul_left, SemidirectProduct.inl,
        SemidirectProduct.inr, toAdd_mul, TauCeti.affineAction_apply_toAdd] at hl
      exact absurd hl (by decide)
    exact hne hcomm_at.eq.symm
  have hno_ret : ∀ R : Subgroup (BaumslagSolitar 1 2), R.IsProperRetract → w ∉ R := by
    intro R hR hwR
    obtain ⟨hRet, hne_top⟩ := Subgroup.isProperRetract_iff.mp hR
    obtain ⟨ρ, rfl, hfix⟩ := Subgroup.isRetract_iff_exists_end.mp hRet
    have hρw : ρ w = w := hfix w hwR
    let e := oneRightMulEquiv (by norm_num : (2 : ℤ) ≠ 0)
    let σ := e.toMonoidHom.comp (ρ.comp e.symm.toMonoidHom)
    have hσ_idem : ∀ z, σ (σ z) = σ z := fun z ↦ by simp [σ, hfix _ ⟨e.symm z, rfl⟩]
    let x : Localization.Away (2 : ℤ) :=
      Multiplicative.toAdd (σ (SemidirectProduct.inl (Multiplicative.ofAdd 1))).left
    let u : ℤ := Multiplicative.toAdd (σ (SemidirectProduct.inl (Multiplicative.ofAdd 1))).right
    let y : Localization.Away (2 : ℤ) :=
      Multiplicative.toAdd (σ (SemidirectProduct.inr (Multiplicative.ofAdd 1))).left
    let v : ℤ := Multiplicative.toAdd (σ (SemidirectProduct.inr (Multiplicative.ofAdd 1))).right
    have hσ_rel : σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) *
        σ (SemidirectProduct.inl (Multiplicative.ofAdd 1)) *
        (σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)))⁻¹ =
        (σ (SemidirectProduct.inl (Multiplicative.ofAdd 1))) ^ (2 : ℤ) := by
      simpa [e, σ, zpow_one, map_mul, map_inv, map_zpow] using
        congrArg (fun g ↦ e (ρ g)) (conj_t_a_zpow 1 2)
    have hu0 : u = 0 := by
      have hr := congrArg (fun p ↦ Multiplicative.toAdd p.right) hσ_rel
      simp only [zpow_two, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
        toAdd_mul, toAdd_inv] at hr
      change v + u + -v = u + u at hr; omega
    have hσ_w : σ (SemidirectProduct.inl (Multiplicative.ofAdd 1) *
        (SemidirectProduct.inr (Multiplicative.ofAdd 1)) ^ (2 : ℤ)) =
        SemidirectProduct.inl (Multiplicative.ofAdd 1) *
        (SemidirectProduct.inr (Multiplicative.ofAdd 1)) ^ (2 : ℤ) := by
      simpa [w, e, σ, map_mul, map_zpow] using congrArg e hρw
    have hv1 : v = 1 := by
      have hr := congrArg (fun p ↦ Multiplicative.toAdd p.right) hσ_w
      simp only [zpow_two, map_mul, SemidirectProduct.mul_right, toAdd_mul] at hr
      change u + (v + v) = Multiplicative.toAdd (1 : Multiplicative ℤ) + (1 + 1) at hr
      rw [toAdd_one] at hr; omega
    have h1 : σ (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
        SemidirectProduct.inl (Multiplicative.ofAdd x) := by ext <;> simp [x, u, hu0]
    have h2 : σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
        SemidirectProduct.inl (Multiplicative.ofAdd y) *
          SemidirectProduct.inr (Multiplicative.ofAdd 1) := by ext <;> simp [y, v, hv1]
    have h_yx : x + (3 : Localization.Away (2 : ℤ)) * y = 1 := by
      have hl := congrArg (fun p ↦ Multiplicative.toAdd p.left) hσ_w
      simp only [map_mul, h1, h2, zpow_two, SemidirectProduct.mul_left] at hl
      change x + (Multiplicative.toAdd (localizationScaleAction 2 (Multiplicative.ofAdd 0)
          (Multiplicative.ofAdd y)) +
        Multiplicative.toAdd (localizationScaleAction 2 (Multiplicative.ofAdd 0)
          (localizationScaleAction 2 (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 0))) +
        (Multiplicative.toAdd (localizationScaleAction 2 (Multiplicative.ofAdd 0)
          (localizationScaleAction 2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd y))) +
        Multiplicative.toAdd (localizationScaleAction 2 (Multiplicative.ofAdd 0)
          (localizationScaleAction 2 (Multiplicative.ofAdd 1)
            (localizationScaleAction 2 (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 0)))))) =
        1 + (Multiplicative.toAdd (localizationScaleAction 2 (Multiplicative.ofAdd 0)
          (Multiplicative.ofAdd 0)) +
        Multiplicative.toAdd (localizationScaleAction 2 (Multiplicative.ofAdd 0)
          (localizationScaleAction 2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0)))) at hl
      simp only [localizationScaleAction_apply_ofAdd, zpow_zero, zpow_one, Units.val_one,
        val_localizationScaleUnit, toAdd_ofAdd, mul_zero, add_zero] at hl
      linear_combination hl
    have hinl_zpow : ∀ (c : Localization.Away (2 : ℤ)) (m : ℤ),
        (SemidirectProduct.inl (Multiplicative.ofAdd c) :
          Multiplicative (Localization.Away (2 : ℤ)) ⋊[localizationScaleAction 2]
            Multiplicative ℤ) ^ m = SemidirectProduct.inl (Multiplicative.ofAdd (m * c)) :=
      fun c m ↦ by
        rw [← SemidirectProduct.inl.map_zpow]; congr 1
        exact Multiplicative.toAdd.injective (by simp)
    have hx_idem : x * x = x := by
      obtain ⟨r, p, hr⟩ := IsLocalization.Away.surj (2 : ℤ) x
      have h1_fix : σ (SemidirectProduct.inl (Multiplicative.ofAdd x)) =
          SemidirectProduct.inl (Multiplicative.ofAdd x) := by
        simpa [h1] using hσ_idem (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      have hpow : (SemidirectProduct.inl (Multiplicative.ofAdd x) :
          Multiplicative (Localization.Away (2 : ℤ)) ⋊[localizationScaleAction 2]
            Multiplicative ℤ) ^ ((2 : ℤ) ^ r) =
          (SemidirectProduct.inl (Multiplicative.ofAdd 1)) ^ p := by
        rw [hinl_zpow, hinl_zpow]; congr 2
        simpa [mul_one, mul_comm] using hr
      have hpow_map := congrArg σ hpow
      rw [map_zpow, map_zpow, h1_fix, h1, hinl_zpow, hinl_zpow] at hpow_map
      have hl := congrArg (fun p ↦ Multiplicative.toAdd p.left) hpow_map
      change ((2 : ℤ) ^ r : ℤ) * x = p * x at hl
      have hunit : IsUnit ((2 : Localization.Away (2 : ℤ)) ^ r) :=
        ((localizationScaleUnit (2 : ℤ)) ^ r).isUnit
      exact hunit.mul_right_cancel (by calc
        (x * x) * (2 : Localization.Away (2 : ℤ)) ^ r
            = x * (x * (2 : Localization.Away (2 : ℤ)) ^ r) := mul_assoc _ _ _
        _ = (p : Localization.Away (2 : ℤ)) * x := by
              rw [show x * (2 : Localization.Away (2 : ℤ)) ^ r =
                (p : Localization.Away (2 : ℤ)) from by simpa using hr, mul_comm]
        _ = ((2 : ℤ) ^ r : ℤ) * x := by exact_mod_cast hl.symm
        _ = x * (2 : Localization.Away (2 : ℤ)) ^ r := by push_cast; ring)
    rcases mul_eq_zero.mp (by linear_combination hx_idem : x * (x - 1) = 0) with hx0 | hx1
    · rw [hx0, zero_add] at h_yx; exact locAwayTwo_not_three_mul_eq_one y h_yx
    · have hy0 : y = 0 := by
        refine (mul_eq_zero.mp (by linear_combination h_yx - hx1 :
          (3 : Localization.Away (2 : ℤ)) * y = 0)).resolve_left fun h30 ↦ ?_
        obtain ⟨_, hd⟩ := IsLocalization.Away.exists_of_eq (2 : ℤ) (by simpa using h30 :
          algebraMap ℤ (Localization.Away (2 : ℤ)) 3 = algebraMap ℤ (Localization.Away (2 : ℤ)) 0)
        simp at hd
      have hρ_a : ρ (a 1 2) = a 1 2 := e.injective (by
        simpa [e, σ, e.apply_symm_apply] using (by ext <;> simp [x, u, sub_eq_zero.mp hx1, hu0] :
          σ (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
            SemidirectProduct.inl (Multiplicative.ofAdd 1)))
      have hρ_t : ρ (t 1 2) = t 1 2 := e.injective (by
        simpa [e, σ, e.apply_symm_apply] using (by ext <;> simp [y, hy0, v, hv1] :
          σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
            SemidirectProduct.inr (Multiplicative.ofAdd 1)))
      exact hne_top (by
        rw [hom_ext (φ := ρ) (ψ := MonoidHom.id _) hρ_a hρ_t]
        exact MonoidHom.range_eq_top.mpr fun g ↦ ⟨g, rfl⟩)
  exact hnot_test ((Group.isTurnerGroup_iff.mp hturn w).mpr hno_ret)

end BaumslagSolitar

end BaumslagSolitarNonTurner
