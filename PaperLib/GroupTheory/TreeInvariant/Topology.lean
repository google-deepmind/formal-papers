module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.RegularBranch
public import TauCeti.Topology.Algebra.Group.Perm
public import TauCeti.Topology.Algebra.Group.WreathProduct.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Separation.Connected

/-!
# Profinite Topology on Rooted Tree Automorphisms and Iterated Wreath Subgroups

Develops the profinite topology on `TreeAut X`, continuity and closure permanence for subgroups
and regular branch structures, and closed iterated wreath subsets `W_S` and subgroups `W_H`
with exact finite-level cardinalities, building on
`PaperLib.GroupTheory.GroupAction.BranchGroup.RegularBranch`.

## Main declarations

- `TruncatedTreeAut.instTopologicalSpace`, `TruncatedTreeAut.instDiscreteTopology`,
  `TreeAut.truncPiHom`, `TreeAut.instTopologicalSpace`, `TreeAut.isClosedEmbedding_truncPiHom`,
  `TreeAut.instT2Space`, `TreeAut.instTotallyDisconnectedSpace`, `TreeAut.instIsTopologicalGroup`,
  `TreeAut.instCompactSpace`
- `TreeAut.continuous_truncHom`, `TreeAut.continuous_levelHom`, `TreeAut.continuous_firstLevelHom`,
  `TreeAut.continuous_restrict`, `TreeAut.continuous_restrictLetter`, `TreeAut.continuous_wreathMk`,
  `TreeAut.wreathContinuousMulEquiv`
- `TreeAut.isOpen_levelStabilizer_top`, `TreeAut.isClosed_levelStabilizer_top`,
  `TreeAut.isOpen_levelStabilizer`, `TreeAut.isClosed_levelStabilizer`,
  `TreeAut.mem_topologicalClosure_subgroup_iff`, `TreeAut.map_truncHom_topologicalClosure`,
  `TreeAut.IsSelfSimilar.topologicalClosure`, `TreeAut.ActsTransitivelyOnLevel.topologicalClosure`,
  `TreeAut.IsLevelTransitive.topologicalClosure`, `TreeAut.IsRegularBranchOver.topologicalClosure`,
  `TreeAut.IsRegularBranch.topologicalClosure`
- `TreeAut.iteratedWreathSet`, `TreeAut.isClosed_iteratedWreathSet`,
  `TreeAut.iteratedWreathSubgroup`, `TreeAut.isClosed_iteratedWreathSubgroup`,
  `TreeAut.isSelfSimilar_iteratedWreathSubgroup`,
  `TreeAut.actsTransitivelyOnLevel_iteratedWreathSubgroup_iff`,
  `TreeAut.isLevelTransitive_iteratedWreathSubgroup_iff`,
  `TreeAut.isRegularBranchOver_iteratedWreathSubgroup_levelStabilizer_one`
- `TruncatedTreeAut.iteratedWreathSet`, `TruncatedTreeAut.iteratedWreathSubgroup`,
  `TruncatedTreeAut.card_iteratedWreathSet_succ`, `TruncatedTreeAut.card_iteratedWreathSet`,
  `TruncatedTreeAut.card_iteratedWreathSubgroup`
- `TreeAut.finitarySubgroup`, `TreeAut.not_isClosed_finitarySubgroup_fin2`,
  `TreeAut.not_discreteTopology_fin2`
-/

@[expose] public section

open Filter Topology

/-! ### 1. Profinite Topology on `TreeAut X` -/

namespace TruncatedTreeAut

variable {X : Type*}

/-- Discrete topology on the depth-$n$ truncated tree automorphism group `TruncatedTreeAut X n`. -/
instance instTopologicalSpace (n : ℕ) : TopologicalSpace (TruncatedTreeAut X n) := ⊥

/-- `TruncatedTreeAut X n` carries the discrete topology at every depth $n$. -/
instance instDiscreteTopology (n : ℕ) : DiscreteTopology (TruncatedTreeAut X n) := ⟨rfl⟩

end TruncatedTreeAut

namespace TreeAut

section ProfiniteTopology

variable {X : Type*}

/-- Product truncation homomorphism `g ↦ (res_n(g))_{n ∈ ℕ}` from `TreeAut X` into
`∀ n : ℕ, TruncatedTreeAut X n`. -/
def truncPiHom : TreeAut X →* ∀ n : ℕ, TruncatedTreeAut X n :=
  MonoidHom.pi TreeAut.truncHom

/-- Definitional unfolding of `truncPiHom g n`. -/
@[simp, grind =]
theorem truncPiHom_apply (g : TreeAut X) (n : ℕ) :
    truncPiHom g n = TreeAut.truncHom n g := rfl

/-- The product truncation homomorphism `truncPiHom` is injective. -/
theorem truncPiHom_injective : Function.Injective (truncPiHom (X := X)) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [← iInf_levelStabilizer_eq_bot (⊤ : Subgroup (TreeAut X)), Subgroup.mem_iInf]
  exact fun n ↦ ⟨Subgroup.mem_top g, congrFun hg n⟩

/-- The profinite topology on `TreeAut X`, defined as the initial topology induced by
`fun g n ↦ TreeAut.truncHom n g : TreeAut X → (∀ n, TruncatedTreeAut X n)`. -/
instance instTopologicalSpace : TopologicalSpace (TreeAut X) :=
  TopologicalSpace.induced (fun g n ↦ TreeAut.truncHom n g) inferInstance

/-- `truncPiHom` is topologically inducing with respect to the profinite topology on `TreeAut X`. -/
theorem isInducing_truncPiHom : IsInducing (truncPiHom (X := X)) := ⟨rfl⟩

/-- `truncPiHom` is a topological embedding of `TreeAut X` into `∀ n, TruncatedTreeAut X n`. -/
theorem isEmbedding_truncPiHom : IsEmbedding (truncPiHom (X := X)) :=
  ⟨isInducing_truncPiHom, truncPiHom_injective⟩

private theorem castLE_of_forall_castSucc {f : ∀ n : ℕ, TruncatedTreeAut X n}
    (hf : ∀ n : ℕ, TruncatedTreeAut.castSucc n (f (n + 1)) = f n) {m n : ℕ} (hmn : m ≤ n) :
    TruncatedTreeAut.castLE hmn (f n) = f m := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    change TruncatedTreeAut.castLE (le_trans hmk (Nat.le_succ k)) (f (k + 1)) = f m
    rw [← TruncatedTreeAut.castLE_trans hmk (Nat.le_succ k) (f (k + 1)),
      ← TruncatedTreeAut.castSucc_def, hf k, ih]

/-- The image of `truncPiHom` in `∀ n, TruncatedTreeAut X n` consists precisely of the coherent
threads `∀ n, TruncatedTreeAut.castSucc n (f (n + 1)) = f n`. -/
theorem range_truncPiHom :
    Set.range (truncPiHom (X := X)) =
      {f : ∀ n : ℕ, TruncatedTreeAut X n |
        ∀ n : ℕ, TruncatedTreeAut.castSucc n (f (n + 1)) = f n} := by
  ext f
  refine ⟨fun ⟨g, hg⟩ n ↦ hg ▸ TruncatedTreeAut.castSucc_truncHom n g, fun hf ↦ ?_⟩
  let act (p : ∀ n : ℕ, TruncatedTreeAut X n) (v : List X) : List X :=
    ((p v.length).levelPerm le_rfl ⟨v, rfl⟩).toList
  have hlen (p : ∀ n : ℕ, TruncatedTreeAut X n) (v : List X) : (act p v).length = v.length :=
    List.Vector.toList_length _
  have hvec (p : ∀ n : ℕ, TruncatedTreeAut X n) : ∀ {m n : ℕ} (h : m = n) (u : List.Vector X m),
      ((p m).levelPerm le_rfl u).toList =
        ((p n).levelPerm le_rfl ⟨u.val, u.property.trans h⟩).toList := by
    rintro m _ rfl ⟨u, rfl⟩; rfl
  have hcancel (p q : ∀ n : ℕ, TruncatedTreeAut X n) (hpq : ∀ n, p n * q n = 1) (v : List X) :
      act p (act q v) = v := by
    change ((p (act q v).length).levelPerm le_rfl ⟨act q v, rfl⟩).toList = v
    rw [hvec p (hlen q v) ⟨act q v, rfl⟩]
    have hw : (⟨act q v, hlen q v⟩ : List.Vector X v.length) =
        (q v.length).levelPerm le_rfl ⟨v, rfl⟩ := List.Vector.eq _ _ rfl
    rw [hw]
    change ((TruncatedTreeAut.levelHomOfLE le_rfl (p v.length) *
      TruncatedTreeAut.levelHomOfLE le_rfl (q v.length)) ⟨v, rfl⟩).toList = v
    rw [← map_mul, hpq v.length, map_one]; rfl
  have hpref : ∀ ⦃v w : List X⦄, v <+: w → act f v <+: act f w := by
    intro v w hvw
    have hle : v.length ≤ w.length := hvw.length_le
    have hv_eq : act f v = ((f w.length).levelPerm hle ⟨v, rfl⟩).toList := by
      have hv1 : (f v.length).levelPerm le_rfl ⟨v, rfl⟩ =
          (TruncatedTreeAut.castLE hle (f w.length)).levelPerm le_rfl ⟨v, rfl⟩ := by
        rw [castLE_of_forall_castSucc hf hle]
      exact congrArg List.Vector.toList hv1
    rw [hv_eq]
    exact (f w.length).isPrefix_apply (i := ⟨v.length, Nat.lt_succ_of_le hle⟩)
      (j := ⟨w.length, Nat.lt_succ_self _⟩) hvw
  refine ⟨⟨⟨act f, act (fun n ↦ (f n)⁻¹),
    hcancel _ f fun n ↦ inv_mul_cancel (f n),
    hcancel f _ fun n ↦ mul_inv_cancel (f n)⟩, hlen f, hpref⟩, funext fun n ↦ ?_⟩
  refine TruncatedTreeAut.ext fun ⟨k, hk⟩ v ↦ List.Vector.eq _ _ ?_
  have h2 : act f v.toList = ((f k).levelPerm le_rfl ⟨v.val, v.property⟩).toList := by
    rcases v with ⟨l, hl⟩; exact hvec f hl ⟨l, rfl⟩
  change act f v.toList = (TruncatedTreeAut.levelHom ⟨k, hk⟩ (f n) v).toList
  rw [h2, ← castLE_of_forall_castSucc hf (Nat.le_of_lt_succ hk)]; rfl

/-- `truncPiHom` is a closed embedding of `TreeAut X` into `∀ n, TruncatedTreeAut X n`. -/
theorem isClosedEmbedding_truncPiHom : IsClosedEmbedding (truncPiHom (X := X)) := by
  refine ⟨isEmbedding_truncPiHom, ?_⟩
  rw [range_truncPiHom]
  have hset : {f : ∀ m : ℕ, TruncatedTreeAut X m |
      ∀ n : ℕ, TruncatedTreeAut.castSucc n (f (n + 1)) = f n} =
      ⋂ n : ℕ, {f : ∀ m : ℕ, TruncatedTreeAut X m |
        TruncatedTreeAut.castSucc n (f (n + 1)) = f n} := by
    ext f; simp
  rw [hset]
  refine isClosed_iInter fun n ↦ isClosed_eq ?_ (continuous_apply n)
  exact continuous_of_discreteTopology.comp (continuous_apply (n + 1))

/-- `TreeAut X` is Hausdorff (`T2Space`) in the profinite topology. -/
instance instT2Space : T2Space (TreeAut X) :=
  isEmbedding_truncPiHom.t2Space

/-- `TreeAut X` is totally disconnected in the profinite topology. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (TreeAut X) :=
  (isEmbedding_truncPiHom.isTotallyDisconnected_range).mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- `TreeAut X` is a topological group in the profinite topology. -/
instance instIsTopologicalGroup : IsTopologicalGroup (TreeAut X) :=
  isInducing_truncPiHom.isTopologicalGroup (truncPiHom (X := X))

/-- Over a finite alphabet $X$, `TreeAut X` is compact in the profinite topology. -/
instance instCompactSpace [Finite X] : CompactSpace (TreeAut X) :=
  isClosedEmbedding_truncPiHom.compactSpace

/-! ### 2. Continuity of Truncations, Sections, and Wreath Maps -/

/-- The profinite topology criterion: a map into `TreeAut X` is continuous iff all of its
finite-depth truncations are continuous. -/
theorem continuous_iff_forall_continuous_truncHom {α : Type*} [TopologicalSpace α]
    {f : α → TreeAut X} :
    Continuous f ↔ ∀ n : ℕ, Continuous (fun a ↦ TreeAut.truncHom n (f a)) :=
  isInducing_truncPiHom.continuous_iff.trans continuous_pi_iff

/-- Every depth-$n$ truncation homomorphism `TreeAut.truncHom n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_truncHom (n : ℕ) : Continuous (TreeAut.truncHom (X := X) n) :=
  (continuous_apply n).comp isInducing_truncPiHom.continuous

/-- Every level-$n$ action homomorphism `TreeAut.levelHom n` is continuous into `Equiv.Perm`. -/
@[continuity, fun_prop]
theorem continuous_levelHom (n : ℕ) [TopologicalSpace (Equiv.Perm (List.Vector X n))] :
    Continuous (levelHom (X := X) n) := by
  have hcomp : (levelHom (X := X) n : TreeAut X → Equiv.Perm (List.Vector X n)) =
      TruncatedTreeAut.bottomHom ∘ TreeAut.truncHom n :=
    funext fun g ↦ (TruncatedTreeAut.bottomHom_truncHom n g).symm
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_truncHom n)

/-- The first-level homomorphism `TreeAut.firstLevelHom` is continuous into `Equiv.Perm X`. -/
@[continuity, fun_prop]
theorem continuous_firstLevelHom [TopologicalSpace (Equiv.Perm X)] :
    Continuous (firstLevelHom (X := X)) := by
  have hcomp : (firstLevelHom (X := X) : TreeAut X → Equiv.Perm X) =
      TruncatedTreeAut.depthOneMulEquiv ∘ TreeAut.truncHom 1 :=
    funext fun g ↦ (TruncatedTreeAut.firstLevelPerm_truncHom 0 g).symm
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_truncHom 1)

/-- Taking the vertex section at a fixed word $v \in X^*$ is continuous on `TreeAut X`. -/
@[continuity, fun_prop]
theorem continuous_restrict (v : List X) : Continuous (fun g : TreeAut X ↦ g.restrict v) := by
  rw [continuous_iff_forall_continuous_truncHom]
  intro n
  let vv : List.Vector X v.length := ⟨v, rfl⟩
  have hcomp : (fun g : TreeAut X ↦ TreeAut.truncHom n (g.restrict v)) =
      (fun p : TruncatedTreeAut X (n + v.length) ↦
        TruncatedTreeAut.castLE (Nat.le_sub_of_add_le (le_refl (n + v.length))) (p.restrict vv)) ∘
        TreeAut.truncHom (n + v.length) := funext fun g ↦
    (TruncatedTreeAut.castLE_restrict_truncHom (le_refl (n + v.length)) g vv).symm
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_truncHom (n + v.length))

/-- Taking the single-letter section at $x \in X$ is continuous on `TreeAut X`. -/
@[continuity, fun_prop]
theorem continuous_restrictLetter (x : X) :
    Continuous (fun g : TreeAut X ↦ g.restrictLetter x) :=
  continuous_restrict [x]

/-- Over a finite alphabet $X$, `TreeAut.wreathMk σ` is continuous on `X → TreeAut X`. -/
@[continuity, fun_prop]
theorem continuous_wreathMk [Finite X] (σ : Equiv.Perm X) :
    Continuous (wreathMk σ : (X → TreeAut X) → TreeAut X) := by
  rw [continuous_iff_forall_continuous_truncHom]
  rintro (_ | d)
  · have hconst : (fun f : X → TreeAut X ↦ TreeAut.truncHom 0 (wreathMk σ f)) = fun _ ↦ 1 :=
      funext fun _ ↦ Subsingleton.elim _ _
    exact hconst ▸ continuous_const
  · have hcomp : (fun f : X → TreeAut X ↦ TreeAut.truncHom (d + 1) (wreathMk σ f)) =
        (fun q : X → TruncatedTreeAut X d ↦ TruncatedTreeAut.wreathMk σ q) ∘
          (fun f x ↦ TreeAut.truncHom d (f x)) :=
      funext fun f ↦ TruncatedTreeAut.truncHom_wreathMk d σ f
    exact hcomp ▸ continuous_of_discreteTopology.comp
      (continuous_pi fun x ↦ (continuous_truncHom d).comp (continuous_apply x))

/-- Over a finite discrete alphabet $X$, `TreeAut.wreathMulEquiv` is a topological group
isomorphism `TreeAut X ≃ₜ* TauCeti.WreathProduct (TreeAut X) X`. -/
def wreathContinuousMulEquiv [Finite X] [TopologicalSpace X] [DiscreteTopology X] :
    TreeAut X ≃ₜ* TauCeti.WreathProduct (TreeAut X) X where
  toMulEquiv := wreathMulEquiv
  continuous_toFun := by
    rw [TauCeti.WreathProduct.continuous_iff]
    refine ⟨fun y ↦ ?_, fun y ↦ (Equiv.Perm.continuous_apply y).comp continuous_firstLevelHom⟩
    have heval : Continuous (fun p : Equiv.Perm X × TreeAut X ↦ p.2.restrictLetter (p.1⁻¹ y)) :=
      continuous_prod_of_discrete_left.mpr fun σ ↦ continuous_restrictLetter (σ⁻¹ y)
    exact heval.comp (continuous_firstLevelHom.prodMk continuous_id)
  continuous_invFun := by
    change Continuous (fun w : TauCeti.WreathProduct (TreeAut X) X ↦ wreathMulEquiv.symm w)
    rw [continuous_iff_forall_continuous_truncHom]
    rintro (_ | d)
    · have hconst : (fun w : TauCeti.WreathProduct (TreeAut X) X ↦
          TreeAut.truncHom 0 (wreathMulEquiv.symm w)) = fun _ ↦ 1 :=
        funext fun _ ↦ Subsingleton.elim _ _
      exact hconst ▸ continuous_const
    · have hcomp : (fun w : TauCeti.WreathProduct (TreeAut X) X ↦
          TreeAut.truncHom (d + 1) (wreathMulEquiv.symm w)) =
          (fun p : (X → TruncatedTreeAut X d) × Equiv.Perm X ↦
            (TruncatedTreeAut.wreathMulEquiv d).symm ⟨p.1, p.2⟩) ∘
            (fun w ↦ (fun x ↦ TreeAut.truncHom d (w.left x), w.right)) := by
        funext w; apply TruncatedTreeAut.ext_succ <;> simp [wreathMulEquiv_symm_apply]
      rw [hcomp]
      exact continuous_of_discreteTopology.comp <| Continuous.prodMk
        (continuous_pi fun x ↦
          (continuous_truncHom d).comp (TauCeti.WreathProduct.continuous_left x))
        (Equiv.Perm.continuous_iff_apply.mpr fun i ↦ TauCeti.WreathProduct.continuous_right i)

/-- Underlying map of `wreathContinuousMulEquiv` equals `wreathMulEquiv`. -/
@[simp]
theorem coe_wreathContinuousMulEquiv [Finite X] [TopologicalSpace X] [DiscreteTopology X] :
    ((wreathContinuousMulEquiv (X := X)) : TreeAut X → TauCeti.WreathProduct (TreeAut X) X) =
      wreathMulEquiv := rfl

/-- Underlying inverse map of `wreathContinuousMulEquiv` equals `wreathMulEquiv.symm`. -/
@[simp]
theorem coe_wreathContinuousMulEquiv_symm [Finite X] [TopologicalSpace X] [DiscreteTopology X] :
    ((wreathContinuousMulEquiv (X := X)).symm :
      TauCeti.WreathProduct (TreeAut X) X → TreeAut X) = wreathMulEquiv.symm := rfl

/-! ### 3. Level Stabilizers, Subgroup Closure, and Permanence -/

/-- Every full level stabilizer `levelStabilizer ⊤ n` is open in `TreeAut X`. -/
theorem isOpen_levelStabilizer_top (n : ℕ) :
    IsOpen (levelStabilizer (⊤ : Subgroup (TreeAut X)) n : Set (TreeAut X)) := by
  rw [levelStabilizer_top_eq_ker]
  exact (isOpen_discrete ({1} : Set (TruncatedTreeAut X n))).preimage (continuous_truncHom n)

/-- Every full level stabilizer `levelStabilizer ⊤ n` is closed in `TreeAut X`. -/
theorem isClosed_levelStabilizer_top (n : ℕ) :
    IsClosed (levelStabilizer (⊤ : Subgroup (TreeAut X)) n : Set (TreeAut X)) := by
  rw [levelStabilizer_top_eq_ker]
  exact (isClosed_discrete ({1} : Set (TruncatedTreeAut X n))).preimage (continuous_truncHom n)

private theorem coe_levelStabilizer_subgroupOf (G : Subgroup (TreeAut X)) (n : ℕ) :
    (((levelStabilizer G n).subgroupOf G : Subgroup G) : Set G) =
      Subtype.val ⁻¹' (levelStabilizer (⊤ : Subgroup (TreeAut X)) n : Set (TreeAut X)) := by
  ext ⟨g, hg⟩
  simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_levelStabilizer_iff_truncHom,
    Set.mem_preimage, levelStabilizer_top_eq_ker, MonoidHom.mem_ker, and_iff_right hg]

/-- For any subgroup `G ≤ TreeAut X`, `(levelStabilizer G n).subgroupOf G` is open in `G`. -/
theorem isOpen_levelStabilizer (G : Subgroup (TreeAut X)) (n : ℕ) :
    IsOpen (((levelStabilizer G n).subgroupOf G : Subgroup G) : Set G) := by
  rw [coe_levelStabilizer_subgroupOf]
  exact (isOpen_levelStabilizer_top n).preimage continuous_subtypeVal

/-- For any subgroup `G ≤ TreeAut X`, `(levelStabilizer G n).subgroupOf G` is closed in `G`. -/
theorem isClosed_levelStabilizer (G : Subgroup (TreeAut X)) (n : ℕ) :
    IsClosed (((levelStabilizer G n).subgroupOf G : Subgroup G) : Set G) := by
  rw [coe_levelStabilizer_subgroupOf]
  exact (isClosed_levelStabilizer_top n).preimage continuous_subtypeVal

/-- If `G ≤ TreeAut X` is closed, then `levelStabilizer G n` is closed in `TreeAut X`. -/
theorem isClosed_levelStabilizer_of_isClosed {G : Subgroup (TreeAut X)}
    (hG : IsClosed (G : Set (TreeAut X))) (n : ℕ) :
    IsClosed (levelStabilizer G n : Set (TreeAut X)) := by
  rw [levelStabilizer_eq_inf_top, Subgroup.coe_inf]
  exact hG.inter (isClosed_levelStabilizer_top n)

/-- Characterization of topological closure of a subgroup $G \le \mathrm{Aut}(X^*)$:
$g \in \overline{G}$ if and only if $\mathrm{res}_n(g) \in \mathrm{res}_n(G)$ for every
$n \in \mathbb{N}$. -/
theorem mem_topologicalClosure_subgroup_iff {G : Subgroup (TreeAut X)} {g : TreeAut X} :
    g ∈ G.topologicalClosure ↔ ∀ n : ℕ, TreeAut.truncHom n g ∈ G.map (TreeAut.truncHom n) := by
  refine ⟨fun hg n ↦ Subgroup.topologicalClosure_minimal _ (Subgroup.le_comap_map _ G)
      ((isClosed_discrete _).preimage (continuous_truncHom n)) hg, fun h ↦ ?_⟩
  change g ∈ (G.topologicalClosure : Set (TreeAut X))
  rw [Subgroup.topologicalClosure_coe, mem_closure_iff]
  intro U hU hgU
  rw [isInducing_truncPiHom.isOpen_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  rw [isOpen_pi_iff] at hV
  obtain ⟨s, u, hu_open, hu_sub⟩ := hV (truncPiHom g) hgU
  obtain ⟨h, hhG, hhN⟩ := h (s.sup id)
  refine ⟨h, hu_sub fun n hn ↦ ?_, hhG⟩
  have hne : TreeAut.truncHom n h = TreeAut.truncHom n g := by
    have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
    rw [← TruncatedTreeAut.castLE_truncHom hle h, hhN, TruncatedTreeAut.castLE_truncHom]
  simpa [hne] using (hu_open n hn).2

/-- Truncating the topological closure of a subgroup $G \le \mathrm{Aut}(X^*)$ to any finite depth
$n$ yields the same image as truncating $G$ itself:
$\mathrm{res}_n(\overline{G}) = \mathrm{res}_n(G)$. -/
@[simp]
theorem map_truncHom_topologicalClosure (G : Subgroup (TreeAut X)) (n : ℕ) :
    G.topologicalClosure.map (TreeAut.truncHom n) = G.map (TreeAut.truncHom n) :=
  le_antisymm (by rintro _ ⟨g, hg, rfl⟩; exact mem_topologicalClosure_subgroup_iff.mp hg n)
    (Subgroup.map_mono G.le_topologicalClosure)

/-- Topological closure preserves self-similarity of subgroups of `TreeAut X`. -/
theorem IsSelfSimilar.topologicalClosure {G : Subgroup (TreeAut X)} (hG : IsSelfSimilar G) :
    IsSelfSimilar G.topologicalClosure := by
  rw [isSelfSimilar_iff_forall_restrictLetter]
  intro g hg x
  rw [mem_topologicalClosure_subgroup_iff]
  intro n
  obtain ⟨h, hhG, hh⟩ := mem_topologicalClosure_subgroup_iff.mp hg (n + 1)
  refine ⟨h.restrictLetter x, (isSelfSimilar_iff_forall_restrictLetter G).mp hG h hhG x, ?_⟩
  rw [← TruncatedTreeAut.truncHom_restrictLetter, hh, TruncatedTreeAut.truncHom_restrictLetter]

/-- Topological closure preserves level-$n$ transitivity. -/
theorem ActsTransitivelyOnLevel.topologicalClosure {G : Subgroup (TreeAut X)} {n : ℕ}
    (hG : ActsTransitivelyOnLevel G n) : ActsTransitivelyOnLevel G.topologicalClosure n :=
  hG.mono G.le_topologicalClosure

/-- Topological closure preserves level-transitivity. -/
theorem IsLevelTransitive.topologicalClosure {G : Subgroup (TreeAut X)} (hG : IsLevelTransitive G) :
    IsLevelTransitive G.topologicalClosure :=
  fun n ↦ (hG n).topologicalClosure

private theorem relIndex_topologicalClosure_ne_zero {A A' B : Subgroup (TreeAut X)}
    (hAA' : A ≤ A') (hidx : A.relIndex B ≠ 0) (hA'closed : IsClosed (A' : Set (TreeAut X))) :
    A'.relIndex B.topologicalClosure ≠ 0 := by
  have : (A.subgroupOf B).FiniteIndex := ⟨hidx⟩
  have : Finite (B ⧸ A.subgroupOf B) := Subgroup.finite_quotient_of_finiteIndex
  let s : Set B := Set.range (Quotient.out : (B ⧸ A.subgroupOf B) → B)
  have hBcov : (B : Set (TreeAut X)) ⊆ ⋃ b ∈ s, (fun z : TreeAut X ↦ (b : TreeAut X) * z) ''
      (A' : Set (TreeAut X)) := fun g hg ↦ by
    let q : B ⧸ A.subgroupOf B := QuotientGroup.mk ⟨g, hg⟩
    have hmem : q.out⁻¹ * ⟨g, hg⟩ ∈ A.subgroupOf B := QuotientGroup.eq.mp (Quotient.out_eq q)
    exact Set.mem_iUnion₂.mpr ⟨q.out, ⟨q, rfl⟩, (q.out : TreeAut X)⁻¹ * g, hAA' hmem, by simp⟩
  have hBbar_cov : (B.topologicalClosure : Set (TreeAut X)) ⊆
      ⋃ b ∈ s, (fun z : TreeAut X ↦ (b : TreeAut X) * z) '' (A' : Set (TreeAut X)) := by
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal hBcov <| (Set.finite_range _).isClosed_biUnion fun b _ ↦
      (Homeomorph.mulLeft (b : TreeAut X)).isClosed_image.mpr hA'closed
  let f : B ⧸ A.subgroupOf B → B.topologicalClosure ⧸ A'.subgroupOf B.topologicalClosure :=
    Quotient.map' (fun b : B ↦ ⟨b.val, B.le_topologicalClosure b.property⟩) fun _ _ hrel ↦ by
      rw [QuotientGroup.leftRel_apply] at hrel ⊢; exact hAA' hrel
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨⟨g, hg⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨b, _, a, ha, hba⟩ := Set.mem_iUnion₂.mp (hBbar_cov hg)
    refine ⟨QuotientGroup.mk b, Quotient.sound' ?_⟩
    rw [QuotientGroup.leftRel_apply]
    change (b : TreeAut X)⁻¹ * g ∈ A'
    rwa [← hba, inv_mul_cancel_left]
  have : Finite (B.topologicalClosure ⧸ A'.subgroupOf B.topologicalClosure) :=
    Finite.of_surjective f hf_surj
  have : (A'.subgroupOf B.topologicalClosure).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.FiniteIndex.index_ne_zero

private theorem isClosed_branchingProduct {K : Subgroup (TreeAut X)}
    (hK : IsClosed (K : Set (TreeAut X))) :
    IsClosed (branchingProduct K : Set (TreeAut X)) := by
  have hset : (branchingProduct K : Set (TreeAut X)) =
      (levelStabilizer (⊤ : Subgroup (TreeAut X)) 1 : Set (TreeAut X)) ∩
        ⋂ x : X, (fun g : TreeAut X ↦ g.restrictLetter x) ⁻¹' (K : Set (TreeAut X)) := by
    ext g; simp [mem_branchingProduct_iff]
  exact hset ▸ (isClosed_levelStabilizer_top 1).inter
    (isClosed_iInter fun x ↦ hK.preimage (continuous_restrictLetter x))

/-- Topological closure preserves the regular branch property: if $G$ is regular branch over $K$,
then $\overline{G}$ is regular branch over $\overline{K}$. -/
theorem IsRegularBranchOver.topologicalClosure {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) :
    IsRegularBranchOver G.topologicalClosure K.topologicalClosure := by
  have hbp_le : branchingProduct K.topologicalClosure ≤ K.topologicalClosure := by
    intro g ⟨hg1, hgsec⟩
    rw [mem_levelStabilizer_one_iff] at hg1
    rw [mem_topologicalClosure_subgroup_iff]
    rintro (_ | d)
    · exact ⟨1, K.one_mem, Subsingleton.elim _ _⟩
    · choose k hk hk_eq using fun x : X ↦ mem_topologicalClosure_subgroup_iff.mp (hgsec x) d
      have hhK : wreathMk 1 k ∈ K := h.branchingProduct_le <|
        mem_branchingProduct_iff_firstLevelPerm.mpr
          ⟨firstLevelPerm_wreathMk _ _, fun x ↦ by rw [restrictLetter_wreathMk]; exact hk x⟩
      refine ⟨wreathMk 1 k, hhK, ?_⟩
      rw [TruncatedTreeAut.truncHom_wreathMk]
      have hsec_eq : (fun x : X ↦ TreeAut.truncHom d (k x)) =
          (TreeAut.truncHom (d + 1) g).restrictLetter :=
        funext fun x ↦ by rw [TruncatedTreeAut.truncHom_restrictLetter, hk_eq x]
      rw [hsec_eq, ← hg1.2, ← TruncatedTreeAut.firstLevelPerm_truncHom d g,
        TruncatedTreeAut.wreathMk_firstLevelPerm_restrictLetter]
  refine ⟨h.isLevelTransitive.topologicalClosure, Subgroup.topologicalClosure_mono h.le,
    ⟨fun ⟨k, hk⟩ hkK ⟨g, hg⟩ ↦ ?_⟩, relIndex_topologicalClosure_ne_zero K.le_topologicalClosure
      h.relIndex_ne_zero (Subgroup.isClosed_topologicalClosure K), hbp_le, ?_⟩
  · rw [Subgroup.mem_subgroupOf] at hkK ⊢
    change g * k * g⁻¹ ∈ K.topologicalClosure
    rw [mem_topologicalClosure_subgroup_iff]
    intro n
    obtain ⟨g₀, hg₀, hgn⟩ := mem_topologicalClosure_subgroup_iff.mp hg n
    obtain ⟨k₀, hk₀, hkn⟩ := mem_topologicalClosure_subgroup_iff.mp hkK n
    have hconj : g₀ * k₀ * g₀⁻¹ ∈ K := by
      have := h.normal_subgroupOf.conj_mem ⟨k₀, h.le hk₀⟩ hk₀ ⟨g₀, hg₀⟩
      simpa [Subgroup.mem_subgroupOf] using this
    exact ⟨g₀ * k₀ * g₀⁻¹, hconj, by simp [hgn, hkn]⟩
  · refine relIndex_topologicalClosure_ne_zero (A := branchingProduct K)
      (A' := branchingProduct K.topologicalClosure) (B := K) (fun g hg ↦ ?_)
      h.relIndex_branchingProduct_ne_zero
      (isClosed_branchingProduct (Subgroup.isClosed_topologicalClosure K))
    rw [mem_branchingProduct_iff] at hg ⊢
    exact ⟨hg.1, fun x ↦ K.le_topologicalClosure (hg.2 x)⟩

/-- Topological closure preserves the property of being a regular branch group. -/
theorem IsRegularBranch.topologicalClosure {G : Subgroup (TreeAut X)} (hG : IsRegularBranch G) :
    IsRegularBranch G.topologicalClosure :=
  ⟨_, hG.choose_spec.topologicalClosure⟩

end ProfiniteTopology

/-! ### 4. Iterated Wreath Subsets and Subgroups (`W_S`, `W_H`) -/

section IteratedWreath

variable {X : Type*}

/-- Iterated wreath subset $W_S = \{g \in \mathrm{Aut}(X^*) \mid \forall v \in X^*,\;
\sigma_{g|_v} \in S\}$ associated to a subset $S \subseteq \mathrm{Sym}(X)$. -/
def iteratedWreathSet (X : Type*) (S : Set (Equiv.Perm X)) : Set (TreeAut X) :=
  {g | ∀ v : List X, (g.restrict v).firstLevelPerm ∈ S}

/-- Definitional unfolding of `TreeAut.iteratedWreathSet X S`. -/
theorem iteratedWreathSet_def (X : Type*) (S : Set (Equiv.Perm X)) :
    iteratedWreathSet X S = {g | ∀ v : List X, (g.restrict v).firstLevelPerm ∈ S} := rfl

/-- Membership characterization for `TreeAut.iteratedWreathSet X S`. -/
@[simp, grind =]
theorem mem_iteratedWreathSet_iff {S : Set (Equiv.Perm X)} {g : TreeAut X} :
    g ∈ iteratedWreathSet X S ↔ ∀ v : List X, (g.restrict v).firstLevelPerm ∈ S := Iff.rfl

/-- Recursive characterization of `TreeAut.iteratedWreathSet X S` via first-level permutation and
single-letter sections. -/
theorem mem_iteratedWreathSet_iff_firstLevelPerm {S : Set (Equiv.Perm X)} {g : TreeAut X} :
    g ∈ iteratedWreathSet X S ↔
      g.firstLevelPerm ∈ S ∧ ∀ x : X, g.restrictLetter x ∈ iteratedWreathSet X S := by
  refine ⟨fun hg ↦ ⟨by simpa using hg [], fun x w ↦ ?_⟩, fun ⟨h1, hsec⟩ v ↦ ?_⟩
  · rw [← restrict_cons]; exact hg (x :: w)
  · cases v with
    | nil => simpa using h1
    | cons x w => rw [restrict_cons]; exact hsec x w

/-- Recursive characterization of `TreeAut.iteratedWreathSet X S` on `wreathMk σ f`. -/
@[grind =]
theorem mem_iteratedWreathSet_iff_wreathMk {S : Set (Equiv.Perm X)} {σ : Equiv.Perm X}
    {f : X → TreeAut X} :
    wreathMk σ f ∈ iteratedWreathSet X S ↔ σ ∈ S ∧ ∀ x : X, f x ∈ iteratedWreathSet X S := by
  rw [mem_iteratedWreathSet_iff_firstLevelPerm, firstLevelPerm_wreathMk]
  simp

/-- If $S = \emptyset$, then `TreeAut.iteratedWreathSet X ∅ = ∅`. -/
@[simp]
theorem iteratedWreathSet_empty : iteratedWreathSet X ∅ = ∅ := by
  ext g
  simp only [mem_iteratedWreathSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨[], id⟩

/-- If $S$ is nonempty, then `TreeAut.iteratedWreathSet X S` is nonempty (witnessed by a
constant-action Mealy automaton). -/
theorem nonempty_iteratedWreathSet_of_nonempty {S : Set (Equiv.Perm X)} (hS : S.Nonempty) :
    (iteratedWreathSet X S).Nonempty := by
  obtain ⟨σ, hσ⟩ := hS
  let M : MealyAutomaton Unit X := ⟨fun _ ↦ σ, fun _ _ ↦ ()⟩
  refine ⟨M.toTreeAut (), fun v ↦ ?_⟩
  rw [MealyAutomaton.restrict_toTreeAut, MealyAutomaton.firstLevelPerm_toTreeAut]
  exact hσ

/-- Every iterated wreath subset $W_S \subseteq \mathrm{Aut}(X^*)$ is closed in the profinite
topology. -/
theorem isClosed_iteratedWreathSet (S : Set (Equiv.Perm X)) :
    IsClosed (iteratedWreathSet X S) := by
  have hset : iteratedWreathSet X S =
      ⋂ v : List X, (fun g : TreeAut X ↦ TreeAut.truncHom 1 (g.restrict v)) ⁻¹'
        {p : TruncatedTreeAut X 1 | p.firstLevelPerm ∈ S} := by
    ext g; simp [TruncatedTreeAut.firstLevelPerm_truncHom]
  rw [hset]
  exact isClosed_iInter fun v ↦
    (isClosed_discrete _).preimage ((continuous_truncHom 1).comp (continuous_restrict v))

/-- Iterated wreath subgroup $W_H = \{g \in \mathrm{Aut}(X^*) \mid \forall v \in X^*,\;
\sigma_{g|_v} \in H\} \le \mathrm{Aut}(X^*)$ associated to a subgroup $H \le \mathrm{Sym}(X)$. -/
def iteratedWreathSubgroup (X : Type*) (H : Subgroup (Equiv.Perm X)) : Subgroup (TreeAut X) where
  carrier := iteratedWreathSet X (H : Set (Equiv.Perm X))
  one_mem' v := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ v := by
    rw [restrict_mul, firstLevelPerm_mul]; exact H.mul_mem (hg₁ (g₂ v)) (hg₂ v)
  inv_mem' {g} hg v := by
    rw [restrict_inv, firstLevelPerm_inv]; exact H.inv_mem (hg (g⁻¹ v))

/-- Underlying set of `TreeAut.iteratedWreathSubgroup X H` equals
`TreeAut.iteratedWreathSet X H`. -/
@[simp]
theorem coe_iteratedWreathSubgroup (X : Type*) (H : Subgroup (Equiv.Perm X)) :
    (iteratedWreathSubgroup X H : Set (TreeAut X)) =
      iteratedWreathSet X (H : Set (Equiv.Perm X)) :=
  rfl

/-- Membership characterization for `TreeAut.iteratedWreathSubgroup X H`. -/
@[simp, grind =]
theorem mem_iteratedWreathSubgroup_iff {H : Subgroup (Equiv.Perm X)} {g : TreeAut X} :
    g ∈ iteratedWreathSubgroup X H ↔ ∀ v : List X, (g.restrict v).firstLevelPerm ∈ H := Iff.rfl

/-- Recursive characterization of `TreeAut.iteratedWreathSubgroup X H` on `wreathMk σ f`. -/
@[grind =]
theorem mem_iteratedWreathSubgroup_iff_wreathMk {H : Subgroup (Equiv.Perm X)} {σ : Equiv.Perm X}
    {f : X → TreeAut X} :
    wreathMk σ f ∈ iteratedWreathSubgroup X H ↔
      σ ∈ H ∧ ∀ x : X, f x ∈ iteratedWreathSubgroup X H :=
  mem_iteratedWreathSet_iff_wreathMk

/-- Every iterated wreath subgroup $W_H \le \mathrm{Aut}(X^*)$ is closed in the profinite
topology. -/
theorem isClosed_iteratedWreathSubgroup (H : Subgroup (Equiv.Perm X)) :
    IsClosed (iteratedWreathSubgroup X H : Set (TreeAut X)) :=
  isClosed_iteratedWreathSet (H : Set (Equiv.Perm X))

/-- Every iterated wreath subgroup $W_H \le \mathrm{Aut}(X^*)$ is self-similar. -/
theorem isSelfSimilar_iteratedWreathSubgroup (H : Subgroup (Equiv.Perm X)) :
    IsSelfSimilar (iteratedWreathSubgroup X H) :=
  fun _ hg v w ↦ by simpa [restrict_append] using hg (v ++ w)

/-- For every $n \in \mathbb{N}$, $W_H$ acts transitively on level $n + 1$ if and only if
$H \le \mathrm{Sym}(X)$ acts transitively on $X$. -/
theorem actsTransitivelyOnLevel_iteratedWreathSubgroup_succ_iff (H : Subgroup (Equiv.Perm X))
    (n : ℕ) :
    ActsTransitivelyOnLevel (iteratedWreathSubgroup X H) (n + 1) ↔
      MulAction.IsPretransitive H X := by
  refine ⟨fun htrans ↦ ⟨fun x y ↦ ?_⟩, fun hH ↦ ?_⟩
  · let u : List.Vector X (n + 1) := ⟨x :: List.replicate n x, by simp⟩
    let v : List.Vector X (n + 1) := ⟨y :: List.replicate n x, by simp⟩
    obtain ⟨⟨g, hg⟩, hgu⟩ := htrans.exists_smul_eq u v
    have hlist : g (x :: List.replicate n x) = y :: List.replicate n x :=
      congrArg List.Vector.toList hgu
    rw [apply_cons, List.cons.injEq] at hlist
    exact ⟨⟨g.firstLevelPerm, by simpa using hg []⟩, hlist.1⟩
  · induction n with
    | zero =>
      rw [actsTransitivelyOnLevel_one_iff_map_firstLevelHom]
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨⟨σ, hσ⟩, rfl⟩ := hH.exists_smul_eq x y
      exact ⟨⟨σ, wreathMk σ 1, mem_iteratedWreathSubgroup_iff_wreathMk.mpr
        ⟨hσ, fun _ ↦ Subgroup.one_mem _⟩, by simp⟩, rfl⟩
    | succ m ih =>
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨x, u', rfl⟩ := List.Vector.exists_eq_cons u
      obtain ⟨y, v', rfl⟩ := List.Vector.exists_eq_cons v
      obtain ⟨⟨σ, hσ⟩, hσx⟩ := hH.exists_smul_eq x y
      obtain ⟨⟨g', hg'⟩, hg'u⟩ := ih.exists_smul_eq u' v'
      let g : TreeAut X := wreathMk σ (fun _ ↦ g')
      have hg : g ∈ iteratedWreathSubgroup X H :=
        mem_iteratedWreathSubgroup_iff_wreathMk.mpr ⟨hσ, fun _ ↦ hg'⟩
      refine ⟨⟨g, hg⟩, List.Vector.eq _ _ ?_⟩
      have hσx' : σ x = y := hσx
      have hg'_list : g' u'.toList = v'.toList := congrArg List.Vector.toList hg'u
      change wreathMk σ (fun _ ↦ g') (x :: u'.toList) = y :: v'.toList
      rw [wreathMk_cons, hσx', hg'_list]

/-- For every positive level $n > 0$, $W_H$ acts transitively on level $n$ if and only if
$H \le \mathrm{Sym}(X)$ acts transitively on $X$. -/
theorem actsTransitivelyOnLevel_iteratedWreathSubgroup_iff (H : Subgroup (Equiv.Perm X))
    {n : ℕ} (hn : 0 < n) :
    ActsTransitivelyOnLevel (iteratedWreathSubgroup X H) n ↔ MulAction.IsPretransitive H X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact actsTransitivelyOnLevel_iteratedWreathSubgroup_succ_iff H m

/-- The iterated wreath subgroup $W_H$ is level-transitive if and only if $H$ acts transitively
on $X$. -/
theorem isLevelTransitive_iteratedWreathSubgroup_iff (H : Subgroup (Equiv.Perm X)) :
    IsLevelTransitive (iteratedWreathSubgroup X H) ↔ MulAction.IsPretransitive H X :=
  ⟨fun h ↦ (actsTransitivelyOnLevel_iteratedWreathSubgroup_succ_iff H 0).mp (h 1),
    fun h n ↦ by
      cases n with
      | zero => exact actsTransitivelyOnLevel_zero _
      | succ m => exact (actsTransitivelyOnLevel_iteratedWreathSubgroup_succ_iff H m).mpr h⟩

/-- Over a finite alphabet $X$, if $H \le \mathrm{Sym}(X)$ acts transitively on $X$, then the
iterated wreath subgroup $W_H$ is a regular branch group over its first-level stabilizer
$\mathrm{St}_{W_H}(1)$. -/
theorem isRegularBranchOver_iteratedWreathSubgroup_levelStabilizer_one [Finite X]
    {H : Subgroup (Equiv.Perm X)} (hH : MulAction.IsPretransitive H X) :
    IsRegularBranchOver (iteratedWreathSubgroup X H)
      (levelStabilizer (iteratedWreathSubgroup X H) 1) := by
  set G := iteratedWreathSubgroup X H
  set K := levelStabilizer G 1
  have hK_eq : K = branchingProduct G := by
    ext g
    rw [mem_levelStabilizer_one_iff, mem_branchingProduct_iff_firstLevelPerm, and_comm]
    refine and_congr_right fun h1 ↦ ?_
    change g ∈ iteratedWreathSet X (H : Set (Equiv.Perm X)) ↔ _
    rw [mem_iteratedWreathSet_iff_firstLevelPerm, h1]
    simp [G]
  refine ⟨(isLevelTransitive_iteratedWreathSubgroup_iff H).mpr hH, levelStabilizer_le G 1,
    instNormalLevelStabilizerSubgroupOf G 1, relIndex_levelStabilizer_ne_zero G 1, ?_, ?_⟩
  · intro g hg
    rw [mem_branchingProduct_iff_firstLevelPerm] at hg
    rw [mem_levelStabilizer_one_iff]
    refine ⟨mem_iteratedWreathSet_iff_firstLevelPerm.mpr
      ⟨hg.1.symm ▸ H.one_mem, fun x ↦ (hg.2 x).1⟩, hg.1⟩
  · have hKfin : (K.subgroupOf G).FiniteIndex := instFiniteIndexLevelStabilizerSubgroupOf G 1
    have hfinQ : Finite (G ⧸ K.subgroupOf G) := Subgroup.finite_quotient_of_finiteIndex
    let eG : K ≃* (X → G) := (MulEquiv.subgroupCongr hK_eq).trans (branchingProductMulEquiv G)
    let q : K →* (X → (G ⧸ K.subgroupOf G)) :=
      MonoidHom.pi fun x ↦ (QuotientGroup.mk' (K.subgroupOf G)).comp
        ((Pi.evalMonoidHom (fun _ : X ↦ G) x).comp eG.toMonoidHom)
    have hker : q.ker = (branchingProduct K).subgroupOf K := by
      ext k
      rw [MonoidHom.mem_ker, funext_iff, Subgroup.mem_subgroupOf,
        mem_branchingProduct_iff_firstLevelPerm]
      have hk1 : k.val.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp k.property).2
      simp [q, eG, hk1, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have : Finite (X → (G ⧸ K.subgroupOf G)) := Pi.finite
    have : Finite (K ⧸ q.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective q)
    rw [hker] at this
    have : ((branchingProduct K).subgroupOf K).FiniteIndex :=
      Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.FiniteIndex.index_ne_zero

end IteratedWreath

end TreeAut

/-! ### 5. Finite-Level Truncations of Iterated Wreath Sets and Cardinalities -/

namespace TruncatedTreeAut

section IteratedWreath

variable {X : Type*}

/-- Finite-level truncation $W_{S,n} = \mathrm{res}_n(W_S) \subseteq \mathrm{Aut}(X^{[n]})$ of
the iterated wreath subset $W_S$. -/
def iteratedWreathSet (X : Type*) (S : Set (Equiv.Perm X)) (n : ℕ) :
    Set (TruncatedTreeAut X n) :=
  (TreeAut.truncHom n) '' TreeAut.iteratedWreathSet X S

/-- Definitional unfolding of `TruncatedTreeAut.iteratedWreathSet`. -/
theorem iteratedWreathSet_def (X : Type*) (S : Set (Equiv.Perm X)) (n : ℕ) :
    iteratedWreathSet X S n = (TreeAut.truncHom n) '' TreeAut.iteratedWreathSet X S := rfl

/-- Membership characterization of `TruncatedTreeAut.iteratedWreathSet X S n`. -/
@[simp, grind =]
theorem mem_iteratedWreathSet_iff {S : Set (Equiv.Perm X)} {n : ℕ} {p : TruncatedTreeAut X n} :
    p ∈ iteratedWreathSet X S n ↔
      ∃ g ∈ TreeAut.iteratedWreathSet X S, TreeAut.truncHom n g = p := Iff.rfl

/-- At depth $0$, $p \in W_{S,0}$ holds if and only if $S$ is nonempty. -/
theorem mem_iteratedWreathSet_zero_iff {S : Set (Equiv.Perm X)} {p : TruncatedTreeAut X 0} :
    p ∈ iteratedWreathSet X S 0 ↔ S.Nonempty := by
  refine ⟨fun ⟨g, hg, _⟩ ↦ ⟨g.firstLevelPerm, by simpa using hg []⟩, fun hS ↦ ?_⟩
  obtain ⟨g, hg⟩ := TreeAut.nonempty_iteratedWreathSet_of_nonempty hS
  exact ⟨g, hg, Subsingleton.elim _ _⟩

/-- At depth $0$, $W_{S,0} = \mathrm{univ}$ whenever $S$ is nonempty. -/
theorem iteratedWreathSet_zero_of_nonempty {S : Set (Equiv.Perm X)} (hS : S.Nonempty) :
    iteratedWreathSet X S 0 = Set.univ := by
  ext p; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ mem_iteratedWreathSet_zero_iff.mpr hS⟩

/-- For every depth $n$, `TruncatedTreeAut.iteratedWreathSet X ∅ n = ∅`. -/
@[simp]
theorem iteratedWreathSet_empty (n : ℕ) : iteratedWreathSet X ∅ n = ∅ := by
  simp [iteratedWreathSet]

/-- Recursive membership characterization of `TruncatedTreeAut.iteratedWreathSet` at depth
$n + 1$: $p \in W_{S, n+1}$ iff $\sigma_p \in S$ and $p|_x \in W_{S, n}$ for all $x \in X$. -/
theorem mem_iteratedWreathSet_succ_iff {S : Set (Equiv.Perm X)} {n : ℕ}
    {p : TruncatedTreeAut X (n + 1)} :
    p ∈ iteratedWreathSet X S (n + 1) ↔
      p.firstLevelPerm ∈ S ∧ ∀ x : X, p.restrictLetter x ∈ iteratedWreathSet X S n := by
  refine ⟨?_, fun ⟨h1, hsec⟩ ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    rw [TreeAut.mem_iteratedWreathSet_iff_firstLevelPerm] at hg
    exact ⟨by simpa using hg.1, fun x ↦
      ⟨g.restrictLetter x, hg.2 x, (truncHom_restrictLetter n g x).symm⟩⟩
  · choose f hf hf_eq using hsec
    exact ⟨TreeAut.wreathMk p.firstLevelPerm f,
      TreeAut.mem_iteratedWreathSet_iff_wreathMk.mpr ⟨h1, hf⟩,
      by rw [truncHom_wreathMk]; simp_rw [hf_eq]; exact wreathMk_firstLevelPerm_restrictLetter p⟩

/-- Recursive characterization of `TruncatedTreeAut.iteratedWreathSet` on `wreathMk σ f`. -/
@[grind =]
theorem wreathMk_mem_iteratedWreathSet_iff {S : Set (Equiv.Perm X)} {n : ℕ}
    {σ : Equiv.Perm X} {f : X → TruncatedTreeAut X n} :
    wreathMk σ f ∈ iteratedWreathSet X S (n + 1) ↔
      σ ∈ S ∧ ∀ x : X, f x ∈ iteratedWreathSet X S n := by
  rw [mem_iteratedWreathSet_succ_iff, firstLevelPerm_wreathMk]; simp

/-- Finite-level truncation $W_{H, n} = \mathrm{res}_n(W_H) \le \mathrm{Aut}(X^{[n]})$ of the
iterated wreath subgroup $W_H$. -/
def iteratedWreathSubgroup (X : Type*) (H : Subgroup (Equiv.Perm X)) (n : ℕ) :
    Subgroup (TruncatedTreeAut X n) :=
  (TreeAut.iteratedWreathSubgroup X H).map (TreeAut.truncHom n)

/-- Definitional unfolding of `TruncatedTreeAut.iteratedWreathSubgroup`. -/
theorem iteratedWreathSubgroup_def (X : Type*) (H : Subgroup (Equiv.Perm X)) (n : ℕ) :
    iteratedWreathSubgroup X H n =
      (TreeAut.iteratedWreathSubgroup X H).map (TreeAut.truncHom n) := rfl

/-- The underlying set of `TruncatedTreeAut.iteratedWreathSubgroup X H n` is
`TruncatedTreeAut.iteratedWreathSet X H n`. -/
@[simp]
theorem coe_iteratedWreathSubgroup (X : Type*) (H : Subgroup (Equiv.Perm X)) (n : ℕ) :
    (iteratedWreathSubgroup X H n : Set (TruncatedTreeAut X n)) =
      iteratedWreathSet X (H : Set (Equiv.Perm X)) n := by
  ext p; simp [iteratedWreathSubgroup, iteratedWreathSet]

/-- Membership characterization for `TruncatedTreeAut.iteratedWreathSubgroup X H n`. -/
@[simp, grind =]
theorem mem_iteratedWreathSubgroup_iff {H : Subgroup (Equiv.Perm X)} {n : ℕ}
    {p : TruncatedTreeAut X n} :
    p ∈ iteratedWreathSubgroup X H n ↔
      p ∈ iteratedWreathSet X (H : Set (Equiv.Perm X)) n := by
  rw [← SetLike.mem_coe, coe_iteratedWreathSubgroup]

/-- At depth $0$, `TruncatedTreeAut.iteratedWreathSubgroup X H 0 = ⊤`. -/
@[simp]
theorem iteratedWreathSubgroup_zero (X : Type*) (H : Subgroup (Equiv.Perm X)) :
    iteratedWreathSubgroup X H 0 = ⊤ := by
  ext p
  exact ⟨fun _ ↦ Subgroup.mem_top _,
    fun _ ↦ mem_iteratedWreathSubgroup_iff.mpr (mem_iteratedWreathSet_zero_iff.mpr ⟨1, H.one_mem⟩)⟩

/-- Recursive membership characterization of `TruncatedTreeAut.iteratedWreathSubgroup` at depth
$n + 1$. -/
theorem mem_iteratedWreathSubgroup_succ_iff {H : Subgroup (Equiv.Perm X)} {n : ℕ}
    {p : TruncatedTreeAut X (n + 1)} :
    p ∈ iteratedWreathSubgroup X H (n + 1) ↔
      p.firstLevelPerm ∈ H ∧ ∀ x : X, p.restrictLetter x ∈ iteratedWreathSubgroup X H n := by
  simpa using mem_iteratedWreathSet_succ_iff (S := (H : Set (Equiv.Perm X))) (p := p)

private def iteratedWreathSetSuccEquiv (X : Type*) (S : Set (Equiv.Perm X)) (n : ℕ) :
    iteratedWreathSet X S (n + 1) ≃ S × (X → iteratedWreathSet X S n) where
  toFun p := ⟨⟨p.val.firstLevelPerm, (mem_iteratedWreathSet_succ_iff.mp p.property).1⟩,
    fun x ↦ ⟨p.val.restrictLetter x, (mem_iteratedWreathSet_succ_iff.mp p.property).2 x⟩⟩
  invFun q := ⟨wreathMk q.1.val (fun x ↦ (q.2 x).val),
    wreathMk_mem_iteratedWreathSet_iff.mpr ⟨q.1.property, fun x ↦ (q.2 x).property⟩⟩
  left_inv p := Subtype.ext (wreathMk_firstLevelPerm_restrictLetter p.val)
  right_inv q := Prod.ext (Subtype.ext (firstLevelPerm_wreathMk q.1.val _))
    (funext fun x ↦ Subtype.ext (restrictLetter_wreathMk q.1.val (fun y ↦ (q.2 y).val) x))

/-- Exact cardinality recurrence for finite-level iterated wreath sets over a finite alphabet $X$,
valid unconditionally (including $S = \emptyset$):
$|W_{S, n+1}| = |S| \cdot |W_{S, n}|^{|X|}$. -/
theorem card_iteratedWreathSet_succ [Fintype X] (S : Set (Equiv.Perm X)) (n : ℕ) :
    Nat.card (iteratedWreathSet X S (n + 1)) =
      Nat.card S * Nat.card (iteratedWreathSet X S n) ^ Fintype.card X := by
  rw [Nat.card_congr (iteratedWreathSetSuccEquiv X S n), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := X)]

/-- Cardinality of `TruncatedTreeAut.iteratedWreathSet X S n` when $S$ is nonempty:
$|W_{S, n}| = |S|^{\sum_{k=0}^{n-1} |X|^k}$. -/
theorem card_iteratedWreathSet_of_nonempty [Fintype X] {S : Set (Equiv.Perm X)} (hS : S.Nonempty)
    (n : ℕ) :
    Nat.card (iteratedWreathSet X S n) =
      Nat.card S ^ (∑ k ∈ Finset.range n, Fintype.card X ^ k) := by
  induction n with
  | zero => simp [iteratedWreathSet_zero_of_nonempty hS]
  | succ n ih =>
    rw [card_iteratedWreathSet_succ, ih, Finset.sum_range_succ', pow_zero,
      pow_add, pow_one, mul_comm (Nat.card S ^ _), ← pow_mul]
    congr 2; rw [Finset.sum_mul]; simp_rw [← pow_succ]

/-- Cardinality of `TruncatedTreeAut.iteratedWreathSet X S n` at positive depth $n > 0$
(valid even if $S = \emptyset$). -/
theorem card_iteratedWreathSet_of_pos [Fintype X] (S : Set (Equiv.Perm X)) {n : ℕ} (hn : 0 < n) :
    Nat.card (iteratedWreathSet X S n) =
      Nat.card S ^ (∑ k ∈ Finset.range n, Fintype.card X ^ k) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hsum_pos : 0 < ∑ k ∈ Finset.range n, Fintype.card X ^ k :=
      lt_of_lt_of_le (by simp)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn))
    simp [hsum_pos.ne']
  · exact card_iteratedWreathSet_of_nonempty hS n

/-- Exact cardinality formula for `TruncatedTreeAut.iteratedWreathSet X S n` for all
$S \subseteq \mathrm{Sym}(X)$ and all $n \in \mathbb{N}$, avoiding the $0^0 = 1$ degeneracy when
$n = 0$ and $S = \emptyset$. -/
theorem card_iteratedWreathSet [Fintype X] (S : Set (Equiv.Perm X)) (n : ℕ) :
    Nat.card (iteratedWreathSet X S n) =
      if n = 0 ∧ S = ∅ then 0
      else Nat.card S ^ (∑ k ∈ Finset.range n, Fintype.card X ^ k) := by
  by_cases h : n = 0 ∧ S = ∅
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact card_iteratedWreathSet_of_nonempty
        (Set.ne_empty_iff_nonempty.mp fun h0 ↦ h ⟨rfl, h0⟩) 0
    · exact card_iteratedWreathSet_of_pos S hn

/-- Exact cardinality formula for finite-level iterated wreath subgroups over a finite alphabet $X$:
$|W_{H, n}| = |H|^{\sum_{k=0}^{n-1} |X|^k}$. -/
theorem card_iteratedWreathSubgroup [Fintype X] (H : Subgroup (Equiv.Perm X)) (n : ℕ) :
    Nat.card (iteratedWreathSubgroup X H n) =
      Nat.card H ^ (∑ k ∈ Finset.range n, Fintype.card X ^ k) :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_iteratedWreathSubgroup_iff)).trans
    (card_iteratedWreathSet_of_nonempty ⟨1, H.one_mem⟩ n)

end IteratedWreath

end TruncatedTreeAut

/-! ### 6. Positive and Negative `[Nontrivial]` Witnesses -/

namespace TreeAut

section Witnesses

/-- Subgroup of finitary tree automorphisms acting trivially below some finite level $n$. -/
def finitarySubgroup (X : Type*) : Subgroup (TreeAut X) where
  carrier := {g | ∃ n : ℕ, ∀ v : List X, v.length = n → g.restrict v = 1}
  one_mem' := ⟨0, fun _ _ ↦ one_restrict _⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, fun v hv ↦ ?_⟩
    have htriv : ∀ {g : TreeAut X} {m k : ℕ}, m ≤ k →
        (∀ u : List X, u.length = m → g.restrict u = 1) →
        ∀ u : List X, u.length = k → g.restrict u = 1 := fun {g m k} hmk hm u hu ↦ by
      rw [← List.take_append_drop m u, restrict_append,
        hm _ (by rw [List.length_take, hu, Nat.min_eq_left hmk]), one_restrict]
    rw [restrict_mul, htriv (le_max_left n₁ n₂) hn₁ (g₂ v) (by rw [length_apply, hv]),
      htriv (le_max_right n₁ n₂) hn₂ v hv, one_mul]
  inv_mem' := fun ⟨n, hn⟩ ↦
    ⟨n, fun v hv ↦ by rw [restrict_inv, hn _ (by rw [length_apply, hv]), inv_one]⟩

/-- Every element of `finitarySubgroup X` acts trivially at some depth $n$. -/
@[simp, grind =]
theorem mem_finitarySubgroup_iff {X : Type*} {g : TreeAut X} :
    g ∈ finitarySubgroup X ↔ ∃ n : ℕ, ∀ v : List X, v.length = n → g.restrict v = 1 := Iff.rfl

/-- `finitarySubgroup X` is dense in `TreeAut X`, i.e. its topological closure is `⊤`. -/
theorem topologicalClosure_finitarySubgroup (X : Type*) :
    (finitarySubgroup X).topologicalClosure = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ mem_topologicalClosure_subgroup_iff.mpr fun n ↦
    ⟨TruncatedTreeAut.extendHom n (TreeAut.truncHom n g),
      ⟨n, fun v hv ↦ TruncatedTreeAut.restrict_extendHom_bottom _ ⟨v, hv⟩⟩,
      TreeAut.truncHom_extendHom n _⟩

/-- The binary odometer does not belong to `finitarySubgroup (Fin 2)`. -/
theorem Fin2.odometer_notMem_finitarySubgroup :
    Fin2.odometer ∉ finitarySubgroup (Fin 2) := by
  rintro ⟨n, hn⟩
  have h1 : ∀ m : ℕ, Fin2.odometer.restrict (List.replicate m (1 : Fin 2)) = Fin2.odometer := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, restrict_cons, Fin2.restrictLetter_odometer_one, ih]
  exact Fin2.odometer_ne_one ((h1 n).symm.trans (hn _ List.length_replicate))

/-- On `Fin 2`, `finitarySubgroup (Fin 2)` is a dense proper subgroup and hence is not closed. -/
theorem not_isClosed_finitarySubgroup_fin2 :
    ¬ IsClosed (finitarySubgroup (Fin 2) : Set (TreeAut (Fin 2))) := by
  intro hclosed
  have htop : finitarySubgroup (Fin 2) = ⊤ := SetLike.coe_injective <| by
    rw [← hclosed.closure_eq, ← Subgroup.topologicalClosure_coe,
      topologicalClosure_finitarySubgroup, Subgroup.coe_top]
  exact Fin2.odometer_notMem_finitarySubgroup (htop ▸ Subgroup.mem_top Fin2.odometer)

/-- On `Fin 2`, the profinite topology on `TreeAut (Fin 2)` is non-discrete. -/
theorem not_discreteTopology_fin2 : ¬ DiscreteTopology (TreeAut (Fin 2)) :=
  fun _ ↦ not_isClosed_finitarySubgroup_fin2 (isClosed_discrete _)

/-- Positive witness: `Fin2.odometer` belongs to `iteratedWreathSet (Fin 2) {Equiv.swap 0 1, 1}`. -/
theorem Fin2.odometer_mem_iteratedWreathSet_swap_one :
    Fin2.odometer ∈ iteratedWreathSet (Fin 2) {Equiv.swap 0 1, 1} := fun v ↦ by
  have hsec : ∀ w : List (Fin 2),
      Fin2.odometer.restrict w = Fin2.odometer ∨ Fin2.odometer.restrict w = 1 := by
    intro w; induction w with
    | nil => left; simp
    | cons x w ih =>
      rw [restrict_cons]; fin_cases x
      · right; simp
      · simpa using ih
  rcases hsec v with hv | hv <;> rw [hv] <;> simp

/-- Negative witness: `Fin2.odometer` does not belong to `iteratedWreathSet (Fin 2) {1}`. -/
theorem Fin2.odometer_notMem_iteratedWreathSet_one :
    Fin2.odometer ∉ iteratedWreathSet (Fin 2) {1} := fun h ↦ by
  have h0 : Fin2.odometer.firstLevelPerm = 1 := by simpa using h []
  simpa using congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h0

/-- Positive witness on `Fin 2`: `iteratedWreathSubgroup (Fin 2) ⊤` is regular branch over its
first-level stabilizer. -/
theorem Fin2.isRegularBranchOver_iteratedWreathSubgroup_top :
    IsRegularBranchOver (iteratedWreathSubgroup (Fin 2) ⊤)
      (levelStabilizer (iteratedWreathSubgroup (Fin 2) ⊤) 1) :=
  isRegularBranchOver_iteratedWreathSubgroup_levelStabilizer_one
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩

/-- Negative witness on `Fin 2`: `iteratedWreathSubgroup (Fin 2) ⊥` does not act transitively on
level $1$. -/
theorem Fin2.not_actsTransitivelyOnLevel_iteratedWreathSubgroup_bot :
    ¬ ActsTransitivelyOnLevel (iteratedWreathSubgroup (Fin 2) ⊥) 1 := by
  rw [actsTransitivelyOnLevel_iteratedWreathSubgroup_succ_iff]
  rintro ⟨h⟩
  obtain ⟨⟨σ, hσ⟩, h01⟩ := h (0 : Fin 2) 1
  rw [Subgroup.mem_bot] at hσ; subst hσ; simp at h01

/-- Negative witness on `Fin 2`: `iteratedWreathSubgroup (Fin 2) ⊥` is not a regular branch
group. -/
theorem Fin2.not_isRegularBranch_iteratedWreathSubgroup_bot :
    ¬ IsRegularBranch (iteratedWreathSubgroup (Fin 2) ⊥) :=
  fun ⟨_, hK⟩ ↦ Fin2.not_actsTransitivelyOnLevel_iteratedWreathSubgroup_bot
    (hK.isLevelTransitive 1)

end Witnesses

end TreeAut

namespace TruncatedTreeAut

/-- Negative cardinality boundary witness on `Fin 2`: at depth $0$ with $S = \emptyset$,
$|W_{\emptyset, 0}| = 0 \ne 0^0 = 1$. -/
theorem Fin2.card_iteratedWreathSet_empty_zero :
    Nat.card (iteratedWreathSet (Fin 2) ∅ 0) = 0 := by simp

end TruncatedTreeAut
