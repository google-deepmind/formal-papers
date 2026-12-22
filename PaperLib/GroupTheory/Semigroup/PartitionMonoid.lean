module

public import PaperLib.GroupTheory.Semigroup.RegularStarFriendliness
public import PaperLib.GroupTheory.Semigroup.TransformationGreen

import Mathlib.GroupTheory.Perm.Fin

/-!
# The Partition Monoid $\mathcal{P}_X$, Green's Relations, and Embedding of $\mathcal{T}_X$

Formalizes the partition monoid $\mathcal{P}_X$ (`Semigroup.PartitionDiagram X`) of equivalence
relations on $X \sqcup X$, its diagram-composition monoid and regular $*$-semigroup structure,
functoriality and disjoint unions, partition parameters (`ker`, `coker`, `dom`, `codom`,
`superKer`, `rank`), projections, Green's relations (`GreenRLE`, `GreenR`, `GreenLLE`, `GreenL`,
`GreenH`, `GreenD`) and maximal subgroup isomorphisms `IdempotentPoset.MaximalSubgroup e ≃*
Equiv.Perm (Fin e.val.rank)`, together with the canonical monoid embedding of `(Function.End X)ᵐᵒᵖ`
and `[Nontrivial]` witnesses on `Fin 3`.

## Main declarations

- `Semigroup.PartitionDiagram`, `Semigroup.PartitionDiagram.Rel`,
  `Semigroup.PartitionDiagram.prodGraphSetoid`, `Semigroup.PartitionDiagram.instMonoid`,
  `Semigroup.PartitionDiagram.instRegularStarSemigroup`, `Semigroup.PartitionDiagram.congr`,
  `Semigroup.PartitionDiagram.disjointUnion`.
- `Semigroup.PartitionDiagram.ker`, `Semigroup.PartitionDiagram.coker`,
  `Semigroup.PartitionDiagram.superKer`, `Semigroup.PartitionDiagram.dom`,
  `Semigroup.PartitionDiagram.codom`, `Semigroup.PartitionDiagram.rank`,
  `Semigroup.PartitionDiagram.mem_projections_iff`.
- `Semigroup.PartitionDiagram.greenRLE_iff`, `Semigroup.PartitionDiagram.greenR_iff`,
  `Semigroup.PartitionDiagram.greenLLE_iff`, `Semigroup.PartitionDiagram.greenL_iff`,
  `Semigroup.PartitionDiagram.greenH_iff`, `Semigroup.PartitionDiagram.greenD_iff`,
  `Semigroup.PartitionDiagram.maximalSubgroupMulEquivPerm`.
- `Semigroup.PartitionDiagram.ofFun`, `Semigroup.PartitionDiagram.ofFunHom`,
  `Semigroup.PartitionDiagram.ofFun_injective`, `Semigroup.PartitionDiagram.mem_range_ofFun_iff`,
  `Semigroup.PartitionDiagram.ofFun_mem_idempotents_iff`,
  `Semigroup.PartitionDiagram.ofFun_greenR_iff`, `Semigroup.PartitionDiagram.ofFun_greenL_iff`,
  `Semigroup.PartitionDiagram.ofFun_greenD_iff`, `Semigroup.endOp_greenD_iff`,
  `Semigroup.PartitionDiagram.ofFunMaximalSubgroupMulEquivPerm`.
- `Semigroup.PartitionDiagram.nontrivial_fin3`, `Semigroup.PartitionDiagram.exists_not_comm_fin3`,
  `Semigroup.PartitionDiagram.exists_greenR_not_greenL_fin3`,
  `Semigroup.PartitionDiagram.exists_greenL_not_greenR_fin3`,
  `Semigroup.PartitionDiagram.exists_greenD_not_greenR_not_greenL_fin3`,
  `Semigroup.PartitionDiagram.exists_greenRLE_sharpness_fin3`,
  `Semigroup.PartitionDiagram.exists_rank_two_idempotent_not_mem_projections_fin3`.
-/

@[expose] public section

universe u v

namespace Semigroup

/-! ### 1. Partition Diagrams, Product Graph Multiplication, and Regular $*$-Structure -/

/-- A partition diagram on `X`, modeled as an equivalence relation on `X ⊕ X` whose blocks
represent connected components on upper vertices `Sum.inl x` and lower vertices `Sum.inr y`. -/
@[ext]
structure PartitionDiagram (X : Type u) where
  /-- The underlying equivalence relation on `X ⊕ X`. -/
  toSetoid : Setoid (X ⊕ X)

namespace PartitionDiagram

section Basic

variable {X : Type u}

/-- The extractor `PartitionDiagram.toSetoid` is injective. -/
theorem toSetoid_injective : Function.Injective (toSetoid (X := X)) :=
  fun _ _ h ↦ PartitionDiagram.ext h

/-- The underlying binary equivalence relation of a partition diagram `a : PartitionDiagram X`. -/
def Rel (a : PartitionDiagram X) (u v : X ⊕ X) : Prop := a.toSetoid.r u v
lemma rel_def (a : PartitionDiagram X) (u v : X ⊕ X) : a.Rel u v = a.toSetoid.r u v := rfl
@[refl] theorem rel_refl (a : PartitionDiagram X) (u : X ⊕ X) : a.Rel u u := a.toSetoid.refl' u
@[symm] theorem rel_symm {a : PartitionDiagram X} {u v : X ⊕ X} (h : a.Rel u v) : a.Rel v u :=
  a.toSetoid.symm' h
theorem rel_trans {a : PartitionDiagram X} {u v w : X ⊕ X} (h₁ : a.Rel u v) (h₂ : a.Rel v w) :
    a.Rel u w := a.toSetoid.trans' h₁ h₂

/-- Relational extensionality for `PartitionDiagram X`. -/
theorem ext_rel_iff {a b : PartitionDiagram X} : a = b ↔ ∀ u v, a.Rel u v ↔ b.Rel u v :=
  ⟨fun h _ _ ↦ h ▸ Iff.rfl, fun h ↦ PartitionDiagram.ext (Setoid.ext h)⟩

instance instFinite [Finite X] : Finite (PartitionDiagram X) :=
  Finite.of_injective (fun a ↦ fun p : (X ⊕ X) × (X ⊕ X) ↦ a.Rel p.1 p.2) fun _ _ h ↦
    ext_rel_iff.mpr fun u v ↦ propext_iff.mp (congrFun h (u, v))

noncomputable instance instFintype [Fintype X] : Fintype (PartitionDiagram X) := Fintype.ofFinite _
noncomputable instance instDecidableEq : DecidableEq (PartitionDiagram X) := Classical.decEq _

instance instOne : One (PartitionDiagram X) where one := ⟨Setoid.ker (Sum.elim id id)⟩

@[simp, grind =] theorem one_rel_iff {u v : X ⊕ X} :
    (1 : PartitionDiagram X).Rel u v ↔ Sum.elim id id u = Sum.elim id id v := Iff.rfl

instance instStar : Star (PartitionDiagram X) where star a := ⟨a.toSetoid.comap Sum.swap⟩

@[simp, grind =] theorem star_rel_iff {a : PartitionDiagram X} {u v : X ⊕ X} :
    (star a).Rel u v ↔ a.Rel u.swap v.swap := Iff.rfl

/-- The three-layer product graph equivalence relation $\Gamma(a, b)$ on `Fin 3 × X`. -/
def prodGraphSetoid (a b : PartitionDiagram X) : Setoid (Fin 3 × X) :=
  a.toSetoid.map (Sum.elim (0, ·) (1, ·)) ⊔ b.toSetoid.map (Sum.elim (1, ·) (2, ·))

lemma prodGraphSetoid_def (a b : PartitionDiagram X) : prodGraphSetoid a b =
    a.toSetoid.map (Sum.elim (0, ·) (1, ·)) ⊔ b.toSetoid.map (Sum.elim (1, ·) (2, ·)) := rfl

lemma le_prodUpper (a b : PartitionDiagram X) :
    a.toSetoid ≤ (prodGraphSetoid a b).comap (Sum.elim (0, ·) (1, ·)) :=
  (Setoid.gc_map_comap (f := Sum.elim (0, ·) (1, ·))).le_iff_le.mp le_sup_left

lemma le_prodLower (a b : PartitionDiagram X) :
    b.toSetoid ≤ (prodGraphSetoid a b).comap (Sum.elim (1, ·) (2, ·)) :=
  (Setoid.gc_map_comap (f := Sum.elim (1, ·) (2, ·))).le_iff_le.mp le_sup_right

instance instMul : Mul (PartitionDiagram X) where
  mul a b := ⟨(prodGraphSetoid a b).comap (Sum.elim (0, ·) (2, ·))⟩

theorem mul_rel_iff {a b : PartitionDiagram X} {u v : X ⊕ X} :
    (a * b).Rel u v ↔
      prodGraphSetoid a b (Sum.elim (0, ·) (2, ·) u) (Sum.elim (0, ·) (2, ·) v) := Iff.rfl

private def j01 : X ⊕ X → Fin 4 × X := Sum.elim (0, ·) (1, ·)
private def j12 : X ⊕ X → Fin 4 × X := Sum.elim (1, ·) (2, ·)
private def j23 : X ⊕ X → Fin 4 × X := Sum.elim (2, ·) (3, ·)
private def j03 : X ⊕ X → Fin 4 × X := Sum.elim (0, ·) (3, ·)
private def k012 : Fin 3 × X → Fin 4 × X := fun p ↦ (⟨p.1.val, by omega⟩, p.2)
private def k023 : Fin 3 × X → Fin 4 × X := fun p ↦
  match p.1 with | 0 => (0, p.2) | 1 => (2, p.2) | 2 => (3, p.2)
private def graph4 (a b c : PartitionDiagram X) : Setoid (Fin 4 × X) :=
  a.toSetoid.map j01 ⊔ b.toSetoid.map j12 ⊔ c.toSetoid.map j23

private lemma prod_map_k012 (a b : PartitionDiagram X) :
    (prodGraphSetoid a b).map k012 = a.toSetoid.map j01 ⊔ b.toSetoid.map j12 := by
  rw [prodGraphSetoid_def, Setoid.gc_map_comap.l_sup, Setoid.map_map, Setoid.map_map]
  have h1 : k012 ∘ Sum.elim (0, ·) (1, ·) = (j01 : X ⊕ X → Fin 4 × X) := by ext (x | x) <;> rfl
  have h2 : k012 ∘ Sum.elim (1, ·) (2, ·) = (j12 : X ⊕ X → Fin 4 × X) := by ext (x | x) <;> rfl
  rw [h1, h2]

private lemma mul_assoc_left_rel_iff (a b c : PartitionDiagram X) (u v : X ⊕ X) :
    ((a * b) * c).Rel u v ↔ graph4 a b c (j03 u) (j03 v) := by
  classical
  let Q := prodGraphSetoid a b; let P := prodGraphSetoid (a * b) c
  constructor
  · intro huv
    have hle : P.map k023 ≤ graph4 a b c := by
      rw [Setoid.gc_map_comap.le_iff_le]; dsimp only [P]; rw [prodGraphSetoid_def]
      refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le] <;> intro w₁ w₂ hw
      · have hk : ∀ w : X ⊕ X, k023 (Sum.elim (0, ·) (1, ·) w) = k012 (Sum.elim (0, ·) (2, ·) w) :=
          by rintro (x | x) <;> rfl
        change graph4 a b c (k023 _) (k023 _); rw [hk w₁, hk w₂]
        exact (by rw [prod_map_k012]; exact le_sup_left : Q.map k012 ≤ graph4 a b c)
          (Relation.EqvGen.rel _ _ ⟨_, _, hw, rfl, rfl⟩)
      · have hk : ∀ w : X ⊕ X, k023 (Sum.elim (1, ·) (2, ·) w) = j23 w := by
          rintro (x | x) <;> rfl
        change graph4 a b c (k023 _) (k023 _); rw [hk w₁, hk w₂]
        exact (le_sup_right : c.toSetoid.map j23 ≤ graph4 a b c)
          (Relation.EqvGen.rel _ _ ⟨w₁, w₂, hw, rfl, rfl⟩)
    have hj : ∀ w : X ⊕ X, k023 (Sum.elim (0, ·) (2, ·) w) = j03 w := by rintro (x | x) <;> rfl
    rw [← hj u, ← hj v]; exact hle (Relation.EqvGen.rel _ _ ⟨_, _, huv, rfl, rfl⟩)
  · intro huv
    let φ : Fin 4 × X → Quotient P ⊕ Quotient Q := fun p ↦ match p.1 with
      | 0 => Sum.inl ⟦(0, p.2)⟧ | 2 => Sum.inl ⟦(1, p.2)⟧ | 3 => Sum.inl ⟦(2, p.2)⟧
      | 1 => if h : ∃ w : X ⊕ X, Q (1, p.2) (Sum.elim (0, ·) (2, ·) w) then
          Sum.inl ⟦Sum.elim (0, ·) (1, ·) (Classical.choose h)⟧ else Sum.inr ⟦(1, p.2)⟧
    have hQ : Q.map k012 ≤ Setoid.ker φ := by
      rw [Setoid.gc_map_comap.le_iff_le]; intro r₁ r₂ hr; change φ (k012 r₁) = φ (k012 r₂)
      have hval : ∀ r : Fin 3 × X, (∃ w : X ⊕ X, Q r (Sum.elim (0, ·) (2, ·) w)) →
          ∃ w : X ⊕ X, Q r (Sum.elim (0, ·) (2, ·) w) ∧
            φ (k012 r) = Sum.inl ⟦Sum.elim (0, ·) (1, ·) w⟧ := by
        rintro ⟨i, x⟩ hw; fin_cases i
        · exact ⟨Sum.inl x, Q.refl' _, rfl⟩
        · dsimp only [k012] at *; change ∃ w, Q (1, x) _ at hw
          refine ⟨Classical.choose hw, Classical.choose_spec hw, ?_⟩
          change (if h : ∃ w, Q (1, x) _ then _ else _) = _; simp only [hw, ↓reduceDIte]
        · exact ⟨Sum.inr x, Q.refl' _, rfl⟩
      by_cases hw₁ : ∃ w : X ⊕ X, Q r₁ (Sum.elim (0, ·) (2, ·) w)
      · obtain ⟨w₁, hw₁_rel, hφ₁⟩ := hval r₁ hw₁
        obtain ⟨w₂, hw₂_rel, hφ₂⟩ := hval r₂ ⟨w₁, Q.trans' (Q.symm' hr) hw₁_rel⟩
        rw [hφ₁, hφ₂]; exact congrArg Sum.inl (Quotient.sound ((le_prodUpper (a * b) c)
          (Q.trans' (Q.symm' hw₁_rel) (Q.trans' hr hw₂_rel))))
      · have hw₂ : ¬ ∃ w : X ⊕ X, Q r₂ (Sum.elim (0, ·) (2, ·) w) :=
          fun ⟨w, hw⟩ ↦ hw₁ ⟨w, Q.trans' hr hw⟩
        have hnr : ∀ r : Fin 3 × X, (¬ ∃ w : X ⊕ X, Q r (Sum.elim (0, ·) (2, ·) w)) →
            φ (k012 r) = Sum.inr ⟦r⟧ := by
          rintro ⟨i, x⟩ hn; fin_cases i
          · exact False.elim (hn ⟨Sum.inl x, Q.refl' _⟩)
          · dsimp only [k012] at *; change ¬ ∃ w, Q (1, x) _ at hn
            change (if h : ∃ w, Q (1, x) _ then _ else _) = _; simp only [hn, ↓reduceDIte]; rfl
          · exact False.elim (hn ⟨Sum.inr x, Q.refl' _⟩)
        rw [hnr r₁ hw₁, hnr r₂ hw₂]; exact congrArg Sum.inr (Quotient.sound hr)
    have hc : c.toSetoid.map j23 ≤ Setoid.ker φ := by
      rw [Setoid.gc_map_comap.le_iff_le]; intro w₁ w₂ hw
      have hj : ∀ w : X ⊕ X, φ (j23 w) = Sum.inl ⟦Sum.elim (1, ·) (2, ·) w⟧ := by
        rintro (x | x) <;> rfl
      change φ (j23 w₁) = φ (j23 w₂); rw [hj w₁, hj w₂]
      exact congrArg Sum.inl (Quotient.sound ((le_prodLower (a * b) c) hw))
    have hle : graph4 a b c ≤ Setoid.ker φ := by rw [graph4, ← prod_map_k012]; exact sup_le hQ hc
    have hj03 : ∀ w : X ⊕ X, φ (j03 w) = Sum.inl ⟦Sum.elim (0, ·) (2, ·) w⟧ := by
      rintro (x | x) <;> rfl
    have hker := hle huv; rw [Setoid.ker_def, hj03 u, hj03 v] at hker
    rw [mul_rel_iff]; exact Quotient.exact (Sum.inl.inj hker)

/-- Reverse horizontal symmetry for `star` on products. -/
theorem star_mul_eq (a b : PartitionDiagram X) : star (a * b) = star b * star a := by
  let rev : Fin 3 × X → Fin 3 × X := fun p ↦ (⟨2 - p.1.val, by omega⟩, p.2)
  have h01 : ∀ w : X ⊕ X, rev (Sum.elim (0, ·) (1, ·) w) = Sum.elim (1, ·) (2, ·) w.swap := by
    rintro (x | x) <;> rfl
  have h12 : ∀ w : X ⊕ X, rev (Sum.elim (1, ·) (2, ·) w) = Sum.elim (0, ·) (1, ·) w.swap := by
    rintro (x | x) <;> rfl
  have hle_rev : ∀ c d : PartitionDiagram X,
      prodGraphSetoid (star d) (star c) ≤ (prodGraphSetoid c d).comap rev := fun c d ↦ by
    rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · intro u v h; change (prodGraphSetoid c d) (rev _) (rev _); rw [h01 u, h01 v]
      exact (le_prodLower c d) h
    · intro u v h; change (prodGraphSetoid c d) (rev _) (rev _); rw [h12 u, h12 v]
      exact (le_prodUpper c d) h
  have h1 := hle_rev a b
  have h2 : prodGraphSetoid a b ≤ (prodGraphSetoid (star b) (star a)).comap rev := by
    have h := hle_rev (star b) (star a)
    have hs : ∀ c : PartitionDiagram X, star (star c) = c :=
      fun c ↦ ext_rel_iff.mpr fun u v ↦ by simp only [star_rel_iff, Sum.swap_swap]
    rwa [hs b, hs a] at h
  apply ext_rel_iff.mpr; intro u v
  have hswap : ∀ w : X ⊕ X, rev (Sum.elim (0, ·) (2, ·) w) = Sum.elim (0, ·) (2, ·) w.swap := by
    rintro (x | x) <;> rfl
  refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · have h' := h2 huv; change (prodGraphSetoid (star b) (star a)) (rev _) (rev _) at h'
    rwa [hswap u.swap, hswap v.swap, Sum.swap_swap, Sum.swap_swap] at h'
  · have h' := h1 huv; change (prodGraphSetoid a b) (rev _) (rev _) at h'
    rwa [hswap u, hswap v] at h'

private def rev4 (p : Fin 4 × X) : Fin 4 × X := (⟨3 - p.1.val, by omega⟩, p.2)

private lemma graph4_rev_le (a b c : PartitionDiagram X) :
    graph4 (star c) (star b) (star a) ≤ (graph4 a b c).comap (rev4 (X := X)) := by
  rw [graph4]; refine sup_le (sup_le ?_ ?_) ?_ <;>
    rw [Setoid.gc_map_comap.le_iff_le, ← Setoid.comap_comp] <;> intro u v h
  · exact (le_sup_right : c.toSetoid.map j23 ≤ graph4 a b c)
      (Relation.EqvGen.rel _ _ ⟨u.swap, v.swap, h, by cases u <;> rfl, by cases v <;> rfl⟩)
  · exact (le_trans le_sup_right le_sup_left : b.toSetoid.map j12 ≤ graph4 a b c)
      (Relation.EqvGen.rel _ _ ⟨u.swap, v.swap, h, by cases u <;> rfl, by cases v <;> rfl⟩)
  · exact (le_trans le_sup_left le_sup_left : a.toSetoid.map j01 ≤ graph4 a b c)
      (Relation.EqvGen.rel _ _ ⟨u.swap, v.swap, h, by cases u <;> rfl, by cases v <;> rfl⟩)

/-- Associativity of partition diagram multiplication. -/
theorem mul_assoc_eq (a b c : PartitionDiagram X) : (a * b) * c = a * (b * c) := by
  have hstar_invol : ∀ d : PartitionDiagram X, star (star d) = d :=
    fun d ↦ ext_rel_iff.mpr fun u v ↦ by simp only [star_rel_iff, Sum.swap_swap]
  have hright : a * (b * c) = star ((star c * star b) * star a) := by
    rw [star_mul_eq, star_mul_eq, hstar_invol, hstar_invol, hstar_invol]
  apply ext_rel_iff.mpr; intro u v
  rw [mul_assoc_left_rel_iff, hright, star_rel_iff, mul_assoc_left_rel_iff]
  have hj : ∀ w : X ⊕ X, rev4 (j03 w.swap) = j03 w := by rintro (x | x) <;> rfl
  have hj' : ∀ w : X ⊕ X, rev4 (j03 w) = j03 w.swap := by rintro (x | x) <;> rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h'' : graph4 (star (star a)) (star (star b)) (star (star c)) (j03 u) (j03 v) := by
      rw [hstar_invol a, hstar_invol b, hstar_invol c]; exact h
    have h' := graph4_rev_le (star c) (star b) (star a) h''
    change graph4 (star c) (star b) (star a) (rev4 (j03 u)) (rev4 (j03 v)) at h'
    rwa [hj' u, hj' v] at h'
  · have h' := graph4_rev_le a b c h
    change graph4 a b c (rev4 (j03 u.swap)) (rev4 (j03 v.swap)) at h'; rwa [hj u, hj v] at h'

/-- Left identity law `1 * a = a` in `PartitionDiagram X`. -/
theorem one_mul_eq (a : PartitionDiagram X) : 1 * a = a := by
  let collapse : Fin 3 × X → X ⊕ X := fun p ↦
    match p.1 with | 0 => Sum.inl p.2 | 1 => Sum.inl p.2 | 2 => Sum.inr p.2
  have hle : prodGraphSetoid 1 a ≤ a.toSetoid.comap collapse := by
    rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (x | x) (y | y) h <;> exact (show x = y from h) ▸ a.rel_refl _
    · rintro (x | x) (y | y) h <;> exact h
  apply ext_rel_iff.mpr; intro u v; refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · have h02 : ∀ w : X ⊕ X, collapse (Sum.elim (0, ·) (2, ·) w) = w := by rintro (x | x) <;> rfl
    have h' := hle huv; change a.Rel (collapse _) (collapse _) at h'; rwa [h02 u, h02 v] at h'
  · have hconn : ∀ w : X ⊕ X,
        (prodGraphSetoid 1 a) (Sum.elim (0, ·) (2, ·) w) (Sum.elim (1, ·) (2, ·) w) := by
      rintro (x | x)
      · exact (le_prodUpper 1 a)
          (show (1 : PartitionDiagram X).Rel (Sum.inl x) (Sum.inr x) from rfl)
      · exact (prodGraphSetoid 1 a).refl' _
    exact (prodGraphSetoid 1 a).trans' (hconn u)
      ((prodGraphSetoid 1 a).trans' ((le_prodLower 1 a) huv)
        ((prodGraphSetoid 1 a).symm' (hconn v)))

/-- Right identity law `a * 1 = a` in `PartitionDiagram X`. -/
theorem mul_one_eq (a : PartitionDiagram X) : a * 1 = a := by
  have hstar_invol : ∀ d : PartitionDiagram X, star (star d) = d :=
    fun d ↦ ext_rel_iff.mpr fun u v ↦ by simp only [star_rel_iff, Sum.swap_swap]
  have h1 : star (1 : PartitionDiagram X) = 1 :=
    ext_rel_iff.mpr fun u v ↦ by rcases u with x | x <;> rcases v with y | y <;> simp
  calc a * 1 = star (star a) * star (1 : PartitionDiagram X) := by rw [hstar_invol, h1]
    _ = star (1 * star a) := (star_mul_eq 1 (star a)).symm
    _ = a := by rw [one_mul_eq, hstar_invol]

/-- Regular $*$-semigroup identity `a * star a * a = a` in `PartitionDiagram X`. -/
theorem mul_star_mul_self_eq (a : PartitionDiagram X) : a * star a * a = a := by
  let fold4 : Fin 4 × X → X ⊕ X := fun p ↦
    match p.1 with | 0 => Sum.inl p.2 | 1 => Sum.inr p.2 | 2 => Sum.inl p.2 | 3 => Sum.inr p.2
  have hle : graph4 a (star a) a ≤ a.toSetoid.comap fold4 := by
    rw [graph4]; refine sup_le (sup_le ?_ ?_) ?_ <;>
      · rw [Setoid.gc_map_comap.le_iff_le]; rintro (x | x) (y | y) h <;> exact h
  have h01 : a.toSetoid.map j01 ≤ graph4 a (star a) a := le_trans le_sup_left le_sup_left
  have h12 : (star a).toSetoid.map j12 ≤ graph4 a (star a) a := le_trans le_sup_right le_sup_left
  have h23 : a.toSetoid.map j23 ≤ graph4 a (star a) a := le_sup_right
  apply ext_rel_iff.mpr; intro u v; rw [mul_assoc_left_rel_iff]; refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · have hj : ∀ w : X ⊕ X, fold4 (j03 w) = w := by rintro (x | x) <;> rfl
    have h' := hle huv; change a.Rel (fold4 (j03 u)) (fold4 (j03 v)) at h'; rwa [hj u, hj v] at h'
  · have h03 : ∀ x y, a.Rel (Sum.inl x) (Sum.inr y) → graph4 a (star a) a (0, x) (3, y) :=
      fun x y h ↦ (graph4 a (star a) a).trans'
        (h01 (Relation.EqvGen.rel _ _ ⟨Sum.inl x, Sum.inr y, h, rfl, rfl⟩))
        ((graph4 a (star a) a).trans'
          (h12 (Relation.EqvGen.rel _ _ ⟨Sum.inl y, Sum.inr x, a.rel_symm h, rfl, rfl⟩))
          (h23 (Relation.EqvGen.rel _ _ ⟨Sum.inl x, Sum.inr y, h, rfl, rfl⟩)))
    rcases u with x | x <;> rcases v with y | y
    · exact h01 (Relation.EqvGen.rel _ _ ⟨Sum.inl x, Sum.inl y, huv, rfl, rfl⟩)
    · exact h03 x y huv
    · exact (graph4 a (star a) a).symm' (h03 y x (a.rel_symm huv))
    · exact h23 (Relation.EqvGen.rel _ _ ⟨Sum.inr x, Sum.inr y, huv, rfl, rfl⟩)

instance instMonoid : Monoid (PartitionDiagram X) where
  mul_assoc := mul_assoc_eq; one_mul := one_mul_eq; mul_one := mul_one_eq

instance instStarMul : StarMul (PartitionDiagram X) where
  star_involutive a := ext_rel_iff.mpr fun u v ↦ by simp only [star_rel_iff, Sum.swap_swap]
  star_mul := star_mul_eq

instance instRegularStarSemigroup : RegularStarSemigroup (PartitionDiagram X) where
  mul_star_mul_self := mul_star_mul_self_eq

end Basic

section Functoriality

/-- Isomorphism `PartitionDiagram X ≃* PartitionDiagram Y` induced by `e : X ≃ Y`. -/
def congr {X : Type u} {Y : Type v} (e : X ≃ Y) : PartitionDiagram X ≃* PartitionDiagram Y where
  toFun a := ⟨a.toSetoid.comap (Equiv.sumCongr e.symm e.symm)⟩
  invFun b := ⟨b.toSetoid.comap (Equiv.sumCongr e e)⟩
  left_inv a := ext_rel_iff.mpr fun u v ↦ by
    have hid : ∀ w : X ⊕ X, (Equiv.sumCongr e.symm e.symm) ((Equiv.sumCongr e e) w) = w := by
      rintro (x | x) <;> simp
    change a.Rel ((Equiv.sumCongr e.symm e.symm) ((Equiv.sumCongr e e) u)) _ ↔ _; rw [hid u, hid v]
  right_inv b := ext_rel_iff.mpr fun u v ↦ by
    have hid : ∀ w : Y ⊕ Y, (Equiv.sumCongr e e) ((Equiv.sumCongr e.symm e.symm) w) = w := by
      rintro (y | y) <;> simp
    change b.Rel ((Equiv.sumCongr e e) ((Equiv.sumCongr e.symm e.symm) u)) _ ↔ _; rw [hid u, hid v]
  map_mul' a b := by
    let e3 : Fin 3 × X ≃ Fin 3 × Y := Equiv.prodCongr (Equiv.refl (Fin 3)) e
    let a' : PartitionDiagram Y := ⟨a.toSetoid.comap (Equiv.sumCongr e.symm e.symm)⟩
    let b' : PartitionDiagram Y := ⟨b.toSetoid.comap (Equiv.sumCongr e.symm e.symm)⟩
    have hmap : prodGraphSetoid a' b' = (prodGraphSetoid a b).comap e3.symm := by
      refine le_antisymm ?_ ?_
      · rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
        · rintro (y | y) (y' | y') h <;> exact (le_prodUpper a b) h
        · rintro (y | y) (y' | y') h <;> exact (le_prodLower a b) h
      · rw [← Setoid.map_equiv_eq_comap_symm, Setoid.gc_map_comap.le_iff_le, prodGraphSetoid_def]
        have he01 : ∀ w : X ⊕ X, e3 (Sum.elim (0, ·) (1, ·) w) =
            Sum.elim (0, ·) (1, ·) (Equiv.sumCongr e e w) := by rintro (x | x) <;> rfl
        have he12 : ∀ w : X ⊕ X, e3 (Sum.elim (1, ·) (2, ·) w) =
            Sum.elim (1, ·) (2, ·) (Equiv.sumCongr e e w) := by rintro (x | x) <;> rfl
        refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le] <;> intro u v h
        · change (prodGraphSetoid a' b') (e3 (Sum.elim (0, ·) (1, ·) u))
            (e3 (Sum.elim (0, ·) (1, ·) v)); rw [he01 u, he01 v]
          exact (le_prodUpper a' b') (show a'.Rel (Equiv.sumCongr e e u) (Equiv.sumCongr e e v) from
            by change a.Rel ((Equiv.sumCongr e.symm e.symm) (Equiv.sumCongr e e u)) _
               rw [rel_def]; simpa only [Equiv.sumCongr_apply, Sum.map_map, Equiv.symm_comp_self,
                 Sum.map_id_id, id_eq] using h)
        · change (prodGraphSetoid a' b') (e3 (Sum.elim (1, ·) (2, ·) u))
            (e3 (Sum.elim (1, ·) (2, ·) v)); rw [he12 u, he12 v]
          exact (le_prodLower a' b') (show b'.Rel (Equiv.sumCongr e e u) (Equiv.sumCongr e e v) from
            by change b.Rel ((Equiv.sumCongr e.symm e.symm) (Equiv.sumCongr e e u)) _
               rw [rel_def]; simpa only [Equiv.sumCongr_apply, Sum.map_map, Equiv.symm_comp_self,
                 Sum.map_id_id, id_eq] using h)
    apply ext_rel_iff.mpr; intro u v
    have h02 : ∀ w : Y ⊕ Y, e3.symm (Sum.elim (0, ·) (2, ·) w) =
        Sum.elim (0, ·) (2, ·) (Equiv.sumCongr e.symm e.symm w) := by rintro (y | y) <;> rfl
    change (prodGraphSetoid a b) (Sum.elim (0, ·) (2, ·) (Equiv.sumCongr e.symm e.symm u)) _ ↔
      (prodGraphSetoid a' b') _ _
    rw [hmap]; simp only [Setoid.comap_rel, h02]

@[simp, grind =] theorem congr_rel_iff {X : Type u} {Y : Type v} (e : X ≃ Y)
    (a : PartitionDiagram X) (u v : Y ⊕ Y) :
    (congr e a).Rel u v ↔
      a.Rel (Equiv.sumCongr e.symm e.symm u) (Equiv.sumCongr e.symm e.symm v) := Iff.rfl

@[simp] theorem congr_star {X : Type u} {Y : Type v} (e : X ≃ Y) (a : PartitionDiagram X) :
    congr e (star a) = star (congr e a) := by ext (y | y) (y' | y') <;> rfl

/-- Reindexing equivalence `(X ⊕ Y) ⊕ (X ⊕ Y) ≃ (X ⊕ X) ⊕ (Y ⊕ Y)`. -/
def sumSwapMid (X : Type u) (Y : Type v) : (X ⊕ Y) ⊕ (X ⊕ Y) ≃ (X ⊕ X) ⊕ (Y ⊕ Y) where
  toFun
    | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x) | Sum.inl (Sum.inr y) => Sum.inr (Sum.inl y)
    | Sum.inr (Sum.inl x) => Sum.inl (Sum.inr x) | Sum.inr (Sum.inr y) => Sum.inr (Sum.inr y)
  invFun
    | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x) | Sum.inl (Sum.inr x) => Sum.inr (Sum.inl x)
    | Sum.inr (Sum.inl y) => Sum.inl (Sum.inr y) | Sum.inr (Sum.inr y) => Sum.inr (Sum.inr y)
  left_inv := by rintro ((x | y) | (x | y)) <;> rfl
  right_inv := by rintro ((x | x) | (y | y)) <;> rfl

/-- Disjoint union of two partition diagrams on `X ⊕ Y`. -/
def disjointUnion {X : Type u} {Y : Type v} (a : PartitionDiagram X)
    (b : PartitionDiagram Y) : PartitionDiagram (X ⊕ Y) :=
  ⟨(a.toSetoid.map Sum.inl ⊔ b.toSetoid.map Sum.inr).comap (sumSwapMid X Y)⟩

private lemma sumSetoid_rel_iff {α : Type u} {β : Type v} (r : Setoid α) (s : Setoid β) :
    (r.map Sum.inl ⊔ s.map Sum.inr) =
      { r := fun u v ↦ match u, v with
          | Sum.inl x, Sum.inl x' => r x x' | Sum.inr y, Sum.inr y' => s y y' | _, _ => False
        iseqv :=
          { refl := fun | Sum.inl x => r.refl' x | Sum.inr y => s.refl' y
            symm := fun {u v} h ↦ by rcases u with x | y <;> rcases v with x' | y' <;>
              first | exact False.elim h | exact r.symm' h | exact s.symm' h
            trans := fun {u v w} h1 h2 ↦ by
              rcases u with x | y <;> rcases v with x' | y' <;> rcases w with x'' | y'' <;>
                first | exact False.elim h1 | exact False.elim h2 |
                  exact r.trans' h1 h2 | exact s.trans' h1 h2 } } := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [Setoid.gc_map_comap.le_iff_le]; exact fun _ _ h ↦ h
  · rw [Setoid.gc_map_comap.le_iff_le]; exact fun _ _ h ↦ h
  · rintro (x | y) (x' | y') h
    · exact (le_sup_left : r.map Sum.inl ≤ _) (Relation.EqvGen.rel _ _ ⟨x, x', h, rfl, rfl⟩)
    · exact False.elim h
    · exact False.elim h
    · exact (le_sup_right : s.map Sum.inr ≤ _) (Relation.EqvGen.rel _ _ ⟨y, y', h, rfl, rfl⟩)

private lemma disjointUnion_rel_eq {X : Type u} {Y : Type v} (a : PartitionDiagram X)
    (b : PartitionDiagram Y) (u v : (X ⊕ Y) ⊕ (X ⊕ Y)) :
    (disjointUnion a b).Rel u v ↔
      match sumSwapMid X Y u, sumSwapMid X Y v with
      | Sum.inl x, Sum.inl x' => a.Rel x x'
      | Sum.inr y, Sum.inr y' => b.Rel y y' | _, _ => False := by
  change (a.toSetoid.map Sum.inl ⊔ b.toSetoid.map Sum.inr) (sumSwapMid X Y u)
    (sumSwapMid X Y v) ↔ _
  rw [sumSetoid_rel_iff]; cases sumSwapMid X Y u <;> cases sumSwapMid X Y v <;> rfl

@[simp] theorem disjointUnion_rel_inl {X : Type u} {Y : Type v} (a : PartitionDiagram X)
    (b : PartitionDiagram Y) (u v : X ⊕ X) :
    (disjointUnion a b).Rel (Sum.map Sum.inl Sum.inl u)
      (Sum.map Sum.inl Sum.inl v) ↔ a.Rel u v := by
  rw [disjointUnion_rel_eq]; rcases u with x | x <;> rcases v with x' | x' <;> rfl

@[simp] theorem disjointUnion_rel_inr {X : Type u} {Y : Type v} (a : PartitionDiagram X)
    (b : PartitionDiagram Y) (u v : Y ⊕ Y) :
    (disjointUnion a b).Rel (Sum.map Sum.inr Sum.inr u)
      (Sum.map Sum.inr Sum.inr v) ↔ b.Rel u v := by
  rw [disjointUnion_rel_eq]; rcases u with y | y <;> rcases v with y' | y' <;> rfl

@[simp] theorem disjointUnion_one (X : Type u) (Y : Type v) :
    disjointUnion (1 : PartitionDiagram X) (1 : PartitionDiagram Y) = 1 := by
  apply ext_rel_iff.mpr; rintro ((x | y) | (x | y)) ((x' | y') | (x' | y')) <;>
    rw [disjointUnion_rel_eq, one_rel_iff] <;> simp [sumSwapMid]

@[simp] theorem disjointUnion_star {X : Type u} {Y : Type v} (a : PartitionDiagram X)
    (b : PartitionDiagram Y) : disjointUnion (star a) (star b) = star (disjointUnion a b) := by
  apply ext_rel_iff.mpr; rintro ((x | y) | (x | y)) ((x' | y') | (x' | y')) <;>
    simp only [star_rel_iff, disjointUnion_rel_eq] <;> rfl

/-- Disjoint union is multiplicative. -/
theorem disjointUnion_mul {X : Type u} {Y : Type v} (a₁ a₂ : PartitionDiagram X)
    (b₁ b₂ : PartitionDiagram Y) :
    disjointUnion (a₁ * a₂) (b₁ * b₂) = disjointUnion a₁ b₁ * disjointUnion a₂ b₂ := by
  let d : (Fin 3 × X) ⊕ (Fin 3 × Y) ≃ Fin 3 × (X ⊕ Y) := (Equiv.prodSumDistrib _ _ _).symm
  let pX := prodGraphSetoid a₁ a₂; let pY := prodGraphSetoid b₁ b₂
  have hprod : prodGraphSetoid (disjointUnion a₁ b₁) (disjointUnion a₂ b₂) =
      (pX.map Sum.inl ⊔ pY.map Sum.inr).comap d.symm := by
    refine le_antisymm ?_ ?_
    · rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
      · rintro (u | u) (v | v) h <;> rcases u with x | y <;> rcases v with x' | y' <;>
          (rw [← rel_def, disjointUnion_rel_eq] at h; dsimp only [sumSwapMid] at h) <;> first
        | exact False.elim h
        | exact (le_sup_left : pX.map Sum.inl ≤ _)
            (Relation.EqvGen.rel _ _ ⟨_, _, (le_prodUpper a₁ a₂) h, rfl, rfl⟩)
        | exact (le_sup_right : pY.map Sum.inr ≤ _)
            (Relation.EqvGen.rel _ _ ⟨_, _, (le_prodUpper b₁ b₂) h, rfl, rfl⟩)
      · rintro (u | u) (v | v) h <;> rcases u with x | y <;> rcases v with x' | y' <;>
          (rw [← rel_def, disjointUnion_rel_eq] at h; dsimp only [sumSwapMid] at h) <;> first
        | exact False.elim h
        | exact (le_sup_left : pX.map Sum.inl ≤ _)
            (Relation.EqvGen.rel _ _ ⟨_, _, (le_prodLower a₁ a₂) h, rfl, rfl⟩)
        | exact (le_sup_right : pY.map Sum.inr ≤ _)
            (Relation.EqvGen.rel _ _ ⟨_, _, (le_prodLower b₁ b₂) h, rfl, rfl⟩)
    · rw [← Setoid.map_equiv_eq_comap_symm, Setoid.gc_map_comap.le_iff_le]
      refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le, prodGraphSetoid_def] <;>
        refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
      · rintro (x | x) (x' | x') h <;>
          exact (le_prodUpper _ _) ((disjointUnion_rel_inl _ _ _ _).mpr h)
      · rintro (x | x) (x' | x') h <;>
          exact (le_prodLower _ _) ((disjointUnion_rel_inl _ _ _ _).mpr h)
      · rintro (y | y) (y' | y') h <;>
          exact (le_prodUpper _ _) ((disjointUnion_rel_inr _ _ _ _).mpr h)
      · rintro (y | y) (y' | y') h <;>
          exact (le_prodLower _ _) ((disjointUnion_rel_inr _ _ _ _).mpr h)
  apply ext_rel_iff.mpr; rintro ((x | y) | (x | y)) ((x' | y') | (x' | y')) <;>
    rw [mul_rel_iff, hprod, Setoid.comap_rel, sumSetoid_rel_iff, disjointUnion_rel_eq] <;>
    simp [d, pX, pY, mul_rel_iff, sumSwapMid]

end Functoriality

/-! ### 2. Partition Parameters and Projections -/

section Parameters

variable {X : Type u}

/-- The kernel equivalence relation `a.ker : Setoid X` on upper vertices of `a`. -/
def ker (a : PartitionDiagram X) : Setoid X := a.toSetoid.comap Sum.inl
lemma ker_def (a : PartitionDiagram X) : a.ker = a.toSetoid.comap Sum.inl := rfl
@[simp] theorem ker_rel_iff {a : PartitionDiagram X} {x₁ x₂ : X} :
    a.ker x₁ x₂ ↔ a.Rel (Sum.inl x₁) (Sum.inl x₂) := Iff.rfl

/-- The cokernel equivalence relation `a.coker : Setoid X` on lower vertices of `a`. -/
def coker (a : PartitionDiagram X) : Setoid X := a.toSetoid.comap Sum.inr
lemma coker_def (a : PartitionDiagram X) : a.coker = a.toSetoid.comap Sum.inr := rfl
@[simp] theorem coker_rel_iff {a : PartitionDiagram X} {y₁ y₂ : X} :
    a.coker y₁ y₂ ↔ a.Rel (Sum.inr y₁) (Sum.inr y₂) := Iff.rfl

/-- The superkernel `a.superKer := a.ker ⊔ a.coker : Setoid X`. -/
def superKer (a : PartitionDiagram X) : Setoid X := a.ker ⊔ a.coker
lemma superKer_def (a : PartitionDiagram X) : a.superKer = a.ker ⊔ a.coker := rfl

@[simp] theorem ker_star (a : PartitionDiagram X) : (star a).ker = a.coker := rfl
@[simp] theorem coker_star (a : PartitionDiagram X) : (star a).coker = a.ker := rfl
@[simp] theorem superKer_star (a : PartitionDiagram X) : (star a).superKer = a.superKer :=
  sup_comm _ _
@[simp] theorem ker_one (X : Type u) : (1 : PartitionDiagram X).ker = ⊥ := rfl
@[simp] theorem coker_one (X : Type u) : (1 : PartitionDiagram X).coker = ⊥ := rfl

/-- The domain `a.dom : Set X` of upper vertices belonging to a transversal block of `a`. -/
def dom (a : PartitionDiagram X) : Set X := {x | ∃ y, a.Rel (Sum.inl x) (Sum.inr y)}
lemma dom_def (a : PartitionDiagram X) : a.dom = {x | ∃ y, a.Rel (Sum.inl x) (Sum.inr y)} := rfl
@[simp, grind =] theorem mem_dom_iff {a : PartitionDiagram X} {x : X} :
    x ∈ a.dom ↔ ∃ y, a.Rel (Sum.inl x) (Sum.inr y) := Iff.rfl

/-- The codomain `a.codom : Set X` of lower vertices belonging to a transversal block of `a`. -/
def codom (a : PartitionDiagram X) : Set X := {y | ∃ x, a.Rel (Sum.inl x) (Sum.inr y)}
lemma codom_def (a : PartitionDiagram X) :
    a.codom = {y | ∃ x, a.Rel (Sum.inl x) (Sum.inr y)} := rfl
@[simp, grind =] theorem mem_codom_iff {a : PartitionDiagram X} {y : X} :
    y ∈ a.codom ↔ ∃ x, a.Rel (Sum.inl x) (Sum.inr y) := Iff.rfl

@[simp] theorem dom_one (X : Type u) : (1 : PartitionDiagram X).dom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ ⟨x, rfl⟩
@[simp] theorem codom_one (X : Type u) : (1 : PartitionDiagram X).codom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun y ↦ ⟨y, rfl⟩
@[simp] theorem dom_star (a : PartitionDiagram X) : (star a).dom = a.codom :=
  Set.ext fun _ ↦ ⟨fun ⟨y, h⟩ ↦ ⟨y, a.rel_symm h⟩, fun ⟨y, h⟩ ↦ ⟨y, a.rel_symm h⟩⟩
@[simp] theorem codom_star (a : PartitionDiagram X) : (star a).codom = a.dom :=
  Set.ext fun _ ↦ ⟨fun ⟨x, h⟩ ↦ ⟨x, a.rel_symm h⟩, fun ⟨x, h⟩ ↦ ⟨x, a.rel_symm h⟩⟩

lemma dom_closed_ker {a : PartitionDiagram X} {x₁ x₂ : X} (hx : x₁ ∈ a.dom) (h : a.ker x₁ x₂) :
    x₂ ∈ a.dom := let ⟨y, hy⟩ := hx; ⟨y, a.rel_trans (a.rel_symm h) hy⟩
lemma codom_closed_coker {a : PartitionDiagram X} {y₁ y₂ : X} (hy : y₁ ∈ a.codom)
    (h : a.coker y₁ y₂) : y₂ ∈ a.codom := let ⟨x, hx⟩ := hy; ⟨x, a.rel_trans hx h⟩

/-- The rank `a.rank : ℕ`, defined as the cardinality of the set of transversal blocks of `a`. -/
noncomputable def rank (a : PartitionDiagram X) : ℕ :=
  Nat.card { q : Quotient a.toSetoid //
    (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) }

lemma rank_def (a : PartitionDiagram X) : a.rank = Nat.card { q : Quotient a.toSetoid //
    (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) } := rfl

@[simp] theorem rank_star (a : PartitionDiagram X) : (star a).rank = a.rank := by
  let f : Quotient (star a).toSetoid → Quotient a.toSetoid :=
    Quotient.lift (fun u ↦ Quotient.mk a.toSetoid u.swap) fun _ _ h ↦ Quotient.sound h
  have hf_bij : Function.Bijective f := ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with | _ u =>
      induction q₂ using Quotient.inductionOn with | _ v =>
      change Quotient.mk a.toSetoid u.swap = Quotient.mk a.toSetoid v.swap at hq
      have h' : a.Rel u.swap v.swap := Quotient.exact hq
      exact Quotient.sound (show (star a).Rel u v from h'),
    fun q ↦ by induction q using Quotient.inductionOn with | _ u =>
      exact ⟨Quotient.mk _ u.swap, congrArg (Quotient.mk a.toSetoid) (Sum.swap_swap u)⟩⟩
  let fE := Equiv.ofBijective f hf_bij
  exact Nat.card_congr
    { toFun := fun ⟨q, hq⟩ ↦ ⟨f q, by
        rcases hq with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨⟨y, hy ▸ rfl⟩, ⟨x, hx ▸ rfl⟩⟩⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨fE.symm q, by
        rcases hq with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        exact ⟨⟨y, fE.injective (by rw [fE.apply_symm_apply, ← hy]; rfl)⟩,
          ⟨x, fE.injective (by rw [fE.apply_symm_apply, ← hx]; rfl)⟩⟩⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (fE.left_inv q)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (fE.right_inv q) }

@[simp] theorem rank_one (X : Type u) : (1 : PartitionDiagram X).rank = Nat.card X := by
  let g : X → { q : Quotient (1 : PartitionDiagram X).toSetoid //
      (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) } :=
    fun x ↦ ⟨Quotient.mk _ (Sum.inl x), ⟨x, rfl⟩, ⟨x, Quotient.sound rfl⟩⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨fun _ _ h ↦ Quotient.exact (congrArg Subtype.val h),
    fun ⟨_, ⟨x, hx⟩, _⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm

theorem rank_one_eq_card (X : Type u) [Fintype X] :
    (1 : PartitionDiagram X).rank = Fintype.card X := by rw [rank_one, Nat.card_eq_fintype_card]

/-- Equivalence between `Quotient (a.ker.comap (Subtype.val : a.dom → X))` and
transversal blocks. -/
noncomputable def domQuotEquivTransversal (a : PartitionDiagram X) :
    Quotient (a.ker.comap (Subtype.val : a.dom → X)) ≃
      { q : Quotient a.toSetoid //
        (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) } :=
  let toF : Quotient (a.ker.comap (Subtype.val : a.dom → X)) →
      { q : Quotient a.toSetoid //
        (∃ x, Quotient.mk _ (Sum.inl x) = q) ∧ (∃ y, Quotient.mk _ (Sum.inr y) = q) } :=
    Quotient.lift (fun x ↦ ⟨Quotient.mk _ (Sum.inl x.val), ⟨x.val, rfl⟩,
      let ⟨y, hy⟩ := x.property; ⟨y, Quotient.sound (a.rel_symm hy)⟩⟩)
      fun _ _ h ↦ Subtype.ext (Quotient.sound h)
  Equiv.ofBijective toF ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ x₁ =>
      induction q₂ using Quotient.inductionOn with | _ x₂ =>
      exact Quotient.sound (show a.Rel (Sum.inl x₁.val) (Sum.inl x₂.val) from
        Quotient.exact (congrArg Subtype.val h)),
    fun ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
      ⟨Quotient.mk _ ⟨x, ⟨y, Quotient.exact (hx.trans hy.symm)⟩⟩, Subtype.ext hx⟩⟩

private lemma natCard_quotient_set_congr {s t : Set X} {r₁ r₂ : Setoid X}
    (hs : s = t) (hr : r₁ = r₂) :
    Nat.card (Quotient (r₁.comap (Subtype.val : s → X))) =
      Nat.card (Quotient (r₂.comap (Subtype.val : t → X))) := by subst hs; subst hr; rfl

theorem rank_eq_natCard_dom_quotKer (a : PartitionDiagram X) :
    a.rank = Nat.card (Quotient (a.ker.comap (Subtype.val : a.dom → X))) :=
  (Nat.card_congr a.domQuotEquivTransversal).symm

theorem rank_eq_natCard_codom_quotCoker (a : PartitionDiagram X) :
    a.rank = Nat.card (Quotient (a.coker.comap (Subtype.val : a.codom → X))) := by
  rw [← rank_star a, rank_eq_natCard_dom_quotKer (star a)]
  exact natCard_quotient_set_congr (dom_star a) (ker_star a)

theorem rank_le_natCard [Finite X] (a : PartitionDiagram X) : a.rank ≤ Nat.card X := by
  rw [rank_eq_natCard_dom_quotKer]
  exact le_trans (Nat.card_le_card_of_surjective Quotient.mk'' Quotient.mk''_surjective)
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

theorem rank_le_card [Fintype X] (a : PartitionDiagram X) : a.rank ≤ Fintype.card X := by
  simpa only [Nat.card_eq_fintype_card] using a.rank_le_natCard

theorem dom_mul_subset (a b : PartitionDiagram X) : (a * b).dom ⊆ a.dom := by
  classical
  intro x ⟨z, hxz⟩
  let φ : Fin 3 × X → Option Unit := fun p ↦
    match p.1 with | 0 => if p.2 ∈ a.dom then none else some () | _ => none
  have hle : prodGraphSetoid a b ≤ Setoid.ker φ := by
    rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (u | u) (v | v) h
      · change φ (0, u) = φ (0, v)
        by_cases hu : u ∈ a.dom
        · simp only [φ, hu, dom_closed_ker hu h, ↓reduceIte]
        · have hv : v ∉ a.dom := fun hv ↦ hu (dom_closed_ker hv (a.rel_symm h))
          simp only [φ, hu, hv, ↓reduceIte]
      · have hu : u ∈ a.dom := ⟨v, h⟩; change φ (0, u) = φ (1, v); simp only [φ, hu, ↓reduceIte]
      · have hv : v ∈ a.dom := ⟨u, a.rel_symm h⟩
        change φ (1, u) = φ (0, v); simp only [φ, hv, ↓reduceIte]
      · rfl
    · rintro (u | u) (v | v) _ <;> rfl
  have h02 := hle hxz; change φ (0, x) = φ (2, z) at h02
  by_contra hx; simp only [φ, hx, ↓reduceIte] at h02; cases h02

theorem codom_mul_subset (a b : PartitionDiagram X) : (a * b).codom ⊆ b.codom := by
  have h := dom_mul_subset (star b) (star a); rwa [← star_mul_eq, dom_star, dom_star] at h

theorem ker_le_ker_mul (a b : PartitionDiagram X) : a.ker ≤ (a * b).ker :=
  fun _ _ h ↦ (le_prodUpper a b) h

theorem coker_le_coker_mul (a b : PartitionDiagram X) : b.coker ≤ (a * b).coker :=
  fun _ _ h ↦ (le_prodLower a b) h

theorem rank_mul_le_left [Finite X] (a b : PartitionDiagram X) : (a * b).rank ≤ a.rank := by
  rw [rank_eq_natCard_dom_quotKer, rank_eq_natCard_dom_quotKer]
  let ε₁ : Setoid (a * b).dom := (a * b).ker.comap Subtype.val
  let ε₂ : Setoid (a * b).dom := a.ker.comap Subtype.val
  have h1 : Nat.card (Quotient ε₁) ≤ Nat.card (Quotient ε₂) :=
    Nat.card_le_card_of_surjective (Setoid.map_of_le fun _ _ h ↦ ker_le_ker_mul a b h)
      (Quotient.ind fun x ↦ ⟨Quotient.mk ε₂ x, rfl⟩)
  let ι : Quotient ε₂ → Quotient (a.ker.comap (Subtype.val : a.dom → X)) :=
    Quotient.lift (fun x ↦ Quotient.mk _ ⟨x.val, dom_mul_subset a b x.property⟩)
      fun _ _ h ↦ Quotient.sound h
  have hι : Function.Injective ι := fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with | _ x₁ =>
    induction q₂ using Quotient.inductionOn with | _ x₂ =>
    change Quotient.mk (a.ker.comap (Subtype.val : a.dom →
        X)) ⟨x₁.val, dom_mul_subset a b x₁.property⟩ =
      Quotient.mk _ ⟨x₂.val, dom_mul_subset a b x₂.property⟩ at hq
    have h' : (a.ker.comap (Subtype.val : a.dom → X))
        ⟨x₁.val, dom_mul_subset a b x₁.property⟩ ⟨x₂.val, dom_mul_subset a b x₂.property⟩ :=
            Quotient.exact hq
    exact Quotient.sound h'
  exact le_trans h1 (Nat.card_le_card_of_injective ι hι)

theorem rank_mul_le_right [Finite X] (a b : PartitionDiagram X) : (a * b).rank ≤ b.rank := by
  simpa only [← star_mul_eq, rank_star] using rank_mul_le_left (star b) (star a)

private lemma mul_star_le_fold (a : PartitionDiagram X) :
    prodGraphSetoid a (star a) ≤ a.toSetoid.comap (fun p : Fin 3 × X ↦
      match p.1 with | 0 => Sum.inl p.2 | 1 => Sum.inr p.2 | 2 => Sum.inl p.2) := by
  rw [prodGraphSetoid_def]
  refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le] <;>
    rintro (x | x) (y | y) h <;> exact h

theorem ker_mul_star (a : PartitionDiagram X) : (a * star a).ker = a.ker :=
  le_antisymm (fun _ _ h ↦ mul_star_le_fold a h) (ker_le_ker_mul a (star a))

theorem dom_mul_star (a : PartitionDiagram X) : (a * star a).dom = a.dom := by
  refine Set.Subset.antisymm (dom_mul_subset a (star a)) fun x ⟨y, hxy⟩ ↦ ⟨x, ?_⟩
  exact (prodGraphSetoid a (star a)).trans' ((le_prodUpper a (star a)) hxy)
    ((le_prodLower a (star a)) (show (star a).Rel (Sum.inl y) (Sum.inr x) from a.rel_symm hxy))

theorem mul_star_rel_inl_inr {a : PartitionDiagram X} {x y : X} :
    (a * star a).Rel (Sum.inl x) (Sum.inr y) ↔ x ∈ a.dom ∧ y ∈ a.dom ∧ a.ker x y := by
  refine ⟨fun h ↦ ⟨dom_mul_star a ▸ ⟨y, h⟩, ?_, mul_star_le_fold a h⟩, fun ⟨⟨z, hz⟩, _, hxy⟩ ↦ ?_⟩
  · have hc : y ∈ (star (a * star a)).dom := by rw [dom_star]; exact ⟨x, h⟩
    rwa [star_mul, star_star, dom_mul_star] at hc
  · exact (prodGraphSetoid a (star a)).trans' ((le_prodUpper a (star a)) hz)
      ((le_prodLower a (star a)) (show (star a).Rel (Sum.inl z) (Sum.inr y) from
        a.rel_symm (a.rel_trans (a.rel_symm (ker_rel_iff.mp hxy)) hz)))

/-- Characterization of projections in `PartitionDiagram X`: `a ∈ projections` iff
`a.ker = a.coker`, `a.dom = a.codom`, and every `x ∈ a.dom` satisfies `a.Rel (inl x) (inr x)`. -/
theorem mem_projections_iff {a : PartitionDiagram X} :
    a ∈ RegularStarSemigroup.projections (PartitionDiagram X) ↔
      a.ker = a.coker ∧ a.dom = a.codom ∧ ∀ x ∈ a.dom, a.Rel (Sum.inl x) (Sum.inr x) := by
  rw [RegularStarSemigroup.mem_projections_iff]
  constructor
  · rintro ⟨haa, hsa⟩; refine ⟨?_, ?_, fun x ⟨y, hxy⟩ ↦ ?_⟩
    · rw [← ker_star a, hsa]
    · rw [← dom_star a, hsa]
    · have hyx : a.Rel (Sum.inl y) (Sum.inr x) := by rw [← hsa]; exact a.rel_symm hxy
      rw [← haa]
      exact (prodGraphSetoid a a).trans' ((le_prodUpper a a) hxy) ((le_prodLower a a) hyx)
  · rintro ⟨hkc, hdc, hdiag⟩
    have hswap : ∀ x y, a.Rel (Sum.inr x) (Sum.inl y) ↔ a.Rel (Sum.inl x) (Sum.inr y) := fun x y ↦
      ⟨fun hyx ↦ a.rel_trans (hdiag x (hdc ▸ ⟨y, a.rel_symm hyx⟩))
          (a.rel_trans hyx (hdiag y ⟨x, a.rel_symm hyx⟩)),
        fun hxy ↦ a.rel_trans (a.rel_symm (hdiag x ⟨y, hxy⟩))
          (a.rel_trans hxy (a.rel_symm (hdiag y (hdc ▸ ⟨x, hxy⟩))))⟩
    have hsa : star a = a := by
      apply ext_rel_iff.mpr; rintro (x | x) (y | y) <;> simp only [star_rel_iff, Sum.swap_inl,
        Sum.swap_inr]
      · exact (Setoid.ext_iff.mp hkc x y).symm
      · exact hswap x y
      · exact (hswap x y).symm
      · exact Setoid.ext_iff.mp hkc x y
    refine ⟨?_, hsa⟩; conv_lhs => rhs; rw [← hsa]
    have hinl_inr : ∀ x y,
        (a * star a).Rel (Sum.inl x) (Sum.inr y) ↔ a.Rel (Sum.inl x) (Sum.inr y) :=
      fun x y ↦ ⟨fun h ↦ a.rel_trans (mul_star_rel_inl_inr.mp h).2.2
          (hdiag y (hdc ▸ (mul_star_rel_inl_inr.mp h).2.1)),
        fun h ↦ mul_star_rel_inl_inr.mpr ⟨⟨y, h⟩, hdc ▸ ⟨x, h⟩,
          a.rel_trans h (a.rel_symm (hdiag y (hdc ▸ ⟨x, h⟩)))⟩⟩
    apply ext_rel_iff.mpr; rintro (x | x) (y | y)
    · exact Setoid.ext_iff.mp (ker_mul_star a) x y
    · exact hinl_inr x y
    · exact ⟨fun h ↦ a.rel_symm ((hinl_inr y x).mp ((a * star a).rel_symm h)),
        fun h ↦ (a * star a).rel_symm ((hinl_inr y x).mpr (a.rel_symm h))⟩
    · have hc : (a * star a).coker = a.ker := by
        rw [← ker_star (a * star a), star_mul, star_star, ker_mul_star]
      exact Setoid.ext_iff.mp (hc.trans hkc) x y

end Parameters

/-! ### 3. Green's Relations and Maximal Subgroups in `PartitionDiagram X` -/

section GreenRelations

variable {X : Type u}

/-- Characterization of `GreenRLE a b` in `PartitionDiagram X`: `a.dom ⊆ b.dom`, `b.ker ≤ a.ker`,
and `a.ker` coincides with `b.ker` outside `b.dom`. -/
theorem greenRLE_iff {a b : PartitionDiagram X} :
    GreenRLE a b ↔
      a.dom ⊆ b.dom ∧ b.ker ≤ a.ker ∧ ∀ ⦃x y : X⦄, x ∉ b.dom → a.ker x y → b.ker x y := by
  classical
  rw [greenRLE_monoid_iff]; constructor
  · rintro ⟨c, rfl⟩; refine ⟨dom_mul_subset b c, ker_le_ker_mul b c, fun x y hx hxy ↦ ?_⟩
    let φ : Fin 3 × X → Option (Quotient b.ker) := fun p ↦
      match p.1 with | 0 => if p.2 ∈ b.dom then none else some (Quotient.mk b.ker p.2) | _ => none
    have hle : prodGraphSetoid b c ≤ Setoid.ker φ := by
      rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
      · rintro (u | u) (v | v) h
        · change φ (0, u) = φ (0, v); by_cases hu : u ∈ b.dom
          · simp only [φ, hu, dom_closed_ker hu h, ↓reduceIte]
          · have hv : v ∉ b.dom := fun hv ↦ hu (dom_closed_ker hv (b.rel_symm h))
            simp only [φ, hu, hv, ↓reduceIte]; exact congrArg some (Quotient.sound h)
        · have hu : u ∈ b.dom := ⟨v, h⟩; change φ (0, u) = φ (1, v); simp only [φ, hu, ↓reduceIte]
        · have hv : v ∈ b.dom := ⟨u, b.rel_symm h⟩
          change φ (1, u) = φ (0, v); simp only [φ, hv, ↓reduceIte]
        · rfl
      · rintro (u | u) (v | v) _ <;> rfl
    have h0 := hle hxy; change φ (0, x) = φ (0, y) at h0; simp only [φ, hx, ↓reduceIte] at h0
    by_cases hy : y ∈ b.dom <;> simp only [hy, ↓reduceIte] at h0
    · cases h0
    · exact Quotient.exact (Option.some.inj h0)
  · rintro ⟨hdom, hker, hout⟩
    let ψ : X ⊕ X → Quotient a.toSetoid ⊕ Quotient b.coker := fun
      | Sum.inr z => Sum.inl (Quotient.mk a.toSetoid (Sum.inr z))
      | Sum.inl y => if hy : y ∈ b.codom then
          Sum.inl (Quotient.mk a.toSetoid (Sum.inl (Classical.choose hy)))
        else Sum.inr (Quotient.mk b.coker y)
    let c : PartitionDiagram X := ⟨Setoid.ker ψ⟩
    have hcoker_le : b.coker ≤ c.ker := fun y₁ y₂ hy ↦ by
      change ψ (Sum.inl y₁) = ψ (Sum.inl y₂); by_cases hy₁ : y₁ ∈ b.codom
      · have hy₂ := codom_closed_coker hy₁ hy; simp only [ψ, hy₁, hy₂, ↓reduceDIte]
        exact congrArg Sum.inl (Quotient.sound (hker (b.rel_trans (Classical.choose_spec hy₁)
          (b.rel_trans hy (b.rel_symm (Classical.choose_spec hy₂))))))
      · have hy₂ : y₂ ∉ b.codom := fun h₂ ↦ hy₁ (codom_closed_coker h₂ (b.rel_symm hy))
        simp only [ψ, hy₁, hy₂, ↓reduceDIte]; exact congrArg Sum.inr (Quotient.sound hy)
    let Φ : Fin 3 × X → Quotient a.toSetoid ⊕ Quotient b.coker := fun p ↦ match p.1 with
      | 0 => Sum.inl (Quotient.mk a.toSetoid (Sum.inl p.2))
      | 1 => ψ (Sum.inl p.2) | 2 => ψ (Sum.inr p.2)
    have hle : prodGraphSetoid b c ≤ Setoid.ker Φ := by
      rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
      · rintro (w₁ | w₁) (w₂ | w₂) h
        · exact congrArg Sum.inl (Quotient.sound (hker h))
        · change Φ (0, w₁) = ψ (Sum.inl w₂); have hw₂ : w₂ ∈ b.codom := ⟨w₁, h⟩
          simp only [Φ, ψ, hw₂, ↓reduceDIte]
          exact congrArg Sum.inl (Quotient.sound (hker (b.rel_trans h
            (b.rel_symm (Classical.choose_spec hw₂)))))
        · change ψ (Sum.inl w₁) = Φ (0, w₂); have hw₁ : w₁ ∈ b.codom := ⟨w₂, b.rel_symm h⟩
          simp only [Φ, ψ, hw₁, ↓reduceDIte]
          exact congrArg Sum.inl (Quotient.sound (hker (b.rel_trans (Classical.choose_spec hw₁) h)))
        · exact hcoker_le h
      · rintro (w₁ | w₁) (w₂ | w₂) h <;> exact h
    have hcross : ∀ x z, a.Rel (Sum.inl x) (Sum.inr z) →
        prodGraphSetoid b c (0, x) (2, z) := fun x z h ↦ by
      obtain ⟨y, hy⟩ := hdom ⟨z, h⟩; have hw : y ∈ b.codom := ⟨x, hy⟩
      have hc : c.Rel (Sum.inl y) (Sum.inr z) := by
        change ψ (Sum.inl y) = ψ (Sum.inr z); simp only [ψ, hw, ↓reduceDIte]
        exact congrArg Sum.inl (Quotient.sound (a.rel_trans (hker (b.rel_trans
          (Classical.choose_spec hw) (b.rel_symm hy))) h))
      exact (prodGraphSetoid b c).trans' ((le_prodUpper b c) hy) ((le_prodLower b c) hc)
    refine ⟨c, ext_rel_iff.mpr fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · have h' := hle h; rcases u with x | z <;> rcases v with x' | z' <;>
        exact Quotient.exact (Sum.inl.inj h')
    · rcases u with x₁ | z₁ <;> rcases v with x₂ | z₂
      · by_cases hx₁ : x₁ ∈ b.dom
        · obtain ⟨y₁, hy₁⟩ := hx₁
          have hx₂ : x₂ ∈ b.dom := by
            by_contra hx₂; exact hx₂ ⟨y₁, b.rel_trans (hout hx₂ (a.rel_symm h)) hy₁⟩
          obtain ⟨y₂, hy₂⟩ := hx₂
          have hw₁ : y₁ ∈ b.codom := ⟨x₁, hy₁⟩; have hw₂ : y₂ ∈ b.codom := ⟨x₂, hy₂⟩
          have hc : c.Rel (Sum.inl y₁) (Sum.inl y₂) := by
            change ψ (Sum.inl y₁) = ψ (Sum.inl y₂); simp only [ψ, hw₁, hw₂, ↓reduceDIte]
            exact congrArg Sum.inl (Quotient.sound (a.rel_trans
              (hker (b.rel_trans (Classical.choose_spec hw₁) (b.rel_symm hy₁)))
              (a.rel_trans h (hker (b.rel_trans hy₂ (b.rel_symm (Classical.choose_spec hw₂)))))))
          exact (prodGraphSetoid b c).trans' ((le_prodUpper b c) hy₁)
            ((prodGraphSetoid b c).trans' ((le_prodLower b c) hc)
              ((prodGraphSetoid b c).symm' ((le_prodUpper b c) hy₂)))
        · exact (le_prodUpper b c) (hout hx₁ h)
      · exact hcross x₁ z₂ h
      · exact (prodGraphSetoid b c).symm' (hcross x₂ z₁ (a.rel_symm h))
      · exact (le_prodLower b c) (show c.Rel (Sum.inr z₁) (Sum.inr z₂) from
          congrArg Sum.inl (Quotient.sound h))

/-- Characterization of `GreenR` in `PartitionDiagram X`: `a.dom = b.dom ∧ a.ker = b.ker`. -/
theorem greenR_iff {a b : PartitionDiagram X} :
    GreenR a b ↔ a.dom = b.dom ∧ a.ker = b.ker := by
  rw [Semigroup.greenR_iff, greenRLE_iff, greenRLE_iff]
  refine ⟨fun ⟨⟨hd1, hk1, _⟩, ⟨hd2, hk2, _⟩⟩ ↦ ⟨Set.Subset.antisymm hd1 hd2, le_antisymm hk2 hk1⟩,
    fun ⟨hd, hk⟩ ↦ ⟨⟨hd.subset, hk.ge, fun _ _ _ h ↦ hk ▸ h⟩,
      ⟨hd.symm.subset, hk.le, fun _ _ _ h ↦ hk ▸ h⟩⟩⟩

private theorem greenLLE_iff_star_greenRLE {a b : PartitionDiagram X} :
    GreenLLE a b ↔ GreenRLE (star a) (star b) := by
  simp only [greenLLE_monoid_iff, greenRLE_monoid_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨star u, by rw [← star_mul, hu]⟩, fun ⟨v, hv⟩ ↦ ⟨star v, ?_⟩⟩
  have h := congrArg star hv; simpa only [star_mul, star_star] using h

/-- Characterization of `GreenLLE a b` in `PartitionDiagram X`. -/
theorem greenLLE_iff {a b : PartitionDiagram X} :
    GreenLLE a b ↔ a.codom ⊆ b.codom ∧ b.coker ≤ a.coker ∧
      ∀ ⦃x y : X⦄, x ∉ b.codom → a.coker x y → b.coker x y := by
  have h := greenLLE_iff_star_greenRLE.trans (greenRLE_iff (a := star a) (b := star b))
  rwa [dom_star, dom_star, ker_star, ker_star] at h

/-- Characterization of `GreenL` in `PartitionDiagram X`:
`a.codom = b.codom ∧ a.coker = b.coker`. -/
theorem greenL_iff {a b : PartitionDiagram X} :
    GreenL a b ↔ a.codom = b.codom ∧ a.coker = b.coker := by
  rw [Semigroup.greenL_iff, greenLLE_iff, greenLLE_iff]
  refine ⟨fun ⟨⟨hc1, hk1, _⟩, ⟨hc2, hk2, _⟩⟩ ↦ ⟨Set.Subset.antisymm hc1 hc2, le_antisymm hk2 hk1⟩,
    fun ⟨hc, hk⟩ ↦ ⟨⟨hc.subset, hk.ge, fun _ _ _ h ↦ hk ▸ h⟩,
      ⟨hc.symm.subset, hk.le, fun _ _ _ h ↦ hk ▸ h⟩⟩⟩

theorem greenH_iff {a b : PartitionDiagram X} :
    GreenH a b ↔ a.dom = b.dom ∧ a.ker = b.ker ∧ a.codom = b.codom ∧ a.coker = b.coker := by
  rw [Semigroup.greenH_iff, greenL_iff, greenR_iff]; tauto

/-- Underlying map realizing a bijection between domain and codomain blocks as a diagram. -/
noncomputable def diagramOfTransversalEquivFun (a b : PartitionDiagram X)
    (e : Quotient (b.ker.comap (Subtype.val : b.dom → X)) ≃
      Quotient (a.coker.comap (Subtype.val : a.codom → X))) :
    X ⊕ X → Quotient (a.coker.comap (Subtype.val : a.codom → X)) ⊕
      Quotient b.ker ⊕ Quotient a.coker :=
  let _ := Classical.decPred (· ∈ b.dom); let _ := Classical.decPred (· ∈ a.codom)
  fun
  | Sum.inl x => if hx : x ∈ b.dom then Sum.inl (e (Quotient.mk _ ⟨x, hx⟩))
      else Sum.inr (Sum.inl (Quotient.mk b.ker x))
  | Sum.inr y => if hy : y ∈ a.codom then Sum.inl (Quotient.mk _ ⟨y, hy⟩)
      else Sum.inr (Sum.inr (Quotient.mk a.coker y))

private lemma dTE_inl_pos {a b : PartitionDiagram X} {e} {x : X} (hx : x ∈ b.dom) :
    diagramOfTransversalEquivFun a b e (Sum.inl x) = Sum.inl (e (Quotient.mk _ ⟨x, hx⟩)) := by
  dsimp only [diagramOfTransversalEquivFun]; split_ifs; rfl
private lemma dTE_inl_neg {a b : PartitionDiagram X} {e} {x : X} (hx : x ∉ b.dom) :
    diagramOfTransversalEquivFun a b e (Sum.inl x) = Sum.inr (Sum.inl (Quotient.mk b.ker x)) := by
  dsimp only [diagramOfTransversalEquivFun]; split_ifs; rfl
private lemma dTE_inr_pos {a b : PartitionDiagram X} {e} {y : X} (hy : y ∈ a.codom) :
    diagramOfTransversalEquivFun a b e (Sum.inr y) = Sum.inl (Quotient.mk _ ⟨y, hy⟩) := by
  dsimp only [diagramOfTransversalEquivFun]; split_ifs; rfl
private lemma dTE_inr_neg {a b : PartitionDiagram X} {e} {y : X} (hy : y ∉ a.codom) :
    diagramOfTransversalEquivFun a b e (Sum.inr y) = Sum.inr (Sum.inr (Quotient.mk a.coker y)) := by
  dsimp only [diagramOfTransversalEquivFun]; split_ifs; rfl

/-- Constructs a partition diagram from `a, b` and a transversal-class bijection `e`. -/
noncomputable def diagramOfTransversalEquiv (a b : PartitionDiagram X)
    (e : Quotient (b.ker.comap (Subtype.val : b.dom → X)) ≃
      Quotient (a.coker.comap (Subtype.val : a.codom → X))) : PartitionDiagram X :=
  ⟨Setoid.ker (diagramOfTransversalEquivFun a b e)⟩

lemma diagramOfTransversalEquiv_params (a b : PartitionDiagram X)
    (e : Quotient (b.ker.comap (Subtype.val : b.dom → X)) ≃
      Quotient (a.coker.comap (Subtype.val : a.codom → X))) :
    (diagramOfTransversalEquiv a b e).dom = b.dom ∧
      (diagramOfTransversalEquiv a b e).ker = b.ker ∧
      (diagramOfTransversalEquiv a b e).codom = a.codom ∧
      (diagramOfTransversalEquiv a b e).coker = a.coker := by
  refine ⟨Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩,
      Setoid.ext fun x₁ x₂ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
      Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩,
      Setoid.ext fun y₁ y₂ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hx; change diagramOfTransversalEquivFun a b e (Sum.inl x) = _ at hy
    rw [dTE_inl_neg hx] at hy
    by_cases hyc : y ∈ a.codom <;> [rw [dTE_inr_pos hyc] at hy; rw [dTE_inr_neg hyc] at hy] <;>
      cases hy
  · obtain ⟨⟨y, hy⟩, heq⟩ := Quotient.exists_rep (e (Quotient.mk _ ⟨x, hx⟩))
    refine ⟨y, ?_⟩; change diagramOfTransversalEquivFun a b e _ = _
    rw [dTE_inl_pos hx, dTE_inr_pos hy]; exact congrArg Sum.inl heq.symm
  · change diagramOfTransversalEquivFun a b e _ = _ at h
    by_cases hx₁ : x₁ ∈ b.dom <;> by_cases hx₂ : x₂ ∈ b.dom
    · rw [dTE_inl_pos hx₁, dTE_inl_pos hx₂] at h
      exact (Quotient.exact (e.injective (Sum.inl.inj h)) :
        (b.ker.comap (Subtype.val : b.dom → X)) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)
    · rw [dTE_inl_pos hx₁, dTE_inl_neg hx₂] at h; cases h
    · rw [dTE_inl_neg hx₁, dTE_inl_pos hx₂] at h; cases h
    · rw [dTE_inl_neg hx₁, dTE_inl_neg hx₂] at h; exact Quotient.exact (Sum.inl.inj (Sum.inr.inj h))
  · change diagramOfTransversalEquivFun a b e _ = _; by_cases hx₁ : x₁ ∈ b.dom
    · rw [dTE_inl_pos hx₁, dTE_inl_pos (dom_closed_ker hx₁ h)]
      exact congrArg (Sum.inl ∘ e) (Quotient.sound h)
    · rw [dTE_inl_neg hx₁, dTE_inl_neg (fun h₂ ↦ hx₁ (dom_closed_ker h₂ (b.rel_symm h)))]
      exact congrArg (Sum.inr ∘ Sum.inl) (Quotient.sound h)
  · by_contra hy
    change diagramOfTransversalEquivFun a b e _ = diagramOfTransversalEquivFun _ _ _ _ at hx
    rw [dTE_inr_neg hy] at hx
    by_cases hxb : x ∈ b.dom <;> [rw [dTE_inl_pos hxb] at hx; rw [dTE_inl_neg hxb] at hx] <;>
      cases hx
  · obtain ⟨q, hq⟩ := e.surjective (Quotient.mk _ ⟨y, hy⟩)
    obtain ⟨⟨x, hx⟩, hqx⟩ := Quotient.exists_rep q
    refine ⟨x, ?_⟩; change diagramOfTransversalEquivFun a b e _ = _
    rw [dTE_inl_pos hx, dTE_inr_pos hy, hqx, hq]
  · change diagramOfTransversalEquivFun a b e _ = _ at h
    by_cases hy₁ : y₁ ∈ a.codom <;> by_cases hy₂ : y₂ ∈ a.codom
    · rw [dTE_inr_pos hy₁, dTE_inr_pos hy₂] at h
      exact (Quotient.exact (Sum.inl.inj h) :
        (a.coker.comap (Subtype.val : a.codom → X)) ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩)
    · rw [dTE_inr_pos hy₁, dTE_inr_neg hy₂] at h; cases h
    · rw [dTE_inr_neg hy₁, dTE_inr_pos hy₂] at h; cases h
    · rw [dTE_inr_neg hy₁, dTE_inr_neg hy₂] at h; exact Quotient.exact (Sum.inr.inj (Sum.inr.inj h))
  · change diagramOfTransversalEquivFun a b e _ = _; by_cases hy₁ : y₁ ∈ a.codom
    · rw [dTE_inr_pos hy₁, dTE_inr_pos (codom_closed_coker hy₁ h)]
      exact congrArg Sum.inl (Quotient.sound h)
    · rw [dTE_inr_neg hy₁, dTE_inr_neg (fun h₂ ↦ hy₁ (codom_closed_coker h₂ (a.rel_symm h)))]
      exact congrArg (Sum.inr ∘ Sum.inr) (Quotient.sound h)

/-- Characterization of `GreenD` on finite partition diagrams: `GreenD a b ↔ a.rank = b.rank`. -/
theorem greenD_iff [Finite X] {a b : PartitionDiagram X} : GreenD a b ↔ a.rank = b.rank := by
  constructor
  · rintro ⟨c, hL, hR⟩; rw [greenL_iff] at hL; rw [greenR_iff] at hR
    have hac : a.rank = c.rank := by
      rw [rank_eq_natCard_codom_quotCoker, rank_eq_natCard_codom_quotCoker]
      exact natCard_quotient_set_congr hL.1 hL.2
    have hcb : c.rank = b.rank := by
      rw [rank_eq_natCard_dom_quotKer, rank_eq_natCard_dom_quotKer]
      exact natCard_quotient_set_congr hR.1 hR.2
    exact hac.trans hcb
  · intro hr; let _ := Fintype.ofFinite X
    let _ := Fintype.ofFinite (Quotient (b.ker.comap (Subtype.val : b.dom → X)))
    let _ := Fintype.ofFinite (Quotient (a.coker.comap (Subtype.val : a.codom → X)))
    have hcard : Fintype.card (Quotient (b.ker.comap (Subtype.val : b.dom → X))) =
        Fintype.card (Quotient (a.coker.comap (Subtype.val : a.codom → X))) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← rank_eq_natCard_dom_quotKer,
        ← rank_eq_natCard_codom_quotCoker, hr]
    let e := Fintype.equivOfCardEq hcard
    obtain ⟨hdom, hker, hcodom, hcoker⟩ := diagramOfTransversalEquiv_params a b e
    exact ⟨diagramOfTransversalEquiv a b e, greenL_iff.mpr ⟨hcodom.symm, hcoker.symm⟩,
      greenR_iff.mpr ⟨hdom, hker⟩⟩

lemma prodGraphSetoid_transversal_superKer (a b : PartitionDiagram X) {x y₁ y₂ z : X}
    (ha : a.Rel (Sum.inl x) (Sum.inr y₁)) (hb : b.Rel (Sum.inl y₂) (Sum.inr z))
    (hab : (a * b).Rel (Sum.inl x) (Sum.inr z)) : (a.coker ⊔ b.ker) y₁ y₂ := by
  classical
  let S := a.coker ⊔ b.ker
  let φ : Fin 3 × X → Quotient S ⊕ Quotient a.ker ⊕ Quotient b.coker := fun p ↦ match p.1 with
    | 0 => if hx : p.2 ∈ a.dom then Sum.inl (Quotient.mk S (Classical.choose hx))
        else Sum.inr (Sum.inl (Quotient.mk a.ker p.2))
    | 1 => Sum.inl (Quotient.mk S p.2)
    | 2 => if hz : p.2 ∈ b.codom then Sum.inl (Quotient.mk S (Classical.choose hz))
        else Sum.inr (Sum.inr (Quotient.mk b.coker p.2))
  have hL : a.coker ≤ S := le_sup_left; have hR : b.ker ≤ S := le_sup_right
  have hle : prodGraphSetoid a b ≤ Setoid.ker φ := by
    rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (u | u) (v | v) h
      · change φ (0, u) = φ (0, v)
        by_cases hu : u ∈ a.dom
        · have hv : v ∈ a.dom := dom_closed_ker hu h; simp only [φ, hu, hv, ↓reduceDIte]
          exact congrArg Sum.inl (Quotient.sound (hL (a.rel_trans
            (a.rel_symm (Classical.choose_spec hu)) (a.rel_trans h (Classical.choose_spec hv)))))
        · have hv : v ∉ a.dom := fun hv ↦ hu (dom_closed_ker hv (a.rel_symm h))
          simp only [φ, hu, hv, ↓reduceDIte]; exact congrArg (Sum.inr ∘ Sum.inl) (Quotient.sound h)
      · have hu : u ∈ a.dom := ⟨v, h⟩; change φ (0, u) = φ (1, v); simp only [φ, hu, ↓reduceDIte]
        exact congrArg Sum.inl (Quotient.sound (hL
          (a.rel_trans (a.rel_symm (Classical.choose_spec hu)) h)))
      · have hv : v ∈ a.dom := ⟨u, a.rel_symm h⟩; change φ (1, u) = φ (0, v)
        simp only [φ, hv, ↓reduceDIte]
        exact congrArg Sum.inl (Quotient.sound (hL (a.rel_trans h (Classical.choose_spec hv))))
      · exact congrArg Sum.inl (Quotient.sound (hL h))
    · rintro (u | u) (v | v) h
      · exact congrArg Sum.inl (Quotient.sound (hR h))
      · have hv : v ∈ b.codom := ⟨u, h⟩; change φ (1, u) = φ (2, v); simp only [φ, hv, ↓reduceDIte]
        exact congrArg Sum.inl (Quotient.sound (hR
          (b.rel_trans h (b.rel_symm (Classical.choose_spec hv)))))
      · have hu : u ∈ b.codom := ⟨v, b.rel_symm h⟩; change φ (2, u) = φ (1, v)
        simp only [φ, hu, ↓reduceDIte]
        exact congrArg Sum.inl (Quotient.sound (hR (b.rel_trans (Classical.choose_spec hu) h)))
      · change φ (2, u) = φ (2, v)
        by_cases hu : u ∈ b.codom
        · have hv : v ∈ b.codom := codom_closed_coker hu h; simp only [φ, hu, hv, ↓reduceDIte]
          exact congrArg Sum.inl (Quotient.sound (hR (b.rel_trans (Classical.choose_spec hu)
            (b.rel_trans h (b.rel_symm (Classical.choose_spec hv))))))
        · have hv : v ∉ b.codom := fun hv ↦ hu (codom_closed_coker hv (b.rel_symm h))
          simp only [φ, hu, hv, ↓reduceDIte]; exact congrArg (Sum.inr ∘ Sum.inr) (Quotient.sound h)
  have hx : x ∈ a.dom := ⟨y₁, ha⟩; have hz : z ∈ b.codom := ⟨y₂, hb⟩
  have h02 := hle hab; change φ (0, x) = φ (2, z) at h02; simp only [φ, hx, hz, ↓reduceDIte] at h02
  exact S.trans' (hL (a.rel_trans (a.rel_symm ha) (Classical.choose_spec hx)))
    (S.trans' (Quotient.exact (Sum.inl.inj h02))
      (hR (b.rel_trans (Classical.choose_spec hz) (b.rel_symm hb))))

/-- Transversal bijection `dom / ker ≃ codom / coker` induced by `x ∈ greenHClass p`. -/
noncomputable def transversalEquiv {p x : PartitionDiagram X} (hx : x ∈ greenHClass p) :
    Quotient (p.ker.comap (Subtype.val : p.dom → X)) ≃
      Quotient (p.coker.comap (Subtype.val : p.codom → X)) := by
  classical
  have hp := greenH_iff.mp hx
  have hdom : ∀ {u : X}, u ∈ p.dom → u ∈ x.dom := fun h ↦ hp.1.symm ▸ h
  have hcod : ∀ {u : X}, u ∈ p.codom → u ∈ x.codom := fun h ↦ hp.2.2.1.symm ▸ h
  have hpdom : ∀ {u : X}, u ∈ x.dom → u ∈ p.dom := fun h ↦ hp.1 ▸ h
  have hpcod : ∀ {u : X}, u ∈ x.codom → u ∈ p.codom := fun h ↦ hp.2.2.1 ▸ h
  refine
    { toFun := Quotient.lift (fun z : p.dom ↦ (Quotient.mk _ ⟨Classical.choose (hdom z.property),
            hpcod ⟨z.val, Classical.choose_spec (hdom z.property)⟩⟩ :
            Quotient (p.coker.comap (Subtype.val : p.codom → X))))
        fun z₁ z₂ h ↦ Quotient.sound <| (Setoid.ext_iff.mp hp.2.2.2 _ _).mp <|
          x.rel_trans (x.rel_symm (Classical.choose_spec (hdom z₁.property)))
            (x.rel_trans ((Setoid.ext_iff.mp hp.2.1 _ _).mpr h) (Classical.choose_spec
                (hdom z₂.property)))
      invFun := Quotient.lift (fun w : p.codom ↦ (Quotient.mk _ ⟨Classical.choose (hcod w.property),
            hpdom ⟨w.val, Classical.choose_spec (hcod w.property)⟩⟩ :
            Quotient (p.ker.comap (Subtype.val : p.dom → X))))
        fun w₁ w₂ h ↦ Quotient.sound <| (Setoid.ext_iff.mp hp.2.1 _ _).mp <|
          x.rel_trans (Classical.choose_spec (hcod w₁.property))
            (x.rel_trans ((Setoid.ext_iff.mp hp.2.2.2 _ _).mpr h)
              (x.rel_symm (Classical.choose_spec (hcod w₂.property))))
      left_inv := fun q ↦ by induction q using Quotient.inductionOn with | _ z =>
        have h1 := Classical.choose_spec (hdom z.property)
        have h2 := Classical.choose_spec (hcod (hpcod ⟨z.val, h1⟩))
        exact Quotient.sound ((Setoid.ext_iff.mp hp.2.1 _ _).mp (x.rel_trans h2 (x.rel_symm h1)))
      right_inv := fun q ↦ by induction q using Quotient.inductionOn with | _ w =>
        have h1 := Classical.choose_spec (hcod w.property)
        have h2 := Classical.choose_spec (hdom (hpdom ⟨w.val, h1⟩))
        exact Quotient.sound
          ((Setoid.ext_iff.mp hp.2.2.2 _ _).mp (x.rel_trans (x.rel_symm h2) h1)) }

lemma transversalEquiv_apply {p x : PartitionDiagram X} (hx : x ∈ greenHClass p)
    {z w : X} (hz : z ∈ p.dom) (hw : w ∈ p.codom) (hzw : x.Rel (Sum.inl z) (Sum.inr w)) :
    transversalEquiv hx (Quotient.mk _ ⟨z, hz⟩) = Quotient.mk _ ⟨w, hw⟩ := by
  have hp := greenH_iff.mp hx
  change Quotient.mk (p.coker.comap (Subtype.val : p.codom → X)) ⟨Classical.choose _, _⟩ =
    Quotient.mk _ ⟨w, hw⟩
  exact Quotient.sound ((Setoid.ext_iff.mp hp.2.2.2 _ _).mp
    (x.rel_trans (x.rel_symm (Classical.choose_spec (hp.1.symm ▸ hz))) hzw))

lemma eq_of_greenH_of_transversalEquiv_eq {p x y : PartitionDiagram X}
    (hx : x ∈ greenHClass p) (hy : y ∈ greenHClass p)
    (heq : transversalEquiv hx = transversalEquiv hy) : x = y := by
  have hpx := greenH_iff.mp hx; have hpy := greenH_iff.mp hy
  have hlr : ∀ {a b : PartitionDiagram X} (ha : a ∈ greenHClass p) (hb : b ∈ greenHClass p),
      transversalEquiv ha = transversalEquiv hb →
      ∀ z w, a.Rel (Sum.inl z) (Sum.inr w) → b.Rel (Sum.inl z) (Sum.inr w) := by
    intro a b ha hb htr z w h
    have hpa := greenH_iff.mp ha; have hpb := greenH_iff.mp hb
    have hz : z ∈ p.dom := hpa.1 ▸ ⟨w, h⟩; have hw : w ∈ p.codom := hpa.2.2.1 ▸ ⟨z, h⟩
    have h1 := transversalEquiv_apply ha hz hw h; rw [htr] at h1
    obtain ⟨w', hw'⟩ : z ∈ b.dom := hpb.1 ▸ hz
    have h2 := transversalEquiv_apply hb hz (hpb.2.2.1 ▸ ⟨z, hw'⟩) hw'
    have hc : (p.coker.comap (Subtype.val : p.codom → X)) ⟨w', hpb.2.2.1 ▸ ⟨z, hw'⟩⟩ ⟨w, hw⟩ :=
      Quotient.exact (h2.symm.trans h1)
    exact b.rel_trans hw' ((Setoid.ext_iff.mp hpb.2.2.2 _ _).mpr hc)
  apply ext_rel_iff.mpr; rintro (z₁ | w₁) (z₂ | w₂)
  · exact Setoid.ext_iff.mp (hpx.2.1.trans hpy.2.1.symm) z₁ z₂
  · exact ⟨hlr hx hy heq z₁ w₂, hlr hy hx heq.symm z₁ w₂⟩
  · exact ⟨fun h ↦ y.rel_symm (hlr hx hy heq z₂ w₁ (x.rel_symm h)),
      fun h ↦ x.rel_symm (hlr hy hx heq.symm z₂ w₁ (y.rel_symm h))⟩
  · exact Setoid.ext_iff.mp (hpx.2.2.2.trans hpy.2.2.2.symm) w₁ w₂

/-- Group isomorphism `Equiv.Perm α ≃* Equiv.Perm β` induced by an equivalence `α ≃ β`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e; map_mul' σ τ := by ext x; simp

/-- Every maximal subgroup `IdempotentPoset.MaximalSubgroup e` in `PartitionDiagram X` (for finite
`X`) is isomorphic to `Equiv.Perm (Fin e.val.rank)`. -/
noncomputable def maximalSubgroupMulEquivPerm [Fintype X]
    (e : IdempotentPoset (PartitionDiagram X)) :
    IdempotentPoset.MaximalSubgroup e ≃* Equiv.Perm (Fin e.val.rank) := by
  let p := e.val; let K := Quotient (p.ker.comap (Subtype.val : p.dom → X))
  let ep := transversalEquiv (mem_greenHClass_self p)
  have htr_diag : ∀ e', let c := diagramOfTransversalEquiv p p e'
      ∃ hc : c ∈ greenHClass p, transversalEquiv hc = e' := fun e' ↦ by
    obtain ⟨hd, hk, hcd, hck⟩ := diagramOfTransversalEquiv_params p p e'
    let hc : diagramOfTransversalEquiv p p e' ∈ greenHClass p := greenH_iff.mpr ⟨hd, hk, hcd, hck⟩
    refine ⟨hc, ?_⟩; ext q; induction q using Quotient.inductionOn with | _ z =>
    have hz_dom : z.val ∈ (diagramOfTransversalEquiv p p e').dom := by rw [hd]; exact z.property
    obtain ⟨w, hzw⟩ := hz_dom
    have hw : w ∈ p.codom := by rw [← hcd]; exact ⟨z.val, hzw⟩
    rw [transversalEquiv_apply hc z.property hw hzw]
    change diagramOfTransversalEquivFun p p e' (Sum.inl z.val) =
      diagramOfTransversalEquivFun p p e' (Sum.inr w) at hzw
    rw [dTE_inl_pos z.property, dTE_inr_pos hw] at hzw; exact (Sum.inl.inj hzw).symm
  have htr_mul : ∀ x y : IdempotentPoset.MaximalSubgroup e,
      transversalEquiv (x * y).mem =
        ((transversalEquiv x.mem).trans ep.symm).trans (transversalEquiv y.mem) := by
    intro x y; ext q; induction q using Quotient.inductionOn with | _ z =>
    have hpx := greenH_iff.mp x.mem; have hpy := greenH_iff.mp y.mem
    have hz_x : z.val ∈ x.val.dom := by rw [hpx.1]; exact z.property
    obtain ⟨w, hzw⟩ := hz_x
    have hw : w ∈ p.codom := by rw [← hpx.2.2.1]; exact ⟨z.val, hzw⟩
    have ⟨z', hz'w⟩ := hw; have hz' : z' ∈ p.dom := ⟨w, hz'w⟩
    have hz'_y : z' ∈ y.val.dom := by rw [hpy.1]; exact hz'
    obtain ⟨w', hz'w'⟩ := hz'_y
    have hw' : w' ∈ p.codom := by rw [← hpy.2.2.1]; exact ⟨z', hz'w'⟩
    have hsup : p.superKer w z' := (Setoid.ext_iff.mp (sup_comm p.ker p.coker) w z').mpr
      (prodGraphSetoid_transversal_superKer p p hz'w hz'w (e.isIdempotent.eq ▸ hz'w))
    have h1 : (prodGraphSetoid x.val y.val) (1, w) (1, z') :=
      (sup_le (fun u v hu ↦ (le_prodUpper x.val y.val)
          (show x.val.Rel (Sum.inr u) (Sum.inr v) from hu))
        (fun u v hu ↦ (le_prodLower x.val y.val)
          (show y.val.Rel (Sum.inl u) (Sum.inl v) from hu)) :
        x.val.coker ⊔ y.val.ker ≤ (prodGraphSetoid x.val y.val).comap (1, ·))
        (by rw [hpx.2.2.2, hpy.2.1, sup_comm]; exact hsup)
    have hprod : (x.val * y.val).Rel (Sum.inl z.val) (Sum.inr w') :=
      (prodGraphSetoid x.val y.val).trans' ((le_prodUpper x.val y.val) hzw)
        ((prodGraphSetoid x.val y.val).trans' h1 ((le_prodLower x.val y.val) hz'w'))
    have h3 : ep.symm (Quotient.mk _ ⟨w, hw⟩) = Quotient.mk _ ⟨z', hz'⟩ :=
      ep.symm_apply_eq.mpr (transversalEquiv_apply (mem_greenHClass_self p) hz' hw hz'w).symm
    dsimp only [Equiv.trans_apply]
    rw [transversalEquiv_apply (x * y).mem z.property hw' hprod,
      transversalEquiv_apply x.mem z.property hw hzw, h3, transversalEquiv_apply y.mem hz' hw'
          hz'w']
  have heqv : IdempotentPoset.MaximalSubgroup e ≃* Equiv.Perm K :=
    { toFun := fun x ↦ ep.trans (transversalEquiv x.mem).symm
      invFun := fun σ ↦ ⟨diagramOfTransversalEquiv p p (σ⁻¹.trans ep), (htr_diag _).1⟩
      left_inv := fun x ↦ IdempotentPoset.MaximalSubgroup.ext <| by
        dsimp only; exact eq_of_greenH_of_transversalEquiv_eq (htr_diag _).1 x.mem <| by
          rw [(htr_diag _).2]; ext q; simp
      right_inv := fun σ ↦ by
        ext q; change (ep.trans (transversalEquiv (htr_diag (σ⁻¹.trans ep)).1).symm) q = σ q
        rw [(htr_diag _).2]; simp [Equiv.Perm.inv_def]
      map_mul' := fun x y ↦ by
        ext q; change (ep.trans (transversalEquiv (x * y).mem).symm) q =
          (ep.trans (transversalEquiv x.mem).symm * ep.trans (transversalEquiv y.mem).symm) q
        rw [htr_mul x y, Equiv.Perm.mul_apply]; simp }
  let _ : Fintype K := Fintype.ofFinite K
  have hr : Fintype.card K = p.rank := by
    rw [← Nat.card_eq_fintype_card, rank_eq_natCard_dom_quotKer]
  exact heqv.trans (permCongrMulEquiv (Fintype.equivFinOfCardEq hr))

end GreenRelations

/-! ### 4. Full Transformation Monoid Embedding (`la:Green_Tn`) -/

section TransformationEmbedding

variable {X : Type u}

/-- Canonical partition diagram `ofFun f : PartitionDiagram X` representing `f : X → X`. -/
def ofFun (f : X → X) : PartitionDiagram X := ⟨Setoid.ker (Sum.elim f id)⟩
lemma ofFun_def (f : X → X) : ofFun f = ⟨Setoid.ker (Sum.elim f id)⟩ := rfl
@[simp, grind =] theorem ofFun_rel_iff (f : X → X) (u v : X ⊕ X) :
    (ofFun f).Rel u v ↔ Sum.elim f id u = Sum.elim f id v := Iff.rfl
@[simp] theorem ofFun_id : ofFun (id : X → X) = 1 := rfl

theorem ofFun_mul (f g : X → X) : ofFun (g ∘ f) = ofFun f * ofFun g := by
  let P := prodGraphSetoid (ofFun f) (ofFun g)
  let η : Fin 3 × X → X := fun p ↦ match p.1 with | 0 => g (f p.2) | 1 => g p.2 | 2 => p.2
  have hle : P ≤ Setoid.ker η := by
    dsimp only [P]; rw [prodGraphSetoid_def]
    refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (x | y) (x' | y') h <;> exact congrArg g h
    · rintro (y | z) (y' | z') h <;> exact h
  apply ext_rel_iff.mpr; intro u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hconn : ∀ w : X ⊕ X, P (Sum.elim (0, ·) (2, ·) w) (2, Sum.elim (g ∘ f) id w) := by
      rintro (x | z)
      · exact P.trans' ((le_prodUpper (ofFun f) (ofFun g))
            (show (ofFun f).Rel (Sum.inl x) (Sum.inr (f x)) from rfl))
          ((le_prodLower (ofFun f) (ofFun g))
            (show (ofFun g).Rel (Sum.inl (f x)) (Sum.inr (g (f x))) from rfl))
      · exact P.refl' _
    exact P.trans' (hconn u) (h ▸ P.symm' (hconn v))
  · have h' := hle h
    have h02 : ∀ w : X ⊕ X, η (Sum.elim (0, ·) (2, ·) w) = Sum.elim (g ∘ f) id w := by
      rintro (x | z) <;> rfl
    change η _ = η _ at h'; rwa [h02 u, h02 v] at h'

/-- Canonical monoid homomorphism `(Function.End X)ᵐᵒᵖ →* PartitionDiagram X`. -/
def ofFunHom : (Function.End X)ᵐᵒᵖ →* PartitionDiagram X where
  toFun a := ofFun (a.unop : X → X)
  map_one' := ofFun_id
  map_mul' a b := ofFun_mul a.unop b.unop

@[simp, grind =] theorem ofFunHom_apply (a : (Function.End X)ᵐᵒᵖ) :
    ofFunHom a = ofFun (a.unop : X → X) := rfl

theorem ofFun_injective : Function.Injective (ofFun (X := X)) := fun f g h ↦ funext fun x ↦ by
  have hrel : (ofFun g).Rel (Sum.inl x) (Sum.inr (f x)) :=
    h ▸ (rfl : (ofFun f).Rel (Sum.inl x) (Sum.inr (f x)))
  exact hrel.symm

theorem ofFunHom_injective : Function.Injective (ofFunHom (X := X)) :=
  fun _ _ h ↦ MulOpposite.unop_injective (ofFun_injective h)

@[simp] theorem dom_ofFun (f : X → X) : (ofFun f).dom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ ⟨f x, rfl⟩
@[simp] theorem codom_ofFun (f : X → X) : (ofFun f).codom = Set.range f :=
  Set.ext fun _ ↦ ⟨fun ⟨x, h⟩ ↦ ⟨x, h⟩, fun ⟨x, h⟩ ↦ ⟨x, h⟩⟩
@[simp] theorem ker_ofFun (f : X → X) : (ofFun f).ker = Setoid.ker f := rfl
@[simp] theorem coker_ofFun (f : X → X) : (ofFun f).coker = ⊥ := rfl

@[simp] theorem rank_ofFun (f : X → X) : (ofFun f).rank = Nat.card (Set.range f) := by
  rw [rank_eq_natCard_codom_quotCoker, codom_ofFun, coker_ofFun]
  have hbot : (⊥ : Setoid X).comap (Subtype.val : Set.range f → X) = ⊥ :=
    Setoid.ext fun _ _ ↦ Subtype.ext_iff.symm
  rw [hbot]; exact Nat.card_congr Setoid.quotientBotEquiv

/-- Characterization of the image of `(Function.End X)ᵐᵒᵖ` inside `PartitionDiagram X`:
`a ∈ Set.range ofFun ↔ a.dom = Set.univ ∧ a.coker = ⊥`. -/
theorem mem_range_ofFun_iff {a : PartitionDiagram X} :
    a ∈ Set.range (ofFun (X := X)) ↔ a.dom = Set.univ ∧ a.coker = ⊥ := by
  classical
  refine ⟨?_, fun ⟨hdom, hcok⟩ ↦ ?_⟩
  · rintro ⟨f, rfl⟩; exact ⟨dom_ofFun f, coker_ofFun f⟩
  · have hmem : ∀ x : X, x ∈ a.dom := fun x ↦ hdom.symm ▸ trivial
    let f : X → X := fun x ↦ Classical.choose (hmem x)
    refine ⟨f, ext_rel_iff.mpr ?_⟩
    rintro (x₁ | y₁) (x₂ | y₂)
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hfx : f x₁ = f x₂ := h
        have h2 : a.Rel (Sum.inr (f x₁)) (Sum.inl x₂) := by
          rw [hfx]; exact a.rel_symm (Classical.choose_spec (hmem x₂))
        exact a.rel_trans (Classical.choose_spec (hmem x₁)) h2
      · exact (Setoid.ext_iff.mp hcok _ _).mp (a.rel_trans
          (a.rel_symm (Classical.choose_spec (hmem x₁)))
          (a.rel_trans h (Classical.choose_spec (hmem x₂))))
    · refine ⟨fun h ↦ ?_, fun h ↦ (Setoid.ext_iff.mp hcok _ _).mp
          (a.rel_trans (a.rel_symm (Classical.choose_spec (hmem x₁))) h)⟩
      have hfx : f x₁ = y₂ := h; exact hfx ▸ Classical.choose_spec (hmem x₁)
    · refine ⟨fun h ↦ ?_, fun h ↦ ((Setoid.ext_iff.mp hcok _ _).mp
          (a.rel_trans (a.rel_symm (Classical.choose_spec (hmem x₂))) (a.rel_symm h))).symm⟩
      have hfx : f x₂ = y₁ := h.symm; exact a.rel_symm (hfx ▸ Classical.choose_spec (hmem x₂))
    · refine ⟨fun h ↦ ?_, fun h ↦ (Setoid.ext_iff.mp hcok y₁ y₂).mp h⟩
      have hy : y₁ = y₂ := h; exact hy ▸ a.rel_refl _

theorem ofFun_mem_idempotents_iff {f : X → X} :
    ofFun f ∈ InverseSemigroup.idempotents (PartitionDiagram X) ↔ f ∘ f = f := by
  rw [InverseSemigroup.mem_idempotents_iff_isIdempotentElem, IsIdempotentElem, ← ofFun_mul]
  exact ⟨fun h ↦ ofFun_injective h, fun h ↦ congrArg ofFun h⟩

theorem ofFun_greenR_iff {f g : X → X} :
    GreenR (ofFun f) (ofFun g) ↔ Setoid.ker f = Setoid.ker g := by
  rw [greenR_iff, dom_ofFun, dom_ofFun, ker_ofFun, ker_ofFun]; simp only [true_and]

theorem ofFun_greenL_iff {f g : X → X} :
    GreenL (ofFun f) (ofFun g) ↔ Set.range f = Set.range g := by
  rw [greenL_iff, codom_ofFun, codom_ofFun, coker_ofFun, coker_ofFun]; simp only [and_true]

theorem ofFunHom_greenR_iff {a b : (Function.End X)ᵐᵒᵖ} :
    GreenR (ofFunHom a) (ofFunHom b) ↔ GreenR a b := by
  have h1 : GreenR (ofFunHom a) (ofFunHom b) ↔
      Setoid.ker (a.unop : X → X) = Setoid.ker (b.unop : X → X) := ofFun_greenR_iff
  have h2 : GreenR a b ↔ Setoid.ker (a.unop : X → X) = Setoid.ker (b.unop : X → X) := by
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_unop b, endOp_greenR_iff_ker_eq]; rfl
  exact h1.trans h2.symm

theorem ofFunHom_greenL_iff {a b : (Function.End X)ᵐᵒᵖ} :
    GreenL (ofFunHom a) (ofFunHom b) ↔ GreenL a b := by
  have h1 : GreenL (ofFunHom a) (ofFunHom b) ↔
      Set.range (a.unop : X → X) = Set.range (b.unop : X → X) := ofFun_greenL_iff
  have h2 : GreenL a b ↔ Set.range (a.unop : X → X) = Set.range (b.unop : X → X) := by
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_unop b, endOp_greenL_iff_range_eq]; rfl
  exact h1.trans h2.symm

/-- Characterization of `GreenD` in `(Function.End X)ᵐᵒᵖ` for finite `X`. -/
theorem endOp_greenD_iff [Finite X] {a b : (Function.End X)ᵐᵒᵖ} :
    GreenD a b ↔ Nat.card (Set.range a.unop) = Nat.card (Set.range b.unop) := by
  classical
  have hker_range : ∀ f : X → X, Nat.card (Quotient (Setoid.ker f)) = Nat.card (Set.range f) :=
    fun f ↦ Nat.card_congr <| Equiv.ofBijective
      (Quotient.lift (fun x ↦ (⟨f x, ⟨x, rfl⟩⟩ : Set.range f)) fun _ _ h ↦ Subtype.ext h)
      ⟨fun q₁ q₂ hq ↦ by induction q₁ using Quotient.inductionOn with | _ x₁ =>
          induction q₂ using Quotient.inductionOn with | _ x₂ =>
          exact Quotient.sound (congrArg Subtype.val hq),
        fun ⟨_, x, rfl⟩ ↦ ⟨Quotient.mk _ x, rfl⟩⟩
  let fa : X → X := a.unop; let fb : X → X := b.unop
  constructor
  · rintro ⟨c, hL, hR⟩
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_unop c, endOp_greenL_iff_range_eq] at hL
    rw [← MulOpposite.op_unop c, ← MulOpposite.op_unop b, endOp_greenR_iff_ker_eq] at hR
    change Nat.card (Set.range fa) = Nat.card (Set.range fb)
    rw [show Set.range fa = Set.range c.unop from hL, ← hker_range c.unop,
      show Setoid.ker c.unop = Setoid.ker fb from hR, hker_range fb]
  · intro hcard
    let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite (Quotient (Setoid.ker fb))
    let _ := Fintype.ofFinite (Set.range fa)
    have hcard' : Fintype.card (Quotient (Setoid.ker fb)) = Fintype.card (Set.range fa) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hker_range fb]; exact hcard.symm
    let e := Fintype.equivOfCardEq hcard'
    let c : Function.End X := fun x ↦ (e (Quotient.mk _ x)).val
    refine ⟨MulOpposite.op c, ?_, ?_⟩
    · rw [← MulOpposite.op_unop a, endOp_greenL_iff_range_eq]
      refine Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ (e (Quotient.mk _ x)).property⟩
      obtain ⟨q, hq⟩ := e.surjective ⟨y, ⟨x, hx⟩⟩; obtain ⟨x', hx'⟩ := Quotient.exists_rep q
      exact ⟨x', by change (e (Quotient.mk _ x')).val = y; rw [hx', hq]⟩
    · rw [← MulOpposite.op_unop b, endOp_greenR_iff_ker_eq]
      exact Setoid.ext fun x₁ x₂ ↦ ⟨fun h ↦ Quotient.exact (e.injective (Subtype.ext h)),
        fun h ↦ congrArg Subtype.val (congrArg e (Quotient.sound h))⟩

theorem ofFun_greenD_iff [Finite X] {f g : X → X} :
    GreenD (ofFun f) (ofFun g) ↔ Nat.card (Set.range f) = Nat.card (Set.range g) := by
  rw [greenD_iff, rank_ofFun, rank_ofFun]

theorem ofFunHom_greenD_iff [Finite X] {a b : (Function.End X)ᵐᵒᵖ} :
    GreenD (ofFunHom a) (ofFunHom b) ↔ GreenD a b := by
  have h1 : GreenD (ofFunHom a) (ofFunHom b) ↔
      Nat.card (Set.range a.unop) = Nat.card (Set.range b.unop) := ofFun_greenD_iff
  exact h1.trans endOp_greenD_iff.symm

/-- Every maximal subgroup `IdempotentPoset.MaximalSubgroup e` in `(Function.End X)ᵐᵒᵖ` (for
finite `X`) is isomorphic to `Equiv.Perm (Fin (Nat.card (Set.range e.val.unop)))`. -/
noncomputable def ofFunMaximalSubgroupMulEquivPerm [Fintype X]
    (e : IdempotentPoset (Function.End X)ᵐᵒᵖ) :
    IdempotentPoset.MaximalSubgroup e ≃* Equiv.Perm (Fin (Nat.card (Set.range e.val.unop))) := by
  let pe : IdempotentPoset (PartitionDiagram X) :=
    ⟨ofFunHom e.val, show ofFunHom e.val * ofFunHom e.val = ofFunHom e.val by
      rw [← map_mul, e.isIdempotent.eq]⟩
  have hmem : ∀ a ∈ greenHClass pe.val, a ∈ Set.range (ofFun (X := X)) := fun a ha ↦ by
    obtain ⟨hd, _, _, hck⟩ := greenH_iff.mp ha
    exact mem_range_ofFun_iff.mpr ⟨hd.trans (dom_ofFun _), hck.trans (coker_ofFun _)⟩
  let φ : IdempotentPoset.MaximalSubgroup e ≃* IdempotentPoset.MaximalSubgroup pe :=
    { toFun := fun x ↦ ⟨ofFunHom x.val, show GreenH (ofFunHom x.val) (ofFunHom e.val) from
        ⟨ofFunHom_greenL_iff.mpr x.mem.greenL, ofFunHom_greenR_iff.mpr x.mem.greenR⟩⟩
      invFun := fun y ↦ let f := Classical.choose (hmem y.val y.mem)
        let hf := Classical.choose_spec (hmem y.val y.mem)
        ⟨MulOpposite.op f, ⟨ofFunHom_greenL_iff.mp (by
            change GreenL (ofFun f) pe.val; rw [hf]; exact y.mem.greenL),
          ofFunHom_greenR_iff.mp (by
            change GreenR (ofFun f) pe.val; rw [hf]; exact y.mem.greenR)⟩⟩
      left_inv := fun x ↦ IdempotentPoset.MaximalSubgroup.ext <|
        MulOpposite.unop_injective (ofFun_injective (Classical.choose_spec (hmem (ofFunHom x.val)
          (show GreenH (ofFunHom x.val) (ofFunHom e.val) from
            ⟨ofFunHom_greenL_iff.mpr x.mem.greenL, ofFunHom_greenR_iff.mpr x.mem.greenR⟩))))
      right_inv := fun y ↦ IdempotentPoset.MaximalSubgroup.ext <|
        Classical.choose_spec (hmem y.val y.mem)
      map_mul' := fun x y ↦ IdempotentPoset.MaximalSubgroup.ext (map_mul ofFunHom x.val y.val) }
  have hr : pe.val.rank = Nat.card (Set.range e.val.unop) := rank_ofFun _
  exact (φ.trans (maximalSubgroupMulEquivPerm pe)).trans (permCongrMulEquiv (finCongr hr))

end TransformationEmbedding

/-! ### 5. `[Nontrivial]` Non-Vacuity and Separation Witnesses on `Fin 3` -/

section Witnesses

private def fin3Const0 : Fin 3 → Fin 3 := fun _ ↦ 0
private def fin3Const1 : Fin 3 → Fin 3 := fun _ ↦ 1
private def fin3Proj01 : Fin 3 → Fin 3 := fun i ↦ if i = 0 then 0 else 1

private lemma natCard_range_fin3Proj01 : Nat.card (Set.range fin3Proj01) = 2 := by
  refine (Nat.card_congr ⟨fun y ↦ if y.val = 0 then 0 else 1,
    fun i ↦ if i = 0 then ⟨0, ⟨0, rfl⟩⟩ else ⟨1, ⟨1, rfl⟩⟩,
    fun ⟨y, x, hx⟩ ↦ Subtype.ext (by fin_cases x <;> simp [fin3Proj01] at hx <;> simp [← hx]),
    fun i ↦ by fin_cases i <;> rfl⟩).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin 2))

theorem nontrivial_fin3 : Nontrivial (PartitionDiagram (Fin 3)) :=
  ⟨⟨ofFun fin3Const0, ofFun fin3Const1, fun h ↦
    absurd (congrFun (ofFun_injective h) 0) (by decide)⟩⟩

theorem exists_not_comm_fin3 : ∃ a b : PartitionDiagram (Fin 3), a * b ≠ b * a :=
  ⟨ofFun fin3Const0, ofFun fin3Const1, fun h ↦ by
    have h' := congrFun (ofFun_injective ((ofFun_mul _ _).trans (h.trans (ofFun_mul _ _).symm))) 0
    exact absurd h'.symm (by decide)⟩

theorem exists_greenR_not_greenL_fin3 :
    ∃ a b : PartitionDiagram (Fin 3), GreenR a b ∧ ¬ GreenL a b := by
  refine ⟨ofFun fin3Const0, ofFun fin3Const1, ofFun_greenR_iff.mpr ?_, fun hL ↦ ?_⟩
  · ext x y; simp [fin3Const0, fin3Const1]
  · rw [ofFun_greenL_iff] at hL
    obtain ⟨_, hw⟩ := (hL ▸ ⟨0, rfl⟩ : (0 : Fin 3) ∈ Set.range fin3Const1)
    exact absurd (show (1 : Fin 3) = 0 from hw) (by decide)

theorem exists_greenL_not_greenR_fin3 :
    ∃ a b : PartitionDiagram (Fin 3), GreenL a b ∧ ¬ GreenR a b := by
  refine ⟨star (ofFun fin3Const0), star (ofFun fin3Const1), ?_, fun hR ↦ ?_⟩
  · rw [greenL_iff, codom_star, codom_star, coker_star, coker_star, dom_ofFun, dom_ofFun,
      ker_ofFun, ker_ofFun]
    exact ⟨rfl, Setoid.ext fun _ _ ↦ by simp [fin3Const0, fin3Const1]⟩
  · rw [greenR_iff, dom_star, dom_star, codom_ofFun, codom_ofFun] at hR
    obtain ⟨_, hw⟩ := (hR.1 ▸ ⟨0, rfl⟩ : (0 : Fin 3) ∈ Set.range fin3Const1)
    exact absurd (show (1 : Fin 3) = 0 from hw) (by decide)

theorem exists_greenD_not_greenR_not_greenL_fin3 :
    ∃ a b : PartitionDiagram (Fin 3), GreenD a b ∧ ¬ GreenR a b ∧ ¬ GreenL a b := by
  let g : Fin 3 → Fin 3 := fun i ↦ if i = 2 then 2 else 1
  have hrg : Nat.card (Set.range g) = 2 := by
    refine (Nat.card_congr ⟨fun y ↦ if y.val = 1 then 0 else 1,
      fun i ↦ if i = 0 then ⟨1, ⟨0, rfl⟩⟩ else ⟨2, ⟨2, rfl⟩⟩,
      fun ⟨y, x, hx⟩ ↦ Subtype.ext (by fin_cases x <;> simp [g] at hx <;> simp [← hx]),
      fun i ↦ by fin_cases i <;> rfl⟩).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin 2))
  refine ⟨ofFun fin3Proj01, ofFun g, ofFun_greenD_iff.mpr (natCard_range_fin3Proj01.trans hrg.symm),
    fun hR ↦ ?_, fun hL ↦ ?_⟩
  · exact absurd (show g 1 = g 2 from (Setoid.ext_iff.mp (ofFun_greenR_iff.mp hR) 1 2).mp rfl)
      (by decide)
  · rw [ofFun_greenL_iff] at hL
    obtain ⟨i, hi⟩ := (hL ▸ ⟨0, rfl⟩ : (0 : Fin 3) ∈ Set.range g)
    fin_cases i <;> exact absurd hi (by decide)

/-- Sharpness witness for `greenRLE_iff`: the third condition outside `b.dom` cannot be omitted. -/
theorem exists_greenRLE_sharpness_fin3 :
    ∃ a b : PartitionDiagram (Fin 3), a.dom ⊆ b.dom ∧ b.ker ≤ a.ker ∧ ¬ GreenRLE a b := by
  refine ⟨⟨Setoid.ker (Sum.elim (fun _ : Fin 3 ↦ true) (fun _ : Fin 3 ↦ false))⟩, ⟨⊥⟩,
    fun _ ⟨_, h⟩ ↦ False.elim (Bool.noConfusion h), fun _ _ h ↦ by rw [Sum.inl.inj h], fun hR ↦ ?_⟩
  exact absurd (show (0 : Fin 3) = 1 from Sum.inl.inj
    ((greenRLE_iff.mp hR).2.2 (x := 0) (y := 1) (fun ⟨_, h⟩ ↦ by cases h) rfl)) (by decide)

/-- Witness of a rank-2 idempotent in `PartitionDiagram (Fin 3)` that is not a projection. -/
theorem exists_rank_two_idempotent_not_mem_projections_fin3 :
    ∃ e : PartitionDiagram (Fin 3), IsIdempotentElem e ∧ e.rank = 2 ∧
      e ∉ RegularStarSemigroup.projections (PartitionDiagram (Fin 3)) := by
  have hff : fin3Proj01 ∘ fin3Proj01 = fin3Proj01 := funext fun i ↦ by fin_cases i <;> rfl
  refine ⟨ofFun fin3Proj01,
    InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp (ofFun_mem_idempotents_iff.mpr hff),
    by rw [rank_ofFun, natCard_range_fin3Proj01], fun hp ↦ ?_⟩
  have h12 : (1 : Fin 3) = 2 :=
    (Setoid.ext_iff.mp (mem_projections_iff.mp hp).1 1 2).mp rfl
  exact absurd h12 (by decide)

end Witnesses

end PartitionDiagram

end Semigroup
