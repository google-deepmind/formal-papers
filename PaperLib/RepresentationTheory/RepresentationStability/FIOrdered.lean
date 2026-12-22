module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fin.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Sym.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.Sym.Card

/-!
# Color-Ordered Finite Injections and $\mathrm{FI}_{d,o}$-Spaces

The skeletal category $\mathrm{FI}_{d,o}$ of finite ordinals and $d$-colored injections equipped
with a linear ordering on each color class of the complement, together with topological
$\mathrm{FI}_{d,o}$-spaces and their construction from permutation-equivariant commuting
insertion maps.

## Main declarations

* `FIOrderedHom`, `extendPerm`, `insertAtPerm`, `FIOrderedHom.id`, `FIOrderedHom.comp`,
  `FIOrderedHom.color`, `FIOrderedHom.orderPos`, `FIOrderedHom.ofPerm`,
  `FIOrderedHom.equivPerm`, `FIOrderedHom.insertStep`, `FIOrderedHom.insertAt`,
  `FIOrderedHom.succAbovePre`, `FIOrderedHom.insertStep_comp_ofPerm`,
  `FIOrderedHom.swap_insertStep_comp_insertStep`, `FIOrderedHom.insertAt_comp_insertAt_comm`,
  `FIOrderedHom.ofPerm_comp_insertAt`: morphisms of $\mathrm{FI}_{d,o}$ and fundamental relations.
* `FIOrderedHom.equivPermWeakComp`, `FIOrderedHom.instFintype`, `FIOrderedHom.card_fiOrderedHom`,
  `FIOrderedHom.card_fiOrderedHom_of_lt`, `FIOrderedHom.insertStepChain`,
  `FIOrderedHom.exists_factor_insertStep`, `FIOrderedHom.exists_eq_ofPerm_comp_insertStep_chain`,
  `FIOrderedHom.peelLast`, `FIOrderedHom.insertAt_comp_peelLast`,
  `FIOrderedHom.exists_insertAt_comp`, `FIOrderedHom.insertAt_comp_injective`,
  `FIOrderedHom.peelLast_peelLast_comm`, `FIOrderedHom.MonoFIOrderedHom`,
  `FIOrderedHom.factorMonoRight`, `FIOrderedHom.equivMonoProdPerm`: normal form, cardinality
  formula, right-permutation factorization, and step factorization.
* `FIOrderedSpace`, `FIOrderedSpace.ofInsertionMaps`, `FIOrderedSpace.ofInsertionMaps_obj`,
  `FIOrderedSpace.ofInsertionMaps_map_ofPerm`, `FIOrderedSpace.ofInsertionMaps_map_insertAt`,
  `FIOrderedSpace.ofInsertionMaps_map_insertStep`: topological $\mathrm{FI}_{d,o}$-spaces and
  construction from permutation-equivariant commuting insertion maps.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v

namespace RepresentationStability

/-! ### Morphisms of $\mathrm{FI}_{d,o}$ -/

/-- A morphism in the skeletal category $\mathrm{FI}_{d,o}$ from $\mathrm{Fin}\,m$ to
$\mathrm{Fin}\,n$: an injection `emb : Fin m ↪ Fin n` together with $d$ pairwise disjoint
duplicate-free lists partitioning $\mathrm{Fin}\,n \setminus \mathrm{im}(\mathrm{emb})$. -/
@[ext] structure FIOrderedHom (d : ℕ) (m n : ℕ) : Type where
  /-- The underlying injection $\mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n$. -/
  emb : Fin m ↪ Fin n
  /-- For each color $j \in \mathrm{Fin}\,d$, the ordered list of elements in the complement
  assigned color $j$. -/
  colList : Fin d → List (Fin n)
  /-- Each color list has no duplicate elements. -/
  colList_nodup : ∀ j, (colList j).Nodup
  /-- No element of any color list lies in the image of `emb`. -/
  disjoint_range : ∀ j x, x ∈ colList j → x ∉ Set.range emb
  /-- Distinct color lists are disjoint. -/
  disjoint_colors : ∀ {j l}, j ≠ l → ∀ x, x ∈ colList j → x ∉ colList l
  /-- Every element outside the image of `emb` appears in some color list. -/
  cover : ∀ x, x ∉ Set.range emb → ∃ j, x ∈ colList j

/-- Extending a permutation $\sigma \in \mathfrak{S}_n$ to $\mathfrak{S}_{n+1}$ by fixing
`Fin.last n`. -/
def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)

@[simp, grind =] lemma extendPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm σ i.castSucc = (σ i).castSucc := by simp [extendPerm]

@[simp, grind =] lemma extendPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPerm σ (Fin.last n) = Fin.last n := by simp [extendPerm]

@[simp, grind =] lemma extendPerm_one (n : ℕ) : extendPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

@[simp, grind =] lemma extendPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    extendPerm (σ * τ) = extendPerm σ * extendPerm τ := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- The permutation in $\mathfrak{S}_{n+1}$ sending `Fin.last n` to `i` and `k.castSucc` to
`i.succAbove k`. -/
def insertAtPerm {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases i i.succAbove
  invFun x := if h : x = i then Fin.last n else ((finSuccAboveEquiv i).symm ⟨x, h⟩).castSucc
  left_inv x := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) x
    · simp
    · simp only [Fin.lastCases_castSucc, Fin.succAbove_ne i k, ↓reduceDIte]
      have h : (finSuccAboveEquiv i).symm ⟨i.succAbove k, Fin.succAbove_ne i k⟩ = k :=
        (finSuccAboveEquiv i).symm_apply_apply k
      rw [h]
  right_inv x := by
    by_cases h : x = i
    · subst h; simp
    · simp only [h, ↓reduceDIte, Fin.lastCases_castSucc]
      exact congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨x, h⟩)

@[simp, grind =] lemma insertAtPerm_last {n : ℕ} (i : Fin (n + 1)) :
    insertAtPerm i (Fin.last n) = i := by simp [insertAtPerm]

@[simp, grind =] lemma insertAtPerm_castSucc {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    insertAtPerm i k.castSucc = i.succAbove k := by simp [insertAtPerm]

@[simp, grind =] lemma insertAtPerm_eq_one_of_last (n : ℕ) :
    insertAtPerm (Fin.last n) = 1 := by
  ext x; refine Fin.lastCases ?_ (fun k ↦ ?_) x <;> simp [Fin.succAbove_last]

/-- Every permutation fixing `Fin.last n` is the extension `extendPerm τ` of a permutation
$\tau \in \mathfrak{S}_n$. -/
lemma exists_extendPerm_of_fix_last {n : ℕ} {ρ : Equiv.Perm (Fin (n + 1))}
    (h : ρ (Fin.last n) = Fin.last n) :
    ∃ τ : Equiv.Perm (Fin n), extendPerm τ = ρ := by
  have hne : ∀ k : Fin n, ρ k.castSucc ≠ Fin.last n := fun k hk ↦
    Fin.castSucc_ne_last k (ρ.injective (hk.trans h.symm))
  have hsymm : ρ.symm (Fin.last n) = Fin.last n := ρ.symm_apply_eq.mpr h.symm
  have hne' : ∀ k : Fin n, ρ.symm k.castSucc ≠ Fin.last n := fun k hk ↦
    Fin.castSucc_ne_last k (ρ.symm.injective (hk.trans hsymm.symm))
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun k ↦ (ρ k.castSucc).castPred (hne k)
      invFun := fun k ↦ (ρ.symm k.castSucc).castPred (hne' k)
      left_inv := fun k ↦ by
        apply Fin.castSucc_injective; simp [Fin.castSucc_castPred]
      right_inv := fun k ↦ by
        apply Fin.castSucc_injective; simp [Fin.castSucc_castPred] }
  refine ⟨τ, ?_⟩
  ext x; refine Fin.lastCases ?_ (fun k ↦ ?_) x
  · simp [h]
  · simp [τ, Fin.castSucc_castPred]

/-- Moving a permutation $\sigma \in \mathfrak{S}_{n+1}$ past `insertAtPerm i` shifts the inserted
position to $\sigma(i)$ up to an extended permutation `extendPerm τ`. -/
lemma exists_mul_insertAtPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n), σ * insertAtPerm i = insertAtPerm (σ i) * extendPerm τ := by
  let ρ : Equiv.Perm (Fin (n + 1)) := (insertAtPerm (σ i))⁻¹ * σ * insertAtPerm i
  have hfix : ρ (Fin.last n) = Fin.last n := by
    simp only [ρ, Equiv.Perm.mul_apply, insertAtPerm_last]
    exact (insertAtPerm (σ i)).symm_apply_eq.mpr (insertAtPerm_last (σ i)).symm
  obtain ⟨τ, hτ⟩ := exists_extendPerm_of_fix_last hfix
  refine ⟨τ, ?_⟩
  rw [hτ]; simp [ρ, mul_assoc]

namespace FIOrderedHom

section Basic
variable {d k m n l : ℕ}

lemma ext_of_eq {f g : FIOrderedHom d m n} (h₁ : f.emb = g.emb) (h₂ : f.colList = g.colList) :
    f = g := by cases f; cases g; simp only [mk.injEq]; exact ⟨h₁, h₂⟩

lemma le_of_hom (f : FIOrderedHom d m n) : m ≤ n := Fin.le_of_embedding f.emb

/-- The identity morphism on $\mathrm{Fin}\,n$ in $\mathrm{FI}_{d,o}$. -/
def id (d n : ℕ) : FIOrderedHom d n n where
  emb := Function.Embedding.refl (Fin n)
  colList _ := []
  colList_nodup _ := List.nodup_nil
  disjoint_range _ _ hx := (List.not_mem_nil hx).elim
  disjoint_colors _ _ hx := (List.not_mem_nil hx).elim
  cover x hx := (hx ⟨x, rfl⟩).elim

/-- Composition of morphisms in $\mathrm{FI}_{d,o}$: `g.comp f` has injection `f.emb.trans g.emb`
and color-$j$ list `(f.colList j).map g.emb ++ g.colList j`. -/
def comp (g : FIOrderedHom d m n) (f : FIOrderedHom d k m) : FIOrderedHom d k n where
  emb := f.emb.trans g.emb
  colList j := (f.colList j).map g.emb ++ g.colList j
  colList_nodup j := List.nodup_append.mpr
    ⟨(f.colList_nodup j).map g.emb.injective, g.colList_nodup j, fun _ ha _ hb h ↦ by
      subst h; obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      exact g.disjoint_range j (g.emb y) hb ⟨y, rfl⟩⟩
  disjoint_range j x hx hmem := by
    obtain ⟨i, hi⟩ := hmem
    subst hi; rcases List.mem_append.mp hx with h₁ | h₂
    · obtain ⟨y, hy, heq⟩ := List.mem_map.mp h₁
      exact f.disjoint_range j y hy ⟨i, (g.emb.injective heq).symm⟩
    · exact g.disjoint_range j (g.emb (f.emb i)) h₂ ⟨f.emb i, rfl⟩
  disjoint_colors {j₁ j₂} hne x hx₁ hx₂ := by
    rcases List.mem_append.mp hx₁ with h₁ | h₁ <;> rcases List.mem_append.mp hx₂ with h₂ | h₂
    · obtain ⟨y₁, hy₁, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨y₂, hy₂, heq⟩ := List.mem_map.mp h₂
      exact f.disjoint_colors hne y₁ hy₁ (g.emb.injective heq.symm ▸ hy₂)
    · obtain ⟨y₁, _, rfl⟩ := List.mem_map.mp h₁; exact g.disjoint_range j₂ _ h₂ ⟨y₁, rfl⟩
    · obtain ⟨y₂, _, rfl⟩ := List.mem_map.mp h₂; exact g.disjoint_range j₁ _ h₁ ⟨y₂, rfl⟩
    · exact g.disjoint_colors hne x h₁ h₂
  cover x hx := by
    by_cases hgx : x ∈ Set.range g.emb
    · obtain ⟨y, rfl⟩ := hgx
      obtain ⟨j, hj⟩ := f.cover y fun ⟨i, hi⟩ ↦ hx ⟨i, by simp [hi]⟩
      exact ⟨j, List.mem_append_left _ (List.mem_map.mpr ⟨y, hj, rfl⟩)⟩
    · obtain ⟨j, hj⟩ := g.cover x hgx; exact ⟨j, List.mem_append_right _ hj⟩

@[simp, grind =] lemma id_emb (d n : ℕ) : (id d n).emb = Function.Embedding.refl (Fin n) := rfl

@[simp, grind =] lemma id_colList (d n : ℕ) (j : Fin d) : (id d n).colList j = [] := rfl

@[simp, grind =] lemma comp_emb (g : FIOrderedHom d m n) (f : FIOrderedHom d k m) :
    (g.comp f).emb = f.emb.trans g.emb := rfl

@[simp, grind =] lemma comp_colList (g : FIOrderedHom d m n) (f : FIOrderedHom d k m) (j : Fin d) :
    (g.comp f).colList j = (f.colList j).map g.emb ++ g.colList j := rfl

@[simp, grind =] lemma id_comp (f : FIOrderedHom d m n) : (id d n).comp f = f :=
  ext_of_eq (by ext i; rfl) (funext fun j ↦ by
    change (f.colList j).map _root_.id ++ [] = f.colList j; simp)

@[simp, grind =] lemma comp_id (f : FIOrderedHom d m n) : f.comp (id d m) = f :=
  ext_of_eq (by ext i; rfl) (funext fun _ ↦ by simp)

@[simp, grind =] lemma comp_assoc (h : FIOrderedHom d n l) (g : FIOrderedHom d m n)
    (f : FIOrderedHom d k m) : (h.comp g).comp f = h.comp (g.comp f) :=
  ext_of_eq (by ext i; rfl) (funext fun _ ↦ by
    simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc])

/-- The unique color assigned to an element `x ∉ Set.range f.emb` by `f`. -/
noncomputable def color (f : FIOrderedHom d m n) (x : Fin n) (hx : x ∉ Set.range f.emb) : Fin d :=
  (f.cover x hx).choose

lemma mem_colList_color (f : FIOrderedHom d m n) (x : Fin n) (hx : x ∉ Set.range f.emb) :
    x ∈ f.colList (f.color x hx) := (f.cover x hx).choose_spec

lemma color_eq_of_mem (f : FIOrderedHom d m n) {j : Fin d} {x : Fin n} (hx : x ∈ f.colList j) :
    f.color x (f.disjoint_range j x hx) = j :=
  by_contra fun hne ↦ f.disjoint_colors hne x (f.mem_colList_color x _) hx

/-- The $0$-based position of `x ∉ Set.range f.emb` within its color list. -/
noncomputable def orderPos (f : FIOrderedHom d m n) (x : Fin n) (hx : x ∉ Set.range f.emb) : ℕ :=
  (f.colList (f.color x hx)).idxOf x

lemma orderPos_lt_length (f : FIOrderedHom d m n) (x : Fin n) (hx : x ∉ Set.range f.emb) :
    f.orderPos x hx < (f.colList (f.color x hx)).length :=
  List.idxOf_lt_length_of_mem (f.mem_colList_color x hx)

lemma getElem_colList_orderPos (f : FIOrderedHom d m n) (x : Fin n) (hx : x ∉ Set.range f.emb) :
    (f.colList (f.color x hx))[f.orderPos x hx]'(f.orderPos_lt_length x hx) = x :=
  List.getElem_idxOf (f.orderPos_lt_length x hx)

/-- The permutation morphism in $\mathrm{FI}_{d,o}$ corresponding to $\sigma \in \mathfrak{S}_n$. -/
def ofPerm (d : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : FIOrderedHom d n n where
  emb := σ.toEmbedding
  colList _ := []
  colList_nodup _ := List.nodup_nil
  disjoint_range _ _ hx := (List.not_mem_nil hx).elim
  disjoint_colors _ _ hx := (List.not_mem_nil hx).elim
  cover x hx := (hx ⟨σ.symm x, by simp⟩).elim

@[simp, grind =] lemma ofPerm_emb (d : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofPerm d σ).emb = σ.toEmbedding := rfl

@[simp, grind =] lemma ofPerm_colList (d : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin d) :
    (ofPerm d σ).colList j = [] := rfl

@[simp, grind =] lemma ofPerm_one (d n : ℕ) : ofPerm d (1 : Equiv.Perm (Fin n)) = id d n :=
  ext_of_eq (by ext i; rfl) rfl

@[simp, grind =] lemma ofPerm_mul (d : ℕ) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ofPerm d (σ * τ) = (ofPerm d σ).comp (ofPerm d τ) :=
  ext_of_eq (by ext i; rfl) (funext fun _ ↦ by simp)

/-- Equivalence between endomorphisms $\mathrm{Hom}_{\mathrm{FI}_{d,o}}([n], [n])$ and
$\mathfrak{S}_n$. -/
noncomputable def equivPerm (d n : ℕ) : FIOrderedHom d n n ≃ Equiv.Perm (Fin n) where
  toFun f := Equiv.ofBijective f.emb (Finite.injective_iff_bijective.mp f.emb.injective)
  invFun σ := ofPerm d σ
  left_inv f := ext_of_eq (by ext i; rfl) (funext fun j ↦
    (List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦
      f.disjoint_range j x hx ((Finite.injective_iff_bijective.mp f.emb.injective).2 x)).symm)
  right_inv σ := by ext i; rfl

@[simp, grind =] lemma equivPerm_ofPerm (d : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    equivPerm d n (ofPerm d σ) = σ := by ext i; rfl

@[simp, grind =] lemma equivPerm_symm (d : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (equivPerm d n).symm σ = ofPerm d σ := rfl

/-- Standard one-step insertion morphism $[n] \to [n+1]$ using `Fin.castSuccEmb` with `Fin.last n`
assigned color `j`. -/
def insertStep {d : ℕ} (n : ℕ) (j : Fin d) : FIOrderedHom d n (n + 1) where
  emb := Fin.castSuccEmb
  colList l := if l = j then [Fin.last n] else []
  colList_nodup l := by split_ifs <;> simp
  disjoint_range l x hx hmem := by
    obtain ⟨i, hi⟩ := hmem
    split_ifs at hx with h
    · rw [List.mem_singleton] at hx; rw [hx] at hi; exact Fin.castSucc_ne_last i hi
    · exact List.not_mem_nil hx
  disjoint_colors {l₁ l₂} hne x hx₁ hx₂ := by
    split_ifs at hx₁ hx₂ with h₁ h₂ h₂
    · exact hne (h₁.trans h₂.symm)
    · exact List.not_mem_nil hx₂
    · exact List.not_mem_nil hx₁
    · exact List.not_mem_nil hx₁
  cover x hx := ⟨j, by
    simp only [↓reduceIte, List.mem_singleton]
    by_contra hne; exact hx ⟨x.castPred hne, by simp⟩⟩

@[simp, grind =] lemma insertStep_emb {d : ℕ} (n : ℕ) (j : Fin d) :
    (insertStep (d := d) n j).emb = Fin.castSuccEmb := rfl

@[simp, grind =] lemma insertStep_colList {d : ℕ} (n : ℕ) (j l : Fin d) :
    (insertStep (d := d) n j).colList l = if l = j then [Fin.last n] else [] := rfl

/-- One-step insertion morphism $[n] \to [n+1]$ using `Fin.succAboveEmb i` with element `i`
assigned color `j`. -/
def insertAt {d : ℕ} (n : ℕ) (i : Fin (n + 1)) (j : Fin d) : FIOrderedHom d n (n + 1) where
  emb := Fin.succAboveEmb i
  colList l := if l = j then [i] else []
  colList_nodup l := by split_ifs <;> simp
  disjoint_range l x hx hmem := by
    obtain ⟨k, hk⟩ := hmem
    split_ifs at hx with h
    · rw [List.mem_singleton] at hx; rw [hx] at hk; exact Fin.succAbove_ne i k hk
    · exact List.not_mem_nil hx
  disjoint_colors {l₁ l₂} hne x hx₁ hx₂ := by
    split_ifs at hx₁ hx₂ with h₁ h₂ h₂
    · exact hne (h₁.trans h₂.symm)
    · exact List.not_mem_nil hx₂
    · exact List.not_mem_nil hx₁
    · exact List.not_mem_nil hx₁
  cover x hx := ⟨j, by
    simp only [↓reduceIte, List.mem_singleton]
    by_contra hne; obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne; exact hx ⟨k, hk⟩⟩

@[simp, grind =] lemma insertAt_emb {d : ℕ} (n : ℕ) (i : Fin (n + 1)) (j : Fin d) :
    (insertAt (d := d) n i j).emb = Fin.succAboveEmb i := rfl

@[simp, grind =] lemma insertAt_colList {d : ℕ} (n : ℕ) (i : Fin (n + 1)) (j l : Fin d) :
    (insertAt (d := d) n i j).colList l = if l = j then [i] else [] := rfl

@[simp, grind =] lemma insertAt_last {d : ℕ} (n : ℕ) (j : Fin d) :
    insertAt n (Fin.last n) j = insertStep n j :=
  ext_of_eq (by ext k; simp [Fin.succAbove_last]) rfl

lemma insertStep_comp_ofPerm {d n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin d) :
    (insertStep (d := d) n j).comp (ofPerm d σ) =
      (ofPerm d (extendPerm σ)).comp (insertStep n j) :=
  ext_of_eq (by ext k; simp) (funext fun l ↦ by
    simp only [comp_colList, ofPerm_colList, insertStep_colList, ofPerm_emb,
      List.map_nil, List.nil_append, List.append_nil]; split_ifs <;> simp)

lemma insertAt_eq_ofPerm_comp_insertStep {d : ℕ} (n : ℕ) (i : Fin (n + 1)) (j : Fin d) :
    insertAt (d := d) n i j = (ofPerm d (insertAtPerm i)).comp (insertStep n j) :=
  ext_of_eq (by ext k; simp) (funext fun l ↦ by
    simp only [comp_colList, insertStep_colList, ofPerm_colList, ofPerm_emb, List.append_nil]
    by_cases h : l = j <;> simp [h])

/-- Moving a permutation $\sigma \in \mathfrak{S}_{n+1}$ past `insertAt n i j` gives
`insertAt n (σ i) j` composed with a permutation in $\mathfrak{S}_n$. -/
lemma ofPerm_comp_insertAt {d n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) (j : Fin d) :
    ∃ τ : Equiv.Perm (Fin n),
      (ofPerm d σ).comp (insertAt n i j) = (insertAt n (σ i) j).comp (ofPerm d τ) := by
  obtain ⟨τ, hτ⟩ := exists_mul_insertAtPerm σ i
  refine ⟨τ, ?_⟩
  rw [insertAt_eq_ofPerm_comp_insertStep, ← comp_assoc, ← ofPerm_mul, hτ, ofPerm_mul,
    comp_assoc, ← insertStep_comp_ofPerm, ← comp_assoc, ← insertAt_eq_ofPerm_comp_insertStep]

lemma swap_insertStep_comp_insertStep {d n : ℕ} {j l : Fin d} (hjl : j ≠ l) :
    (ofPerm d (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).comp
        ((insertStep (n + 1) l).comp (insertStep n j)) =
      (insertStep (n + 1) j).comp (insertStep n l) :=
  ext_of_eq (by
    ext k
    simp only [comp_emb, ofPerm_emb, insertStep_emb, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Fin.castSuccEmb_apply]
    exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ Fin.castSucc_ne_last k (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)))
    (funext fun c ↦ by
      simp only [comp_colList, ofPerm_colList, insertStep_colList, ofPerm_emb, insertStep_emb,
        List.append_nil, List.map_append]
      split_ifs with h₁ h₂ h₂
      · exact (hjl (h₁.symm.trans h₂)).elim
      · simp
      · simp
      · simp)

/-- Preimage of `i₁` under `Fin.succAbove i₂` for distinct `i₁ ≠ i₂ : Fin (n + 2)`. -/
def succAbovePre {n : ℕ} {i₁ i₂ : Fin (n + 2)} (h : i₁ ≠ i₂) : Fin (n + 1) :=
  (finSuccAboveEquiv i₂).symm ⟨i₁, h⟩

@[simp, grind =] lemma succAbove_succAbovePre {n : ℕ} {i₁ i₂ : Fin (n + 2)} (h : i₁ ≠ i₂) :
    i₂.succAbove (succAbovePre h) = i₁ :=
  congrArg Subtype.val ((finSuccAboveEquiv i₂).apply_symm_apply ⟨i₁, h⟩)

/-- For distinct `i₁ ≠ i₂ : Fin (n + 2)` and distinct `j₁ ≠ j₂ : Fin d`, inserting `j₁` at `i₁` and
`j₂` at `i₂` commutes in $\mathrm{FI}_{d,o}$. -/
lemma insertAt_comp_insertAt_comm {d n : ℕ} {i₁ i₂ : Fin (n + 2)} {j₁ j₂ : Fin d}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    (insertAt (n + 1) i₂ j₂).comp (insertAt n (succAbovePre hi) j₁) =
      (insertAt (n + 1) i₁ j₁).comp (insertAt n (succAbovePre hi.symm) j₂) := by
  apply ext_of_eq
  · ext k
    simp only [comp_emb, insertAt_emb, Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
    set p : Fin (n + 1) := succAbovePre hi
    set q : Fin (n + 1) := succAbovePre hi.symm
    have h1 : i₂.succAbove p = i₁ := succAbove_succAbovePre hi
    have h2 : i₁.succAbove q = i₂ := succAbove_succAbovePre hi.symm
    have h3 : p.predAbove i₂ = q := Fin.succAbove_right_injective (p := i₁) (by
      rw [h2, ← h1]; exact Fin.succAbove_succAbove_predAbove i₂ p)
    exact congrArg Fin.val (by
      rw [← h3, ← h1]; exact (Fin.succAbove_succAbove_succAbove_predAbove i₂ p k).symm)
  · funext c
    simp only [comp_colList, insertAt_colList, insertAt_emb]
    split_ifs with h₁ h₂ h₂
    · exact (hj (h₁.symm.trans h₂)).elim
    · simp
    · simp
    · simp

end Basic

/-! ### Normal Form, Factorization, Fintype, and Cardinality -/

section NormalForm
variable {d m n : ℕ}

/-- Concatenation of `f.emb` followed by `f.colList 0`, ..., `f.colList (d - 1)`. -/
def fullList (f : FIOrderedHom d m n) : List (Fin n) :=
  List.ofFn f.emb ++ (List.finRange d).flatMap f.colList

private lemma sum_map_finRange {α : Type*} [AddCommMonoid α] (d : ℕ) (g : Fin d → α) :
    ((List.finRange d).map g).sum = ∑ j : Fin d, g j := rfl

lemma nodup_fullList (f : FIOrderedHom d m n) : f.fullList.Nodup := by
  rw [fullList, List.nodup_append]
  refine ⟨List.nodup_ofFn.mpr f.emb.injective, ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [List.nodup_flatMap]
    exact ⟨fun j _ ↦ f.colList_nodup j,
      (List.nodup_finRange d).imp fun {_ _} hjl x hxj hxl ↦ f.disjoint_colors hjl x hxj hxl⟩
  · subst hxy; obtain ⟨j, _, hxj⟩ := List.mem_flatMap.mp hy
    exact f.disjoint_range j x hxj (List.mem_ofFn.mp hx)

lemma mem_fullList (f : FIOrderedHom d m n) (x : Fin n) : x ∈ f.fullList := by
  rw [fullList, List.mem_append]
  by_cases hx : x ∈ Set.range f.emb
  · exact Or.inl (List.mem_ofFn.mpr hx)
  · obtain ⟨j, hj⟩ := f.cover x hx; exact Or.inr (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hj⟩)

lemma length_fullList (f : FIOrderedHom d m n) : f.fullList.length = n := by
  have hperm : f.fullList.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup f.nodup_fullList (List.nodup_finRange n)).mpr
      fun x ↦ ⟨fun _ ↦ List.mem_finRange x, fun _ ↦ f.mem_fullList x⟩
  rw [hperm.length_eq, List.length_finRange]

lemma sum_length_colList (f : FIOrderedHom d m n) :
    ∑ j : Fin d, (f.colList j).length = n - m := by
  have hlen := f.length_fullList
  rw [fullList, List.length_append, List.length_ofFn, List.length_flatMap, sum_map_finRange] at hlen
  omega

/-- Canonical permutation $\sigma \in \mathfrak{S}_n$ enumerating `f.fullList`. -/
noncomputable def toPerm (f : FIOrderedHom d m n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n ↦ f.fullList[i.val]'(f.length_fullList.symm ▸ i.isLt)) <|
    Finite.injective_iff_bijective.mp fun _ _ h ↦
      Fin.ext ((List.Nodup.getElem_inj_iff f.nodup_fullList).mp h)

lemma toPerm_apply (f : FIOrderedHom d m n) (i : Fin n) :
    f.toPerm i = f.fullList[i.val]'(f.length_fullList.symm ▸ i.isLt) := rfl

lemma toPerm_castLE (f : FIOrderedHom d m n) (i : Fin m) :
    f.toPerm (Fin.castLE f.le_of_hom i) = f.emb i := by
  rw [toPerm_apply]
  have hi : i.val < (List.ofFn f.emb).length := by simp
  simp only [fullList, Fin.val_castLE, List.getElem_append_left hi, List.getElem_ofFn]

/-- The weak $d$-composition of `n - m` recording the lengths of `f.colList j`. -/
def colLen (f : FIOrderedHom d m n) : Fin d → ℕ := fun j ↦ (f.colList j).length

private lemma sum_filter_lt_add_le {d : ℕ} (a : Fin d → ℕ) (j : Fin d) :
    a j + ∑ l ∈ Finset.univ.filter (· < j), a l ≤ ∑ l : Fin d, a l := by
  rw [← Finset.sum_insert (f := a) (a := j) (by simp)]
  exact Finset.sum_le_sum_of_subset (fun _ _ ↦ Finset.mem_univ _)

private lemma exists_interval_of_lt_sum {d m : ℕ} (a : Fin d → ℕ) {v : ℕ}
    (hlo : m ≤ v) (hhi : v < m + ∑ j : Fin d, a j) :
    ∃ j : Fin d, m + ∑ l ∈ Finset.univ.filter (· < j), a l ≤ v ∧
      v < m + ∑ l ∈ Finset.univ.filter (· < j), a l + a j := by
  let off : Fin d → ℕ := fun j ↦ m + ∑ l ∈ Finset.univ.filter (· < j), a l
  have hstep : ∀ k (hk : k ≤ d), (∀ j : Fin d, j.val < k → off j + a j ≤ v) →
      m + ∑ l ∈ Finset.univ.filter (fun l : Fin d ↦ l.val < k), a l ≤ v := by
    intro k; induction k with
    | zero => intro _ _; simp [hlo]
    | succ k _ =>
      intro hk hall; let j : Fin d := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun l : Fin d ↦ l.val < k + 1) =
          insert j (Finset.univ.filter (fun l : Fin d ↦ l.val < k)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j]; omega
      have hlt_eq : Finset.univ.filter (fun l : Fin d ↦ l.val < k) =
          Finset.univ.filter (· < j) := by ext l; simp [Fin.lt_def, j]
      rw [hfilt, Finset.sum_insert (by simp [j]), hlt_eq]
      have hj := hall j (by simp [j]); dsimp only [off] at hj; omega
  have hex : ∃ j : Fin d, v < off j + a j := by
    by_contra hall; push Not at hall
    have hfull := hstep d le_rfl (fun j _ ↦ hall j)
    have : Finset.univ.filter (fun l : Fin d ↦ l.val < d) = Finset.univ := by ext l; simp
    rw [this] at hfull; omega
  classical
  let S : Finset (Fin d) := Finset.univ.filter fun j ↦ v < off j + a j
  have hSne : S.Nonempty := let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ := S.min' hSne
  refine ⟨j₀, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2⟩
  have hfull := hstep j₀.val (le_of_lt j₀.isLt) fun j hlt ↦ by
    have hnot : j ∉ S := fun hm ↦ not_lt_of_ge (Finset.min'_le S j hm) (Fin.lt_def.mpr hlt)
    by_contra hlt'; push Not at hlt'; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
  have hlt_eq : Finset.univ.filter (fun l : Fin d ↦ l.val < j₀.val) =
      Finset.univ.filter (· < j₀) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  rwa [hlt_eq] at hfull

/-- Reconstruct a morphism from a permutation $\sigma \in \mathfrak{S}_n$ and a weak $d$-composition
`a : Fin d → ℕ` summing to `n - m` (for `m ≤ n`). -/
def ofPermLen (hmn : m ≤ n) (σ : Equiv.Perm (Fin n)) (a : Fin d → ℕ)
    (ha : ∑ j : Fin d, a j = n - m) : FIOrderedHom d m n :=
  let offset : Fin d → ℕ := fun j ↦ m + ∑ l ∈ Finset.univ.filter (· < j), a l
  let emb : Fin m ↪ Fin n := (Fin.castLEEmb hmn).trans σ.toEmbedding
  let colList : Fin d → List (Fin n) := fun j ↦
    List.ofFn fun t : Fin (a j) ↦ σ ⟨offset j + t.val, by
      have := sum_filter_lt_add_le a j; dsimp only [offset]; omega⟩
  have hcol_mem : ∀ j x, x ∈ colList j ↔
      offset j ≤ (σ.symm x).val ∧ (σ.symm x).val < offset j + a j := fun j x ↦ by
    simp only [colList, List.mem_ofFn]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ⟨⟨(σ.symm x).val - offset j, by omega⟩, ?_⟩⟩
    · subst ht; simp only [Equiv.symm_apply_apply]; omega
    · have hlt : offset j + ((σ.symm x).val - offset j) < n := by omega
      have hfin : (⟨offset j + ((σ.symm x).val - offset j), hlt⟩ : Fin n) = σ.symm x := by
        ext; dsimp; omega
      rw [hfin, Equiv.apply_symm_apply]
  have hoff_mono : ∀ {j l : Fin d}, j < l → offset j + a j ≤ offset l := fun {j l} hjl ↦ by
    have hsub : insert j (Finset.univ.filter (· < j)) ⊆ Finset.univ.filter (· < l) := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ by simpa [h] using hjl)
        (fun hx ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx).2 hjl⟩)
    have hle := Finset.sum_le_sum_of_subset (f := a) hsub
    rw [Finset.sum_insert (by simp)] at hle; dsimp only [offset]; omega
  { emb := emb, colList := colList
    colList_nodup := fun j ↦ List.nodup_ofFn.mpr fun t₁ t₂ ht ↦
      Fin.ext (by have := congrArg Fin.val (σ.injective ht); dsimp at this; omega)
    disjoint_range := fun j x hx ⟨i, hi⟩ ↦ by
      subst hi; have h1 := (hcol_mem j _).mp hx
      have h2 : (σ.symm (emb i)).val = i.val := by simp [emb]
      dsimp only [offset] at h1; omega
    disjoint_colors := fun {j l} hne x hxj hxl ↦ by
      have hj := (hcol_mem j x).mp hxj; have hl := (hcol_mem l x).mp hxl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hoff_mono hlt; omega
      · have := hoff_mono hgt; omega
    cover := fun x hx ↦ by
      have hlo : m ≤ (σ.symm x).val := by
        by_contra hlt; push Not at hlt; exact hx ⟨⟨(σ.symm x).val, hlt⟩, by simp [emb]⟩
      obtain ⟨j, h₁, h₂⟩ := exists_interval_of_lt_sum a hlo (by omega)
      exact ⟨j, (hcol_mem j x).mpr ⟨h₁, h₂⟩⟩ }

private lemma list_getElem_flatMap_finRange {α : Type*} {d : ℕ} (L : Fin d → List α)
    (j : Fin d) (t : ℕ) (ht : t < (L j).length) :
    let off := ∑ l ∈ Finset.univ.filter (· < j), (L l).length
    ∃ hlt : off + t < ((List.finRange d).flatMap L).length,
      ((List.finRange d).flatMap L)[off + t]'hlt = (L j)[t]'ht := by
  intro off
  have hsplit : List.finRange d =
      (List.finRange d).take j.val ++ [j] ++ (List.finRange d).drop (j.val + 1) := by
    conv_lhs => rw [← List.take_append_drop j.val (List.finRange d)]
    rw [List.append_assoc]; congr 1; rw [List.drop_eq_getElem_cons (by simp)]; simp
  have hfilt : (List.finRange d).filter (fun l ↦ decide (l < j)) =
      (List.finRange d).take j.val := by
    conv_lhs => rw [hsplit]; rw [List.filter_append, List.filter_append]
    have ha : ((List.finRange d).take j.val).filter (fun l ↦ decide (l < j)) =
        (List.finRange d).take j.val := List.filter_eq_self.mpr fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_take, List.length_finRange, min_eq_left (le_of_lt j.isLt)] at hr
      simp [List.getElem_take, Fin.lt_def, hr]
    have hc : ((List.finRange d).drop (j.val + 1)).filter (fun l ↦ decide (l < j)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := List.mem_iff_getElem.mp hx
        simp only [List.getElem_drop, List.getElem_finRange, Fin.lt_def, decide_eq_true_eq]
        change ¬ (j.val + 1 + r < j.val); omega
    simp [ha, hc]
  have hlen_take : (((List.finRange d).take j.val).flatMap L).length = off := by
    rw [List.length_flatMap, ← hfilt]
    have hfin : (Finset.univ.filter (· < j)).val =
        ↑((List.finRange d).filter (fun l ↦ decide (l < j))) := by
      simp [Fin.univ_def, Finset.filter_val]
    change (((List.finRange d).filter (fun l ↦ decide (l < j))).map (fun l ↦ (L l).length)).sum =
      ((Finset.univ.filter (· < j)).val.map (fun l ↦ (L l).length)).sum
    rw [hfin]; rfl
  have hflat : (List.finRange d).flatMap L =
      ((List.finRange d).take j.val).flatMap L ++ L j ++
        ((List.finRange d).drop (j.val + 1)).flatMap L := by
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.append_assoc]
  have hlt : off + t < ((List.finRange d).flatMap L).length := by
    rw [hflat, List.length_append, List.length_append, hlen_take]; omega
  refine ⟨hlt, ?_⟩
  have heq : ((List.finRange d).flatMap L)[off + t]'hlt =
      (((List.finRange d).take j.val).flatMap L ++ L j ++
        ((List.finRange d).drop (j.val + 1)).flatMap L)[off + t]'(hflat ▸ hlt) := by congr 1
  rw [heq, List.getElem_append_left (by rw [List.length_append, hlen_take]; omega),
    List.getElem_append_right (by rw [hlen_take]; omega)]
  simp [hlen_take]

private lemma fullList_getElem_lt (f : FIOrderedHom d m n) (k : ℕ) (hk : k < m) :
    f.fullList[k]'(f.length_fullList.symm ▸ (lt_of_lt_of_le hk f.le_of_hom)) = f.emb ⟨k, hk⟩ := by
  have h1 : k < (List.ofFn f.emb).length := by simp [hk]
  have h2 : k < (List.ofFn f.emb ++ (List.finRange d).flatMap f.colList).length := by
    simpa only [fullList] using (f.length_fullList.symm ▸ (lt_of_lt_of_le hk f.le_of_hom))
  trans (List.ofFn f.emb ++ (List.finRange d).flatMap f.colList)[k]'h2
  · rfl
  · rw [List.getElem_append_left h1, List.getElem_ofFn]

private lemma fullList_getElem_ge (f : FIOrderedHom d m n) (k : ℕ) (hkm : m ≤ k) (hkn : k < n) :
    f.fullList[k]'(f.length_fullList.symm ▸ hkn) =
      ((List.finRange d).flatMap f.colList)[k - m]'(by
        have hlen := f.length_fullList
        rw [fullList, List.length_append, List.length_ofFn] at hlen; omega) := by
  have h1 : (List.ofFn f.emb).length = m := by simp
  have h2 : k < (List.ofFn f.emb ++ (List.finRange d).flatMap f.colList).length := by
    simpa only [fullList] using (f.length_fullList.symm ▸ hkn)
  trans (List.ofFn f.emb ++ (List.finRange d).flatMap f.colList)[k]'h2
  · rfl
  · rw [List.getElem_append_right (by omega)]; simp only [h1]

/-- Equivalence between `FIOrderedHom d m n` (for `m ≤ n`) and pairs of a permutation
$\sigma \in \mathfrak{S}_n$ and a weak $d$-composition of `n - m`. -/
noncomputable def equivPermWeakComp (hmn : m ≤ n) :
    FIOrderedHom d m n ≃ Equiv.Perm (Fin n) × { a : Fin d → ℕ // ∑ j, a j = n - m } where
  toFun f := (f.toPerm, ⟨f.colLen, f.sum_length_colList⟩)
  invFun p := ofPermLen hmn p.1 p.2.val p.2.property
  left_inv f := ext_of_eq (by ext i; exact congrArg Fin.val (f.toPerm_castLE i)) (funext fun j ↦ by
    apply List.ext_getElem
    · simp [ofPermLen, colLen]
    · intro t ht₁ ht₂
      have hsub := sum_filter_lt_add_le (fun l ↦ (f.colList l).length) j
      have hsum := f.sum_length_colList
      have hlt_n : m + ∑ l ∈ Finset.univ.filter (· < j), (f.colList l).length + t < n := by omega
      have hget_lhs : ((ofPermLen hmn f.toPerm f.colLen f.sum_length_colList).colList j)[t]'ht₁ =
          f.toPerm ⟨m + ∑ l ∈ Finset.univ.filter (· < j), (f.colList l).length + t, hlt_n⟩ := by
        simp [ofPermLen, colLen]
      rw [hget_lhs, toPerm_apply, fullList_getElem_ge f _ (by omega) hlt_n]
      obtain ⟨_, hget⟩ := list_getElem_flatMap_finRange f.colList j t ht₂
      convert hget using 1; congr 1; omega)
  right_inv p := by
    rcases p with ⟨σ, ⟨a, ha⟩⟩
    refine Prod.ext (Equiv.ext fun i ↦ ?_)
      (Subtype.ext (funext fun j ↦ by simp [colLen, ofPermLen]))
    rw [toPerm_apply]
    by_cases hi : i.val < m
    · rw [fullList_getElem_lt _ _ hi]; simp [ofPermLen]
    · push Not at hi; rw [fullList_getElem_ge _ _ hi i.isLt]
      have hnotmem : σ i ∉ Set.range (ofPermLen hmn σ a ha).emb := fun ⟨k, hk⟩ ↦ by
        have hk' : k.val = i.val := congrArg Fin.val (σ.injective hk); omega
      obtain ⟨j, hj⟩ := (ofPermLen hmn σ a ha).cover (σ i) hnotmem
      obtain ⟨t, ht⟩ := List.mem_ofFn.mp hj
      have hval := congrArg Fin.val (σ.injective ht); dsimp only at hval
      have hcl : ∀ l, ((ofPermLen hmn σ a ha).colList l).length = a l := fun l ↦ by
        simp [ofPermLen]
      obtain ⟨hlt, hget⟩ := list_getElem_flatMap_finRange (ofPermLen hmn σ a ha).colList j t.val
        (by rw [hcl]; exact t.isLt)
      have hidx : i.val - m =
          ∑ l ∈ Finset.univ.filter (· < j),
            ((ofPermLen hmn σ a ha).colList l).length + t.val := by simp only [hcl]; omega
      have heq :
          ((List.finRange d).flatMap (ofPermLen hmn σ a ha).colList)[i.val - m]'(hidx ▸ hlt) =
          ((ofPermLen hmn σ a ha).colList j)[t.val]'(by rw [hcl]; exact t.isLt) := by
        convert hget using 1; congr 1
      rw [heq]; simpa [ofPermLen] using ht

/-- Bijection between weak $d$-compositions of $r$ and `Sym (Fin d) r`. -/
noncomputable def weakCompEquivSym (d r : ℕ) :
    { a : Fin d → ℕ // ∑ j, a j = r } ≃ Sym (Fin d) r where
  toFun a := ⟨Multiset.ofList ((List.finRange d).flatMap fun j ↦ List.replicate (a.val j) j), by
    rw [Multiset.coe_card, List.length_flatMap, sum_map_finRange]; simpa using a.property⟩
  invFun s := ⟨fun j ↦ s.val.count j, by
    have hsum : ∀ m : Multiset (Fin d), ∑ j : Fin d, m.count j = Multiset.card m := fun m ↦ by
      induction m using Multiset.induction with
      | empty => simp
      | cons x m ih =>
        simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, s.property]⟩
  left_inv a := Subtype.ext (funext fun j ↦ by
    change Multiset.count j (Multiset.ofList _) = a.val j
    rw [Multiset.coe_count, List.count_flatMap, sum_map_finRange]
    simp [List.count_replicate])
  right_inv s := Subtype.ext (Multiset.ext.mpr fun j ↦ by
    change Multiset.count j (Multiset.ofList _) = s.val.count j
    rw [Multiset.coe_count, List.count_flatMap, sum_map_finRange]
    simp [List.count_replicate])

/-- Finite type instance on `FIOrderedHom d m n`. -/
noncomputable instance instFintype : Fintype (FIOrderedHom d m n) := by
  classical
  by_cases hmn : m ≤ n
  · have : Fintype (Equiv.Perm (Fin n)) := fintypePerm
    have : Fintype (Sym (Fin d) (n - m)) := Sym.instFintype
    exact Fintype.ofEquiv (Equiv.Perm (Fin n) × Sym (Fin d) (n - m))
      ((Equiv.prodCongr (Equiv.refl (Equiv.Perm (Fin n))) (weakCompEquivSym d (n - m)).symm).trans
        (equivPermWeakComp hmn).symm)
  · have : IsEmpty (FIOrderedHom d m n) := ⟨fun f ↦ hmn f.le_of_hom⟩
    exact Fintype.ofIsEmpty

/-- Cardinality of $\mathrm{Hom}_{\mathrm{FI}_{d,o}}([m], [n])$ for $1 \le d$ and $m \le n$:
$n! \binom{n - m + d - 1}{d - 1}$. -/
theorem card_fiOrderedHom {d m n : ℕ} (hd : 1 ≤ d) (hmn : m ≤ n) :
    Fintype.card (FIOrderedHom d m n) = n.factorial * Nat.choose (n - m + d - 1) (d - 1) := by
  classical
  have e : FIOrderedHom d m n ≃ Equiv.Perm (Fin n) × Sym (Fin d) (n - m) :=
    (equivPermWeakComp hmn).trans (Equiv.prodCongr (Equiv.refl _) (weakCompEquivSym d (n - m)))
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  have h1 : d + (n - m) - 1 = n - m + d - 1 := by omega
  rw [h1, ← Nat.choose_symm (by omega : d - 1 ≤ n - m + d - 1)]; congr 1; omega

/-- For $n < m$, $\mathrm{Hom}_{\mathrm{FI}_{d,o}}([m], [n])$ is empty and has cardinality $0$. -/
theorem card_fiOrderedHom_of_lt {d m n : ℕ} (hnm : n < m) :
    Fintype.card (FIOrderedHom d m n) = 0 :=
  @Fintype.card_eq_zero _ _ ⟨fun f ↦ not_le_of_gt hnm f.le_of_hom⟩

/-- Iterated composition of `insertStep` along a list of colors `js : List (Fin d)`. -/
def insertStepChain {d : ℕ} (m : ℕ) : (js : List (Fin d)) → FIOrderedHom d m (m + js.length)
  | [] => id d m
  | j :: js =>
    let castEq : m + 1 + js.length = m + (j :: js).length := by simp; omega
    castEq ▸ (insertStepChain (m + 1) js).comp (insertStep m j)

/-- Peel off the first element of a nonempty color list from $f : [m] \to [n]$, producing
$j \in \mathrm{Fin}\,d$ and $g : [m + 1] \to [n]$ with $f = g \circ \mathrm{insertStep}(m, j)$. -/
theorem exists_factor_insertStep {d m n : ℕ} (f : FIOrderedHom d m n) (hmn : m < n) :
    ∃ (j : Fin d) (g : FIOrderedHom d (m + 1) n), f = g.comp (insertStep m j) := by
  have hex_notin : ∃ x : Fin n, x ∉ Set.range f.emb := by
    by_contra hall; push Not at hall
    have hle := Fintype.card_le_of_surjective f.emb (fun x ↦ hall x); simp at hle; omega
  obtain ⟨x₀, hx₀⟩ := hex_notin; obtain ⟨j, hj⟩ := f.cover x₀ hx₀
  cases hlist : f.colList j with
  | nil => simp [hlist] at hj
  | cons y ys =>
    let gEmb : Fin (m + 1) ↪ Fin n :=
      ⟨Fin.lastCases y f.emb, fun a b ↦ by
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · intro _; rfl
        · intro hab; exfalso; exact f.disjoint_range j y (hlist ▸ List.mem_cons_self)
            ⟨b', (by simpa using hab : y = _).symm⟩
        · intro hab; exfalso
          exact f.disjoint_range j y (hlist ▸ List.mem_cons_self) ⟨a', by simpa using hab⟩
        · intro hab; exact congrArg Fin.castSucc (f.emb.injective (by simpa using hab))⟩
    have hgEmb_last : gEmb (Fin.last m) = y := by
      change Fin.lastCases y (⇑f.emb) (Fin.last m) = y; exact Fin.lastCases_last
    have hgEmb_cast : ∀ a' : Fin m, gEmb a'.castSucc = f.emb a' := fun a' ↦ by
      change Fin.lastCases y (⇑f.emb) a'.castSucc = f.emb a'; exact Fin.lastCases_castSucc a'
    have hrange_g : Set.range gEmb = insert y (Set.range f.emb) := by
      ext z; simp only [Set.mem_range, Set.mem_insert_iff]
      refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ Fin.lastCases (Or.inl hgEmb_last)
          (fun a' ↦ Or.inr ⟨a', (hgEmb_cast a').symm⟩) a,
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨Fin.last m, hgEmb_last⟩)
          (fun ⟨a', ha'⟩ ↦ ha' ▸ ⟨a'.castSucc, hgEmb_cast a'⟩)⟩
    refine ⟨j,
      { emb := gEmb, colList := fun l ↦ if l = j then ys else f.colList l
        colList_nodup := fun l ↦ by
          split_ifs with h
          · have := f.colList_nodup j; rw [hlist, List.nodup_cons] at this; exact this.2
          · exact f.colList_nodup l
        disjoint_range := fun l z hz hmem ↦ by
          rw [hrange_g, Set.mem_insert_iff] at hmem; split_ifs at hz with h
          · rcases hmem with rfl | hmem
            · have := f.colList_nodup j; rw [hlist, List.nodup_cons] at this; exact this.1 hz
            · exact f.disjoint_range j z (hlist ▸ List.mem_cons_of_mem y hz) hmem
          · rcases hmem with rfl | hmem
            · exact f.disjoint_colors h z hz (hlist ▸ List.mem_cons_self)
            · exact f.disjoint_range l z hz hmem
        disjoint_colors := fun {l₁ l₂} hne z h₁ h₂ ↦ by
          split_ifs at h₁ h₂ with hl₁ hl₂ hl₂
          · exact hne (hl₁.trans hl₂.symm)
          · exact f.disjoint_colors hne z (hl₁ ▸ hlist ▸ List.mem_cons_of_mem y h₁) h₂
          · exact f.disjoint_colors hne z h₁ (hl₂ ▸ hlist ▸ List.mem_cons_of_mem y h₂)
          · exact f.disjoint_colors hne z h₁ h₂
        cover := fun z hz ↦ by
          rw [hrange_g, Set.mem_insert_iff, not_or] at hz
          obtain ⟨l, hl⟩ := f.cover z hz.2; refine ⟨l, ?_⟩
          split_ifs with h
          · subst h; rw [hlist, List.mem_cons] at hl; exact hl.resolve_left hz.1
          · exact hl },
      ext_of_eq (by ext i; exact congrArg Fin.val (hgEmb_cast i).symm) (funext fun l ↦ by
        simp only [comp_colList, insertStep_colList]
        split_ifs with h
        · subst h; simp [hlist, hgEmb_last]
        · simp)⟩

/-- Every morphism $f : [m] \to [n]$ in $\mathrm{FI}_{d,o}$ factors as a permutation followed by
$n - m$ standard step insertions `insertStep`. -/
theorem exists_eq_ofPerm_comp_insertStep_chain {d m n : ℕ} (f : FIOrderedHom d m n) :
    ∃ (js : List (Fin d)) (hlen : m + js.length = n) (σ : Equiv.Perm (Fin n)),
      f = (ofPerm d σ).comp (hlen ▸ insertStepChain m js) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le f.le_of_hom
  induction r generalizing m with
  | zero =>
    refine ⟨[], rfl, equivPerm d m f, ?_⟩
    simp only [insertStepChain, comp_id]; exact ((equivPerm d m).symm_apply_apply f).symm
  | succ r ih =>
    obtain ⟨j, g, hfac⟩ := exists_factor_insertStep f (by omega)
    have hcast : (m + 1) + r = m + (r + 1) := by omega
    obtain ⟨js, hlen, σ', hg'⟩ := ih (hcast.symm ▸ g)
    have hlen' : m + (j :: js).length = m + (r + 1) := by simp; omega
    let σ : Equiv.Perm (Fin (m + (r + 1))) := (Fin.castOrderIso hcast).toEquiv.permCongr σ'
    refine ⟨j :: js, hlen', σ, ?_⟩
    have hg : g = (ofPerm d σ).comp ((hlen.trans hcast) ▸ insertStepChain (m + 1) js) := by
      have htr : ∀ {a b : ℕ} (hab : a = b) (g1 : FIOrderedHom d (m + 1) b)
          (h0 : m + 1 + js.length = a) (σ0 : Equiv.Perm (Fin a)),
          (hab.symm ▸ g1 : FIOrderedHom d (m + 1) a) =
            (ofPerm d σ0).comp (h0 ▸ insertStepChain (m + 1) js) →
          g1 = (ofPerm d ((Fin.castOrderIso hab).toEquiv.permCongr σ0)).comp
            ((h0.trans hab) ▸ insertStepChain (m + 1) js) := by
        intro _ _ hab _ _ σ0 heq; subst hab
        have hp : (Fin.castOrderIso rfl).toEquiv.permCongr σ0 = σ0 := by ext i; rfl
        rwa [hp]
      exact htr hcast g hlen σ' hg'
    rw [hfac, hg, comp_assoc]; congr 1
    have hc1 : ∀ {a b : ℕ} (hab : a = b) (f1 : FIOrderedHom d (m + 1) a),
        (hab ▸ f1 : FIOrderedHom d (m + 1) b).comp (insertStep m j) =
          (hab ▸ (f1.comp (insertStep m j)) : FIOrderedHom d m b) := by
      intro _ _ hab _; subst hab; rfl
    have hc2 : ∀ {b : ℕ} (hb1 : m + 1 + js.length = b) (hb2 : m + (j :: js).length = b),
        (hb1 ▸ ((insertStepChain (m + 1) js).comp (insertStep m j)) : FIOrderedHom d m b) =
          (hb2 ▸ insertStepChain m (j :: js) : FIOrderedHom d m b) := by
      intro _ _ hb2; subst hb2; rfl
    rw [hc1 (hlen.trans hcast)]; exact hc2 (hlen.trans hcast) hlen'

/-- Every morphism $f : [m] \to [n + 1]$ with $m \le n$ has at least one nonempty color list. -/
lemma exists_colList_ne_nil {d m n : ℕ} (f : FIOrderedHom d m (n + 1)) (hmn : m ≤ n) :
    ∃ j : Fin d, f.colList j ≠ [] := by
  have hex_notin : ∃ x : Fin (n + 1), x ∉ Set.range f.emb := by
    by_contra hall; push Not at hall
    have hle := Fintype.card_le_of_surjective f.emb (fun x ↦ hall x); simp at hle; omega
  obtain ⟨x₀, hx₀⟩ := hex_notin; obtain ⟨j, hj⟩ := f.cover x₀ hx₀
  exact ⟨j, List.ne_nil_of_mem hj⟩

/-- Peel off the last element of a nonempty color-$j$ list from $f : [m] \to [n + 1]$, producing a
morphism $g : [m] \to [n]$ satisfying `insertAt n ((f.colList j).getLast hj) j ∘ g = f`. -/
def peelLast {d m n : ℕ} (f : FIOrderedHom d m (n + 1)) (j : Fin d) (hj : f.colList j ≠ []) :
    FIOrderedHom d m n :=
  let i : Fin (n + 1) := (f.colList j).getLast hj
  let pref : List (Fin (n + 1)) := (f.colList j).dropLast
  have hsplit : f.colList j = pref ++ [i] := (List.dropLast_append_getLast hj).symm
  have hi_mem : i ∈ f.colList j := List.getLast_mem hj
  have hi_not_pref : i ∉ pref := fun hmem ↦ by
    have hnd := f.colList_nodup j; rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 i hmem i (List.mem_singleton_self i) rfl
  let e := finSuccAboveEquiv i
  have hne_emb : ∀ k : Fin m, f.emb k ≠ i := fun k hk ↦ f.disjoint_range j i hi_mem ⟨k, hk⟩
  let gEmb : Fin m ↪ Fin n := ⟨fun k ↦ e.symm ⟨f.emb k, hne_emb k⟩, fun _ _ hab ↦
    f.emb.injective (congrArg Subtype.val (e.symm.injective hab))⟩
  have hsucc_gEmb : ∀ k : Fin m, i.succAbove (gEmb k) = f.emb k := fun k ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨f.emb k, hne_emb k⟩)
  let rawList : Fin d → List (Fin (n + 1)) := fun l ↦ if l = j then pref else f.colList l
  have hne_raw : ∀ l x, x ∈ rawList l → x ≠ i := fun l x hx hxi ↦ by
    subst hxi; dsimp only [rawList] at hx; split_ifs at hx with h
    · exact hi_not_pref hx
    · exact f.disjoint_colors h i hx hi_mem
  let gCol : Fin d → List (Fin n) := fun l ↦
    (rawList l).pmap (fun x (hx : x ≠ i) ↦ e.symm ⟨x, hx⟩) (hne_raw l)
  have hmap_gCol : ∀ l, (gCol l).map i.succAbove = rawList l := fun l ↦ by
    simp only [gCol, List.map_pmap]
    trans (rawList l).pmap (fun x _ ↦ x) (hne_raw l)
    · exact List.pmap_congr_left (rawList l) fun x _ hne _ ↦
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hne⟩)
    · rw [List.pmap_eq_map]; simp
  have hmem_gCol : ∀ l y, y ∈ gCol l ↔ i.succAbove y ∈ rawList l := fun l y ↦ by
    rw [← hmap_gCol l, List.mem_map]
    exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨_, hz, hzy⟩ ↦ (Fin.succAbove_right_injective hzy) ▸ hz⟩
  { emb := gEmb, colList := gCol
    colList_nodup := fun l ↦ List.Nodup.of_map i.succAbove (by
      rw [hmap_gCol l]; dsimp only [rawList]; split_ifs with h
      · have h1 := f.colList_nodup j; rw [hsplit, List.nodup_append] at h1; exact h1.1
      · exact f.colList_nodup l)
    disjoint_range := fun l y hy ⟨k, hk⟩ ↦ by
      subst hk; have hy' := (hmem_gCol l _).mp hy; rw [hsucc_gEmb k] at hy'
      dsimp only [rawList] at hy'; split_ifs at hy' with h
      · exact f.disjoint_range j _ (hsplit ▸ List.mem_append_left _ hy') ⟨k, rfl⟩
      · exact f.disjoint_range l _ hy' ⟨k, rfl⟩
    disjoint_colors := fun {l₁ l₂} hne y h₁ h₂ ↦ by
      have h1' := (hmem_gCol l₁ y).mp h₁; have h2' := (hmem_gCol l₂ y).mp h₂
      dsimp only [rawList] at h1' h2'; split_ifs at h1' h2' with hl₁ hl₂ hl₂
      · exact hne (hl₁.trans hl₂.symm)
      · exact f.disjoint_colors hne _ (hl₁ ▸ hsplit ▸ List.mem_append_left _ h1') h2'
      · exact f.disjoint_colors hne _ h1' (hl₂ ▸ hsplit ▸ List.mem_append_left _ h2')
      · exact f.disjoint_colors hne _ h1' h2'
    cover := fun y hy ↦ by
      obtain ⟨l, hl⟩ := f.cover (i.succAbove y) fun ⟨k, hk⟩ ↦
        hy ⟨k, Fin.succAbove_right_injective ((hsucc_gEmb k).trans hk)⟩
      refine ⟨l, (hmem_gCol l y).mpr ?_⟩
      dsimp only [rawList]; split_ifs with h
      · subst h; rw [hsplit, List.mem_append, List.mem_singleton] at hl
        exact hl.resolve_right (Fin.succAbove_ne i y)
      · exact hl }

/-- Composing `peelLast f j hj` with `insertAt n ((f.colList j).getLast hj) j` recovers `f`. -/
lemma insertAt_comp_peelLast {d m n : ℕ} (f : FIOrderedHom d m (n + 1)) (j : Fin d)
    (hj : f.colList j ≠ []) :
    (insertAt n ((f.colList j).getLast hj) j).comp (f.peelLast j hj) = f := by
  let i : Fin (n + 1) := (f.colList j).getLast hj
  apply ext_of_eq
  · ext k
    exact congrArg Fin.val (congrArg Subtype.val
      ((finSuccAboveEquiv i).apply_symm_apply ⟨f.emb k, _⟩))
  · funext l
    simp only [comp_colList, insertAt_colList, insertAt_emb, peelLast]
    have hmap : ∀ (L : List (Fin (n + 1))) (hL : ∀ x ∈ L, x ≠ i),
        (L.pmap (fun x hx ↦ (finSuccAboveEquiv i).symm ⟨x, hx⟩) hL).map (⇑i.succAboveEmb) = L :=
      fun L hL ↦ by
        simp only [List.map_pmap]
        trans L.pmap (fun x _ ↦ x) hL
        · exact List.pmap_congr_left L fun x _ hne _ ↦
            congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨x, hne⟩)
        · rw [List.pmap_eq_map]; simp
    rw [hmap]; split_ifs with h
    · subst h; exact List.dropLast_append_getLast hj
    · simp

/-- Every morphism $f : [m] \to [n + 1]$ with $m \le n$ factors as `insertAt n i j ∘ g` for some
$i \in \mathrm{Fin}\,(n + 1)$, $j \in \mathrm{Fin}\,d$, and $g : [m] \to [n]$. -/
theorem exists_insertAt_comp {d m n : ℕ} (f : FIOrderedHom d m (n + 1)) (hmn : m ≤ n) :
    ∃ (i : Fin (n + 1)) (j : Fin d) (g : FIOrderedHom d m n),
      f = (insertAt n i j).comp g := by
  obtain ⟨j, hj⟩ := f.exists_colList_ne_nil hmn
  exact ⟨(f.colList j).getLast hj, j, f.peelLast j hj, (f.insertAt_comp_peelLast j hj).symm⟩

/-- Uniqueness of `g` after left cancellation by `insertAt n i j`: if
`insertAt n i j ∘ g₁ = insertAt n i j ∘ g₂`, then `g₁ = g₂`. -/
lemma insertAt_comp_injective {d m n : ℕ} (i : Fin (n + 1)) (j : Fin d)
    {g₁ g₂ : FIOrderedHom d m n} (h : (insertAt n i j).comp g₁ = (insertAt n i j).comp g₂) :
    g₁ = g₂ := by
  apply ext_of_eq
  · ext k
    have := congrArg (fun f ↦ f.emb k) h
    simp only [comp_emb, insertAt_emb, Function.Embedding.trans_apply,
      Fin.succAboveEmb_apply] at this
    exact congrArg Fin.val (Fin.succAbove_right_injective this)
  · funext l
    have := congrArg (fun f ↦ f.colList l) h
    simp only [comp_colList, insertAt_colList, insertAt_emb] at this
    have hmap : (g₁.colList l).map i.succAbove = (g₂.colList l).map i.succAbove := by
      split_ifs at this <;> simpa using this
    exact List.map_injective_iff.mpr Fin.succAbove_right_injective hmap

/-- Any factorization `f = insertAt n i j ∘ g` uniquely determines `i` as the last element of
`f.colList j` and `g` as `f.peelLast j`. -/
lemma eq_insertAt_comp_iff {d m n : ℕ} {f : FIOrderedHom d m (n + 1)} {i : Fin (n + 1)} {j : Fin d}
    {g : FIOrderedHom d m n} (h : (insertAt n i j).comp g = f) :
    ∃ hj : f.colList j ≠ [], i = (f.colList j).getLast hj ∧ g = f.peelLast j hj := by
  have hcol : f.colList j = (g.colList j).map i.succAbove ++ [i] := by
    have := congrArg (fun k ↦ k.colList j) h.symm
    simpa [comp_colList, insertAt_colList, insertAt_emb] using this
  have hj : f.colList j ≠ [] := by rw [hcol]; simp
  have hi : (f.colList j).getLast hj = i := by
    have h1 : ((g.colList j).map i.succAbove ++ [i]).getLast (by simp) = i :=
      List.getLast_append_singleton _
    convert h1 using 1; exact List.getLast_congr hj (by simp) hcol
  refine ⟨hj, hi.symm, insertAt_comp_injective i j ?_⟩
  rw [h, ← hi, f.insertAt_comp_peelLast j hj]

/-- Peeling off the last elements of two distinct nonempty color classes `j₁ ≠ j₂` commutes up to a
common morphism $h : [m] \to [n]$. -/
lemma peelLast_peelLast_comm {d m n : ℕ} (f : FIOrderedHom d m (n + 2)) {j₁ j₂ : Fin d}
    (hj : j₁ ≠ j₂) (hj₁ : f.colList j₁ ≠ []) (hj₂ : f.colList j₂ ≠ []) :
    let i₁ := (f.colList j₁).getLast hj₁
    let i₂ := (f.colList j₂).getLast hj₂
    ∃ (hi : i₁ ≠ i₂) (h : FIOrderedHom d m n),
      f.peelLast j₂ hj₂ = (insertAt n (succAbovePre hi) j₁).comp h ∧
      f.peelLast j₁ hj₁ = (insertAt n (succAbovePre hi.symm) j₂).comp h := by
  intro i₁ i₂
  have hi : i₁ ≠ i₂ := fun heq ↦
    f.disjoint_colors hj i₁ (List.getLast_mem hj₁) (heq ▸ List.getLast_mem hj₂)
  set g₂ := f.peelLast j₂ hj₂
  have hg₂ : (insertAt (n + 1) i₂ j₂).comp g₂ = f := f.insertAt_comp_peelLast j₂ hj₂
  have hcol₁ : f.colList j₁ = (g₂.colList j₁).map i₂.succAbove := by
    have := congrArg (fun k ↦ k.colList j₁) hg₂.symm
    simpa [comp_colList, insertAt_colList, insertAt_emb, hj] using this
  have hg₂_ne : g₂.colList j₁ ≠ [] := fun hnil ↦ hj₁ (by rw [hcol₁, hnil, List.map_nil])
  have hlast : i₂.succAbove ((g₂.colList j₁).getLast hg₂_ne) = i₁ := by
    have hm : ((g₂.colList j₁).map i₂.succAbove).getLast (by simp [hg₂_ne]) =
        i₂.succAbove ((g₂.colList j₁).getLast hg₂_ne) := List.getLast_map _
    rw [← hm]; exact List.getLast_congr (by simp [hg₂_ne]) hj₁ hcol₁.symm
  have hpre : (g₂.colList j₁).getLast hg₂_ne = succAbovePre hi :=
    Fin.succAbove_right_injective (hlast.trans (succAbove_succAbovePre hi).symm)
  let h := g₂.peelLast j₁ hg₂_ne
  have hg₂_eq : g₂ = (insertAt n (succAbovePre hi) j₁).comp h := by
    rw [← hpre]; exact (g₂.insertAt_comp_peelLast j₁ hg₂_ne).symm
  refine ⟨hi, h, hg₂_eq, insertAt_comp_injective i₁ j₁ ?_⟩
  rw [f.insertAt_comp_peelLast j₁ hj₁, ← hg₂, hg₂_eq, ← comp_assoc, ← comp_assoc,
    insertAt_comp_insertAt_comm hi hj]

/-- Morphisms in $\mathrm{FI}_{d,o}$ whose underlying injection `Fin m ↪ Fin n` is strictly
increasing. These form canonical orbit representatives for the free right $\mathfrak{S}_m$-action
on `FIOrderedHom d m n`. -/
abbrev MonoFIOrderedHom (d m n : ℕ) : Type := { f : FIOrderedHom d m n // StrictMono f.emb }

/-- Canonical right-permutation decomposition: every `f : FIOrderedHom d m n` factors uniquely as
`f = m.val ∘ ofPerm d σ` with `m : MonoFIOrderedHom d m n` and `σ : Equiv.Perm (Fin m)`. -/
noncomputable def factorMonoRight {d m n : ℕ} (f : FIOrderedHom d m n) :
    MonoFIOrderedHom d m n × Equiv.Perm (Fin m) :=
  let S : Finset (Fin n) := Finset.univ.image f.emb
  have hS : S.card = m := by
    rw [Finset.card_image_of_injective _ f.emb.injective, Finset.card_univ, Fintype.card_fin]
  let e : Fin m ≃o S := S.orderIsoOfFin hS
  let emb' : Fin m ↪ Fin n := ⟨fun i ↦ (e i).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hrange : Set.range emb' = Set.range f.emb := by
    ext x; simp only [Set.mem_range, emb']
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hx : x ∈ S := hi ▸ (e i).property
      simpa [S] using hx
    · have hx : x ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective (fun i ↦ e.symm ⟨f.emb i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
      (Finite.injective_iff_bijective.mp fun _ _ h ↦
        f.emb.injective (congrArg Subtype.val (e.symm.injective h)))
  let g : FIOrderedHom d m n :=
    { emb := emb'
      colList := f.colList
      colList_nodup := f.colList_nodup
      disjoint_range := fun j x hx hmem ↦ f.disjoint_range j x hx (hrange ▸ hmem)
      disjoint_colors := f.disjoint_colors
      cover := fun x hx ↦ f.cover x (hrange ▸ hx) }
  (⟨g, fun _ _ h ↦ e.strictMono h⟩, σ)

lemma factorMonoRight_comp {d m n : ℕ} (f : FIOrderedHom d m n) :
    (f.factorMonoRight.1.val).comp (ofPerm d f.factorMonoRight.2) = f := by
  apply ext_of_eq
  · ext i
    simp only [factorMonoRight, comp_emb, ofPerm_emb, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, Equiv.ofBijective_apply]
    exact congrArg Fin.val (congrArg Subtype.val
      ((Finset.univ.image f.emb).orderIsoOfFin _ |>.apply_symm_apply _))
  · funext j; simp [factorMonoRight]

private lemma strictMono_eq_of_range_eq {m n : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  have hlt : ∀ {a b : Fin m → Fin n}, StrictMono a → StrictMono b →
      Set.range a = Set.range b → ∀ (k : ℕ) (hk : k < m), a ⟨k, hk⟩ ≤ b ⟨k, hk⟩ := by
    intro a b ha hb hr' k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      obtain ⟨j, hj⟩ : b ⟨k, hk⟩ ∈ Set.range a := hr' ▸ ⟨⟨k, hk⟩, rfl⟩
      by_contra hnot
      have hlt_ab : b ⟨k, hk⟩ < a ⟨k, hk⟩ := lt_of_not_ge hnot
      have hji : j < ⟨k, hk⟩ := ha.lt_iff_lt.mp (hj.symm ▸ hlt_ab)
      have hle : a j ≤ b j := ih j.val hji j.isLt
      have hbj_lt : b j < b ⟨k, hk⟩ := hb hji
      rw [hj] at hle
      exact not_lt_of_ge hle hbj_lt
  funext i; exact le_antisymm (hlt hf hg hr i.val i.isLt) (hlt hg hf hr.symm i.val i.isLt)

lemma factorMonoRight_unique {d m n : ℕ} {g₁ g₂ : MonoFIOrderedHom d m n}
    {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (h : g₁.val.comp (ofPerm d σ₁) = g₂.val.comp (ofPerm d σ₂)) :
    g₁ = g₂ ∧ σ₁ = σ₂ := by
  have hcol : g₁.val.colList = g₂.val.colList := by
    funext j; have := congrArg (fun k ↦ k.colList j) h; simpa using this
  have hrange : Set.range g₁.val.emb = Set.range g₂.val.emb := by
    ext x; simp only [Set.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨σ₂ (σ₁.symm i), ?_⟩, fun ⟨i, hi⟩ ↦ ⟨σ₁ (σ₂.symm i), ?_⟩⟩
    · have := congrArg (fun k ↦ k.emb (σ₁.symm i)) h
      simpa [comp_emb, ofPerm_emb, hi] using this.symm
    · have := congrArg (fun k ↦ k.emb (σ₂.symm i)) h
      simpa [comp_emb, ofPerm_emb, hi] using this
  have hemb : g₁.val.emb = g₂.val.emb :=
    Function.Embedding.ext (congrFun (strictMono_eq_of_range_eq g₁.property g₂.property hrange))
  have hg : g₁ = g₂ := Subtype.ext (ext_of_eq hemb hcol)
  refine ⟨hg, ?_⟩
  subst hg
  ext i
  have := congrArg (fun k ↦ k.emb i) h
  simp only [comp_emb, ofPerm_emb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
  exact congrArg Fin.val (g₁.val.emb.injective this)

lemma factorMonoRight_comp_ofPerm {d m n : ℕ} (g : MonoFIOrderedHom d m n)
    (σ : Equiv.Perm (Fin m)) :
    (g.val.comp (ofPerm d σ)).factorMonoRight = (g, σ) := by
  have h := factorMonoRight_unique ((g.val.comp (ofPerm d σ)).factorMonoRight_comp)
  exact Prod.ext h.1 h.2

/-- Equivalence between `FIOrderedHom d m n` and `MonoFIOrderedHom d m n × Equiv.Perm (Fin m)`. -/
noncomputable def equivMonoProdPerm (d m n : ℕ) :
    FIOrderedHom d m n ≃ MonoFIOrderedHom d m n × Equiv.Perm (Fin m) where
  toFun := factorMonoRight
  invFun p := p.1.val.comp (ofPerm d p.2)
  left_inv := factorMonoRight_comp
  right_inv p := factorMonoRight_comp_ofPerm p.1 p.2

/-- Finite type instance on `MonoFIOrderedHom d m n`. -/
noncomputable instance instFintypeMono : Fintype (MonoFIOrderedHom d m n) := by
  classical exact Subtype.fintype _

end NormalForm

end FIOrderedHom

/-! ### Topological $\mathrm{FI}_{d,o}$-Spaces -/

/-- A topological $\mathrm{FI}_{d,o}$-space: a covariant functor from $\mathrm{FI}_{d,o}$ to
topological spaces and continuous maps. -/
structure FIOrderedSpace (d : ℕ) : Type (v + 1) where
  /-- The underlying topological space at degree $n$. -/
  obj : ℕ → Type v
  [instTop : ∀ n, TopologicalSpace (obj n)]
  /-- The continuous transition map induced by an $\mathrm{FI}_{d,o}$-morphism. -/
  map : ∀ {m n : ℕ}, FIOrderedHom d m n → C(obj m, obj n)
  /-- Functoriality on identity morphisms. -/
  map_id : ∀ n (x : obj n), map (FIOrderedHom.id d n) x = x
  /-- Functoriality on composition of morphisms. -/
  map_comp : ∀ {k m n : ℕ} (g : FIOrderedHom d m n) (f : FIOrderedHom d k m) (x : obj k),
    map (g.comp f) x = map g (map f x)

attribute [instance] FIOrderedSpace.instTop

namespace FIOrderedSpace
variable {d : ℕ}

@[simp, grind =] lemma map_id_apply (X : FIOrderedSpace.{v} d) (n : ℕ) (x : X.obj n) :
    X.map (FIOrderedHom.id d n) x = x := X.map_id n x

@[simp, grind =] lemma map_comp_apply (X : FIOrderedSpace.{v} d) {k m n : ℕ}
    (g : FIOrderedHom d m n) (f : FIOrderedHom d k m) (x : X.obj k) :
    X.map (g.comp f) x = X.map g (X.map f x) := X.map_comp g f x

section OfInsertionMaps

variable (X : ℕ → Type v) [∀ n, TopologicalSpace (X n)]
  [∀ n, MulAction (Equiv.Perm (Fin n)) (X n)]
  [∀ n, ContinuousConstSMul (Equiv.Perm (Fin n)) (X n)]

/-- Continuous permutation action map on `X n`. -/
def permContMap {n : ℕ} (σ : Equiv.Perm (Fin n)) : C(X n, X n) :=
  ⟨fun x ↦ σ • x, continuous_const_smul σ⟩

/-- Continuous insertion at position `i` of color `j`, defined by composing `ι n j` with the
permutation `insertAtPerm i`. -/
def actInsertAt {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)]
    [∀ n, MulAction (Equiv.Perm (Fin n)) (X n)]
    [∀ n, ContinuousConstSMul (Equiv.Perm (Fin n)) (X n)]
    (ι : ∀ n, Fin d → C(X n, X (n + 1))) (n : ℕ) (i : Fin (n + 1)) (j : Fin d) :
    C(X n, X (n + 1)) :=
  (permContMap X (insertAtPerm i)).comp (ι n j)

/-- Recursive evaluation of an $\mathrm{FI}_{d,o}$-morphism from permutation actions and insertion
maps by peeling off last elements of nonempty color lists. -/
noncomputable def evalMapAux {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)]
    [∀ n, MulAction (Equiv.Perm (Fin n)) (X n)]
    [∀ n, ContinuousConstSMul (Equiv.Perm (Fin n)) (X n)]
    (ι : ∀ n, Fin d → C(X n, X (n + 1))) :
    (n : ℕ) → ∀ {m : ℕ}, FIOrderedHom d m n → C(X m, X n)
  | 0, m, f => by
      have hm : m = 0 := Nat.eq_zero_of_le_zero f.le_of_hom
      subst hm; exact permContMap X (FIOrderedHom.equivPerm d 0 f)
  | n + 1, m, f =>
      if h : m = n + 1 then by
        subst h; exact permContMap X (FIOrderedHom.equivPerm d (n + 1) f)
      else
        have hmn : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne f.le_of_hom h)
        let j := (f.exists_colList_ne_nil hmn).choose
        have hj : f.colList j ≠ [] := (f.exists_colList_ne_nil hmn).choose_spec
        (actInsertAt ι n ((f.colList j).getLast hj) j).comp (evalMapAux ι n (f.peelLast j hj))

private lemma insertAtPerm_mul_extendPerm_swap {n : ℕ} {i₁ i₂ : Fin (n + 2)} (hi : i₁ ≠ i₂) :
    (insertAtPerm i₂ * extendPerm (insertAtPerm (FIOrderedHom.succAbovePre hi))) *
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) =
      insertAtPerm i₁ * extendPerm (insertAtPerm (FIOrderedHom.succAbovePre hi.symm)) := by
  set p := FIOrderedHom.succAbovePre hi
  set q := FIOrderedHom.succAbovePre hi.symm
  have h1 : i₂.succAbove p = i₁ := FIOrderedHom.succAbove_succAbovePre hi
  have h2 : i₁.succAbove q = i₂ := FIOrderedHom.succAbove_succAbovePre hi.symm
  have h3 : p.predAbove i₂ = q := Fin.succAbove_right_injective (p := i₁) (by
    rw [h2, ← h1]; exact Fin.succAbove_succAbove_predAbove i₂ p)
  ext k
  refine Fin.lastCases ?_ (fun a ↦ Fin.lastCases ?_ (fun k' ↦ ?_) a) k
  · simp [h1]
  · simp [h2]
  · have hne1 : k'.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h ↦
      Fin.castSucc_ne_last k' (Fin.castSucc_injective _ h)
    have hne2 : k'.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      extendPerm_castSucc, insertAtPerm_castSucc]
    exact congrArg Fin.val (by
      rw [← h3, ← h1]; exact (Fin.succAbove_succAbove_succAbove_predAbove i₂ p k').symm)

section Coherent
variable {X} (ι : ∀ n, Fin d → C(X n, X (n + 1)))

private lemma evalMapAux_succ_of_ne {n m : ℕ} (f : FIOrderedHom d m (n + 1)) (h : m ≠ n + 1)
    (x : X m) :
    have hmn : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne f.le_of_hom h)
    let j := (f.exists_colList_ne_nil hmn).choose
    have hj : f.colList j ≠ [] := (f.exists_colList_ne_nil hmn).choose_spec
    evalMapAux ι (n + 1) f x =
      actInsertAt ι n ((f.colList j).getLast hj) j (evalMapAux ι n (f.peelLast j hj) x) := by
  simp only [evalMapAux, h, ↓reduceDIte, ContinuousMap.comp_apply]

private lemma evalMapAux_ofPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : X n) :
    evalMapAux ι n (FIOrderedHom.ofPerm d σ) x = σ • x := by
  cases n <;> simp [evalMapAux, permContMap]

variable (hι_perm : ∀ n (σ : Equiv.Perm (Fin n)) (j : Fin d) (x : X n),
    ι n j (σ • x) = extendPerm σ • ι n j x)
  (hι_swap : ∀ n {j l : Fin d}, j ≠ l → ∀ x : X n,
    (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) • ι (n + 1) l (ι n j x) =
      ι (n + 1) j (ι n l x))
include hι_perm hι_swap

private lemma actInsertAt_comm {n : ℕ} {i₁ i₂ : Fin (n + 2)} {j₁ j₂ : Fin d}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) (x : X n) :
    actInsertAt ι (n + 1) i₂ j₂ (actInsertAt ι n (FIOrderedHom.succAbovePre hi) j₁ x) =
      actInsertAt ι (n + 1) i₁ j₁ (actInsertAt ι n (FIOrderedHom.succAbovePre hi.symm) j₂ x) := by
  simp only [actInsertAt, ContinuousMap.comp_apply, permContMap, ContinuousMap.coe_mk]
  rw [hι_perm, hι_perm, ← mul_smul, ← mul_smul, ← hι_swap n hj x, ← mul_smul,
    ← insertAtPerm_mul_extendPerm_swap hi.symm]

private lemma evalMapAux_insertAt_comp :
    ∀ (n : ℕ) {m : ℕ} (i : Fin (n + 1)) (j : Fin d) (g : FIOrderedHom d m n) (x : X m),
      evalMapAux ι (n + 1) ((FIOrderedHom.insertAt n i j).comp g) x =
        actInsertAt ι n i j (evalMapAux ι n g x) := by
  intro n; induction n with
  | zero =>
    intro m i j g x
    set f := (FIOrderedHom.insertAt 0 i j).comp g
    have hne : m ≠ 1 := by have := g.le_of_hom; omega
    rw [evalMapAux_succ_of_ne ι f hne x]
    set hmn : m ≤ 0 := Nat.le_of_lt_succ (lt_of_le_of_ne f.le_of_hom hne)
    set j₀ := (f.exists_colList_ne_nil hmn).choose
    have hj₀ : f.colList j₀ ≠ [] := (f.exists_colList_ne_nil hmn).choose_spec
    have hj₀j : j₀ = j := by
      by_contra hne_j
      have hcol : f.colList j₀ = (g.colList j₀).map i.succAbove := by
        simp [f, FIOrderedHom.comp_colList, FIOrderedHom.insertAt_colList, hne_j]
      have hnil : g.colList j₀ = [] := List.eq_nil_iff_forall_not_mem.mpr fun y _ ↦ Fin.elim0 y
      exact hj₀ (by rw [hcol, hnil, List.map_nil])
    obtain ⟨hj', hi', hg'⟩ := FIOrderedHom.eq_insertAt_comp_iff (f := f) rfl
    have heq : ∀ {a b : Fin d} (hab : a = b) (ha : f.colList a ≠ []) (hb : f.colList b ≠ []),
        actInsertAt ι 0 ((f.colList a).getLast ha) a (evalMapAux ι 0 (f.peelLast a ha) x) =
          actInsertAt ι 0 ((f.colList b).getLast hb) b (evalMapAux ι 0 (f.peelLast b hb) x) := by
      intro _ _ hab _ _; subst hab; rfl
    rw [heq hj₀j hj₀ hj', ← hi', ← hg']
  | succ n ih =>
    intro m i j g x
    set f := (FIOrderedHom.insertAt (n + 1) i j).comp g
    have hne : m ≠ n + 2 := by have := g.le_of_hom; omega
    rw [evalMapAux_succ_of_ne ι f hne x]
    set hmn : m ≤ n + 1 := Nat.le_of_lt_succ (lt_of_le_of_ne f.le_of_hom hne)
    set j₀ := (f.exists_colList_ne_nil hmn).choose
    have hj₀ : f.colList j₀ ≠ [] := (f.exists_colList_ne_nil hmn).choose_spec
    obtain ⟨hj, hi, hg⟩ := FIOrderedHom.eq_insertAt_comp_iff (f := f) rfl
    by_cases hj₀j : j₀ = j
    · have heq : ∀ {a b : Fin d} (hab : a = b) (ha : f.colList a ≠ []) (hb : f.colList b ≠ []),
          actInsertAt ι (n + 1) ((f.colList a).getLast ha) a
              (evalMapAux ι (n + 1) (f.peelLast a ha) x) =
            actInsertAt ι (n + 1) ((f.colList b).getLast hb) b
              (evalMapAux ι (n + 1) (f.peelLast b hb) x) := by
        intro _ _ hab _ _; subst hab; rfl
      rw [heq hj₀j hj₀ hj, ← hi, ← hg]
    · obtain ⟨hii, h, hg_eq, hf₀_eq⟩ := FIOrderedHom.peelLast_peelLast_comm f hj₀j hj₀ hj
      rw [hf₀_eq, ih _ _ h x, hi, hg, hg_eq, ih _ _ h x]
      exact (actInsertAt_comm ι hι_perm hι_swap hii hj₀j (evalMapAux ι n h x)).symm

private lemma evalMapAux_ofPerm_comp :
    ∀ (n : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin n)) (f : FIOrderedHom d m n) (x : X m),
      evalMapAux ι n ((FIOrderedHom.ofPerm d σ).comp f) x = σ • evalMapAux ι n f x := by
  intro n; induction n with
  | zero =>
    intro m σ f x
    have hm : m = 0 := Nat.eq_zero_of_le_zero f.le_of_hom
    subst hm
    have hf : f = FIOrderedHom.ofPerm d (FIOrderedHom.equivPerm d 0 f) :=
      ((FIOrderedHom.equivPerm d 0).symm_apply_apply f).symm
    conv_lhs => rw [hf, ← FIOrderedHom.ofPerm_mul, evalMapAux_ofPerm]
    conv_rhs => rw [hf, evalMapAux_ofPerm]
    exact mul_smul σ _ x
  | succ n ih =>
    intro m σ f x
    by_cases hm : m = n + 1
    · subst hm
      have hf : f = FIOrderedHom.ofPerm d (FIOrderedHom.equivPerm d (n + 1) f) :=
        ((FIOrderedHom.equivPerm d (n + 1)).symm_apply_apply f).symm
      conv_lhs => rw [hf, ← FIOrderedHom.ofPerm_mul, evalMapAux_ofPerm]
      conv_rhs => rw [hf, evalMapAux_ofPerm]
      exact mul_smul σ _ x
    · have hmn : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne f.le_of_hom hm)
      obtain ⟨i, j, g, rfl⟩ := FIOrderedHom.exists_insertAt_comp f hmn
      obtain ⟨τ, hτ⟩ := exists_mul_insertAtPerm σ i
      have hcomp : (FIOrderedHom.ofPerm d σ).comp (FIOrderedHom.insertAt n i j) =
          (FIOrderedHom.insertAt n (σ i) j).comp (FIOrderedHom.ofPerm d τ) := by
        rw [FIOrderedHom.insertAt_eq_ofPerm_comp_insertStep, ← FIOrderedHom.comp_assoc,
          ← FIOrderedHom.ofPerm_mul, hτ, FIOrderedHom.ofPerm_mul, FIOrderedHom.comp_assoc,
          ← FIOrderedHom.insertStep_comp_ofPerm, ← FIOrderedHom.comp_assoc,
          ← FIOrderedHom.insertAt_eq_ofPerm_comp_insertStep]
      rw [← FIOrderedHom.comp_assoc, hcomp, FIOrderedHom.comp_assoc,
        evalMapAux_insertAt_comp ι hι_perm hι_swap, evalMapAux_insertAt_comp ι hι_perm hι_swap,
        ih τ g x]
      simp only [actInsertAt, ContinuousMap.comp_apply, permContMap, ContinuousMap.coe_mk]
      rw [hι_perm, ← mul_smul, ← hτ, mul_smul]

private lemma evalMapAux_comp :
    ∀ (n : ℕ) {k m : ℕ} (g : FIOrderedHom d m n) (f : FIOrderedHom d k m) (x : X k),
      evalMapAux ι n (g.comp f) x = evalMapAux ι n g (evalMapAux ι m f x) := by
  intro n; induction n with
  | zero =>
    intro k m g f x
    have hm : m = 0 := Nat.eq_zero_of_le_zero g.le_of_hom
    subst hm
    have hg : g = FIOrderedHom.ofPerm d (FIOrderedHom.equivPerm d 0 g) :=
      ((FIOrderedHom.equivPerm d 0).symm_apply_apply g).symm
    conv_lhs => rw [hg]
    conv_rhs => rw [hg, evalMapAux_ofPerm]
    exact evalMapAux_ofPerm_comp ι hι_perm hι_swap 0 _ f x
  | succ n ih =>
    intro k m g f x
    by_cases hm : m = n + 1
    · subst hm
      have hg : g = FIOrderedHom.ofPerm d (FIOrderedHom.equivPerm d (n + 1) g) :=
        ((FIOrderedHom.equivPerm d (n + 1)).symm_apply_apply g).symm
      conv_lhs => rw [hg]
      conv_rhs => rw [hg, evalMapAux_ofPerm]
      exact evalMapAux_ofPerm_comp ι hι_perm hι_swap (n + 1) _ f x
    · have hmn : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne g.le_of_hom hm)
      obtain ⟨i, j, g', rfl⟩ := FIOrderedHom.exists_insertAt_comp g hmn
      rw [FIOrderedHom.comp_assoc, evalMapAux_insertAt_comp ι hι_perm hι_swap,
        evalMapAux_insertAt_comp ι hι_perm hι_swap, ih g' f x]

variable (X) in
/-- Construct a topological $\mathrm{FI}_{d,o}$-space from a sequence of $\mathfrak{S}_n$-spaces
equipped with continuous insertion maps $\iota_{n, j} : X_n \to X_{n+1}$ commuting with extended
permutations and satisfying the adjacent-transposition relation for distinct colors. -/
noncomputable def ofInsertionMaps : FIOrderedSpace.{v} d where
  obj := X
  map {m n} f := evalMapAux ι n f
  map_id n x := by
    rw [← FIOrderedHom.ofPerm_one, evalMapAux_ofPerm, one_smul]
  map_comp g f x := by exact evalMapAux_comp ι hι_perm hι_swap _ g f x

variable (X) in
lemma ofInsertionMaps_obj (n : ℕ) :
    (ofInsertionMaps X ι hι_perm hι_swap).obj n = X n := rfl

variable (X) in
@[simp, grind =] lemma ofInsertionMaps_map_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : X n) :
    (ofInsertionMaps X ι hι_perm hι_swap).map (FIOrderedHom.ofPerm d σ) x = σ • x := by
  exact evalMapAux_ofPerm ι n σ x

variable (X) in
@[simp, grind =] lemma ofInsertionMaps_map_insertAt (n : ℕ) (i : Fin (n + 1)) (j : Fin d)
    (x : X n) :
    (ofInsertionMaps X ι hι_perm hι_swap).map (FIOrderedHom.insertAt n i j) x =
      insertAtPerm i • ι n j x := by
  have h : FIOrderedHom.insertAt n i j =
      (FIOrderedHom.insertAt n i j).comp (FIOrderedHom.id d n) := (FIOrderedHom.comp_id _).symm
  change evalMapAux ι (n + 1) (FIOrderedHom.insertAt n i j) x = insertAtPerm i • ι n j x
  rw [h, evalMapAux_insertAt_comp ι hι_perm hι_swap, ← FIOrderedHom.ofPerm_one, evalMapAux_ofPerm,
    one_smul]
  rfl

variable (X) in
@[simp, grind =] lemma ofInsertionMaps_map_insertStep (n : ℕ) (j : Fin d) (x : X n) :
    (ofInsertionMaps X ι hι_perm hι_swap).map (FIOrderedHom.insertStep n j) x = ι n j x := by
  rw [← FIOrderedHom.insertAt_last, ofInsertionMaps_map_insertAt, insertAtPerm_eq_one_of_last,
    one_smul]

end Coherent

end OfInsertionMaps

end FIOrderedSpace

end RepresentationStability
