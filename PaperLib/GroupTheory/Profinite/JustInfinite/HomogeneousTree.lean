module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.RegularBranch
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Spherically Homogeneous Rooted Trees, Branch Groups, and Regular Tree Bridge

This module develops spherically homogeneous rooted trees $T_m$ indexed by a branching sequence
$m : \mathbb{N} \to \mathbb{N}$, their automorphism groups $\mathrm{Aut}(T_m)$, rigid stabilizers,
the intrinsic class `PaperLib.Group.IsBranchGroup`, a canonical bridge from `TreeAut X`, and
positive and negative witnesses.

1. **Vertices and levels**: `PaperLib.HomogeneousTree.Vertex m`, `LevelVertex m n`, product
   cardinality `card_levelVertex`, and exponential bound `two_pow_le_card_levelVertex`.
2. **Automorphism group $\mathrm{Aut}(T_m)$**: `IsTreeAutPerm`, `Aut m` with `Group`,
   `EquivLike`, `FunLike`, `MulAction` on vertices and levels, `Aut.coordPerm`, spherical
   transitivity `Aut.isSphericallyTransitive_id`, and `Aut.rigidLevelStabilizer_eq_levelStabilizer`.
3. **Stabilizers and rigid stabilizers**: `vertexStabilizer`, `levelStabilizer`,
   `rigidVertexStabilizer`, `rigidLevelStabilizer`, `IsSphericallyTransitive`, disjoint-subtree
   commutativity, conjugation equivariance, normality, trivial intersections, product
   decomposition `rigidLevelStabilizerMulEquiv`, and infinitude criteria.
4. **Branch groups and `TreeAut X` bridge**: `PaperLib.Group.IsBranchGroup`, obstructions for
   finite, commutative, and virtually abelian groups, `PaperLib.TreeAut.toHomogeneousAut` and
   `PaperLib.TreeAut.IsRegularBranch.isBranchGroup`, and concrete positive/negative witnesses.

## Main declarations

- `PaperLib.HomogeneousTree.Vertex`, `PaperLib.HomogeneousTree.LevelVertex`,
  `PaperLib.HomogeneousTree.levelVertexEquivPiFin`, `PaperLib.HomogeneousTree.card_levelVertex`,
  `PaperLib.HomogeneousTree.two_pow_le_card_levelVertex`,
  `PaperLib.HomogeneousTree.IsTreeAutPerm`, `PaperLib.HomogeneousTree.autSubgroup`,
  `PaperLib.HomogeneousTree.Aut`, `PaperLib.HomogeneousTree.Aut.levelHom`,
  `PaperLib.HomogeneousTree.Aut.coordPerm`,
  `PaperLib.HomogeneousTree.Aut.isSphericallyTransitive_id`,
  `PaperLib.HomogeneousTree.Aut.rigidLevelStabilizer_eq_levelStabilizer`
- `PaperLib.HomogeneousTree.vertexStabilizer`, `PaperLib.HomogeneousTree.levelStabilizer`,
  `PaperLib.HomogeneousTree.rigidVertexStabilizer`,
  `PaperLib.HomogeneousTree.rigidLevelStabilizer`,
  `PaperLib.HomogeneousTree.IsSphericallyTransitive`,
  `PaperLib.HomogeneousTree.commute_of_mem_rigidVertexStabilizer_of_not_prefix`,
  `PaperLib.HomogeneousTree.rigidVertexStabilizer_conj`,
  `PaperLib.HomogeneousTree.rigidLevelStabilizer_normal`,
  `PaperLib.HomogeneousTree.rigidVertexStabilizer_inf_eq_bot_of_ne`,
  `PaperLib.HomogeneousTree.rigidLevelStabilizer_infinite_of_finiteIndex`,
  `PaperLib.HomogeneousTree.IsSphericallyTransitive.infinite`,
  `PaperLib.HomogeneousTree.rigidLevelStabilizerMulEquiv`
- `PaperLib.Group.IsBranchGroup`, `PaperLib.Group.isBranchGroup_def`,
  `PaperLib.Group.isBranchGroup_iff`, `PaperLib.Group.IsBranchGroup.infinite`,
  `PaperLib.Group.IsBranchGroup.of_mulEquiv`, `PaperLib.MulEquiv.isBranchGroup_iff`,
  `PaperLib.Group.not_isBranchGroup_of_finite`,
  `PaperLib.Group.not_isBranchGroup_of_isMulCommutative`,
  `PaperLib.Group.not_isBranchGroup_of_isVirtuallyAbelian`,
  `PaperLib.Group.isBranchGroup_homogeneousAut`
- `PaperLib.TreeAut.vertexEquiv`, `PaperLib.TreeAut.levelVertexEquiv`,
  `PaperLib.TreeAut.toHomogeneousAutEquiv`, `PaperLib.TreeAut.toHomogeneousAut`,
  `PaperLib.TreeAut.isLevelTransitive_iff_isSphericallyTransitive`,
  `PaperLib.TreeAut.subgroupOf_rigidVertexStabilizer_eq`,
  `PaperLib.TreeAut.IsRegularBranch.isBranchGroup`,
  `PaperLib.Group.isBranchGroup_treeAut_of_two_le_card`,
  `PaperLib.Group.isBranchGroup_treeAut`, `PaperLib.Group.not_isBranchGroup_unit`,
  `PaperLib.Group.not_isBranchGroup_multiplicative_int`,
  `PaperLib.Group.not_isBranchGroup_dihedralGroup_zero`

## References

* Alexey Talambutsa, *On the word problem for just infinite groups*, arXiv:2512.24266 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Spherically Homogeneous Rooted Tree Vertices and Levels -/

namespace HomogeneousTree

/-- Vertices of the spherically homogeneous rooted tree $T_m$ with branching-degree sequence
$m : \mathbb{N} \to \mathbb{N}$. -/
@[expose] def Vertex (m : ℕ → ℕ) : Type :=
  { l : List ℕ // ∀ (i : ℕ) (hi : i < l.length), l[i] < m i }

namespace Vertex

/-- Decidable equality on `HomogeneousTree.Vertex m`. -/
instance instDecidableEq (m : ℕ → ℕ) : DecidableEq (Vertex m) :=
  inferInstanceAs (DecidableEq { l : List ℕ // ∀ (i : ℕ) (hi : i < l.length), l[i] < m i })

/-- Extensionality for `HomogeneousTree.Vertex m` via equality of underlying lists. -/
@[ext]
theorem ext {m : ℕ → ℕ} {u v : Vertex m} (h : u.val = v.val) : u = v := Subtype.ext h

/-- The root vertex `[]` of `HomogeneousTree.Vertex m`. -/
def root (m : ℕ → ℕ) : Vertex m := ⟨[], fun _ hi ↦ by simp at hi⟩

/-- Underlying list of `Vertex.root m` is `[]`. -/
@[simp] theorem root_val (m : ℕ → ℕ) : (root m).val = [] := by rfl

/-- Inhabited instance on `HomogeneousTree.Vertex m`, witnessed by `Vertex.root m`. -/
instance instInhabited (m : ℕ → ℕ) : Inhabited (Vertex m) := ⟨root m⟩

/-- Depth (list length) of a vertex `v : HomogeneousTree.Vertex m`. -/
def length {m : ℕ → ℕ} (v : Vertex m) : ℕ := v.val.length

/-- Definitional unfolding of `Vertex.length`. -/
theorem length_def {m : ℕ → ℕ} (v : Vertex m) : v.length = v.val.length := by rfl
/-- The root vertex has length `0`. -/
@[simp] theorem length_root (m : ℕ → ℕ) : (root m).length = 0 := by rfl

/-- Characterization of `v = Vertex.root m` via `v.val = []`. -/
@[simp]
theorem eq_root_iff {m : ℕ → ℕ} {v : Vertex m} : v = root m ↔ v.val = [] :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ ext h⟩

/-- Prefix order on `HomogeneousTree.Vertex m`: `u.IsPrefix v` holds iff `u.val <+: v.val`. -/
def IsPrefix {m : ℕ → ℕ} (u v : Vertex m) : Prop := u.val <+: v.val

/-- Definitional unfolding of `Vertex.IsPrefix`. -/
theorem isPrefix_def {m : ℕ → ℕ} (u v : Vertex m) : u.IsPrefix v = (u.val <+: v.val) := by rfl
/-- `u.IsPrefix v` holds iff `u.val <+: v.val`. -/
@[simp] theorem isPrefix_iff {m : ℕ → ℕ} {u v : Vertex m} : u.IsPrefix v ↔ u.val <+: v.val := .rfl
/-- The root vertex is a prefix of every vertex. -/
theorem root_isPrefix {m : ℕ → ℕ} (v : Vertex m) : (root m).IsPrefix v := List.nil_prefix

/-- Truncate a vertex `v : HomogeneousTree.Vertex m` to its prefix of length at most `k`. -/
def take {m : ℕ → ℕ} (v : Vertex m) (k : ℕ) : Vertex m :=
  ⟨v.val.take k, fun i hi ↦ by
    rw [List.getElem_take]; exact v.property i (lt_of_lt_of_le hi (List.length_take_le' _ _))⟩

/-- Underlying list of `v.take k` is `v.val.take k`. -/
@[simp] theorem take_val {m : ℕ → ℕ} (v : Vertex m) (k : ℕ) :
    (v.take k).val = v.val.take k := by rfl

/-- Length of `v.take k` when `k ≤ v.val.length`. -/
theorem length_take_of_le {m : ℕ → ℕ} (v : Vertex m) {k : ℕ} (hk : k ≤ v.val.length) :
    (v.take k).val.length = k := by rw [take_val, List.length_take, Nat.min_eq_left hk]

/-- `v.take k` is a prefix of `v`. -/
theorem take_prefix {m : ℕ → ℕ} (v : Vertex m) (k : ℕ) : (v.take k).val <+: v.val :=
  List.take_prefix k v.val

end Vertex

/-- Level-$n$ vertices of the spherically homogeneous rooted tree $T_m$. -/
@[expose] def LevelVertex (m : ℕ → ℕ) (n : ℕ) : Type := { v : Vertex m // v.val.length = n }

namespace LevelVertex

/-- Decidable equality on `HomogeneousTree.LevelVertex m n`. -/
instance instDecidableEq (m : ℕ → ℕ) (n : ℕ) : DecidableEq (LevelVertex m n) :=
  inferInstanceAs (DecidableEq { v : Vertex m // v.val.length = n })

/-- Extensionality for `HomogeneousTree.LevelVertex m n`. -/
@[ext]
theorem ext {m : ℕ → ℕ} {n : ℕ} {u v : LevelVertex m n} (h : u.val = v.val) : u = v := Subtype.ext h

/-- Underlying list length of a level-`n` vertex equals `n`. -/
@[simp] theorem val_length {m : ℕ → ℕ} {n : ℕ} (v : LevelVertex m n) :
    v.val.val.length = n := v.property

end LevelVertex

/-- Canonical bijection identifying `LevelVertex m n` with `∀ i : Fin n, Fin (m i)`. -/
def levelVertexEquivPiFin (m : ℕ → ℕ) (n : ℕ) : LevelVertex m n ≃ ∀ i : Fin n, Fin (m i) where
  toFun v i :=
    ⟨v.val.val[i.val]'(v.property.symm ▸ i.isLt), v.val.property i.val (v.property.symm ▸ i.isLt)⟩
  invFun f :=
    ⟨⟨List.ofFn (fun i : Fin n ↦ (f i).val), fun i hi ↦ by
        have hlt : i < n := by simpa only [List.length_ofFn] using hi
        rw [List.getElem_ofFn]; exact (f ⟨i, hlt⟩).isLt⟩,
      List.length_ofFn⟩
  left_inv v := LevelVertex.ext <| Vertex.ext <| List.ext_getElem (by simp) fun i _ _ ↦ by simp
  right_inv f := funext fun i ↦ Fin.ext (by simp)

/-- Evaluation of `levelVertexEquivPiFin m n` at coordinate `i`. -/
@[simp] theorem levelVertexEquivPiFin_apply (m : ℕ → ℕ) (n : ℕ) (v : LevelVertex m n) (i : Fin n) :
    (levelVertexEquivPiFin m n v i).val = v.val.val[i.val]'(v.property.symm ▸ i.isLt) := by rfl

/-- Definitional unfolding of `HomogeneousTree.levelVertexEquivPiFin`. -/
theorem levelVertexEquivPiFin_def (m : ℕ → ℕ) (n : ℕ) (v : LevelVertex m n) :
    levelVertexEquivPiFin m n v = fun i : Fin n ↦
      ⟨v.val.val[i.val]'(v.property.symm ▸ i.isLt),
        v.val.property i.val (v.property.symm ▸ i.isLt)⟩ := by rfl

/-- Underlying vertex coordinate list of `(levelVertexEquivPiFin m n).symm f`. -/
@[simp] theorem levelVertexEquivPiFin_symm_apply_val (m : ℕ → ℕ) (n : ℕ)
    (f : ∀ i : Fin n, Fin (m i)) :
    ((levelVertexEquivPiFin m n).symm f).val.val = List.ofFn (fun i : Fin n ↦ (f i).val) := by rfl

/-- `Fintype` instance on `HomogeneousTree.LevelVertex m n`. -/
instance instFintypeLevelVertex (m : ℕ → ℕ) (n : ℕ) : Fintype (LevelVertex m n) :=
  Fintype.ofEquiv (∀ i : Fin n, Fin (m i)) (levelVertexEquivPiFin m n).symm

/-- Whenever `∀ k, 0 < m k`, `LevelVertex m n` is nonempty at every level `n`. -/
theorem nonempty_levelVertex {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (n : ℕ) :
    Nonempty (LevelVertex m n) :=
  ⟨(levelVertexEquivPiFin m n).symm (fun i ↦ ⟨0, hm i.val⟩)⟩

/-- Cardinality of level $n$ in $T_m$: `Fintype.card (LevelVertex m n) = ∏ i : Fin n, m i`. -/
theorem card_levelVertex (m : ℕ → ℕ) (n : ℕ) :
    Fintype.card (LevelVertex m n) = ∏ i : Fin n, m i := by
  rw [Fintype.card_congr (levelVertexEquivPiFin m n), Fintype.card_pi]
  simp only [Fintype.card_fin]

/-- When `∀ k, 2 ≤ m k`, level `n` contains at least `2 ^ n` vertices. -/
theorem two_pow_le_card_levelVertex {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    2 ^ n ≤ Fintype.card (LevelVertex m n) := by
  rw [card_levelVertex]
  calc
    2 ^ n = ∏ _ : Fin n, 2 := by simp
    _ ≤ ∏ i : Fin n, m i := Finset.prod_le_prod fun i _ ↦ hm i.val

/-! ### 2. Rooted Tree Automorphisms of $T_m$ -/

/-- A permutation `g : Equiv.Perm (Vertex m)` is a rooted tree automorphism of $T_m$ if it
preserves vertex lengths and prefixes. -/
@[expose] def IsTreeAutPerm (m : ℕ → ℕ) (g : Equiv.Perm (Vertex m)) : Prop :=
  (∀ v : Vertex m, (g v).val.length = v.val.length) ∧
    ∀ ⦃u v : Vertex m⦄, u.val <+: v.val → (g u).val <+: (g v).val

/-- Definitional unfolding of `IsTreeAutPerm m g`. -/
theorem isTreeAutPerm_def (m : ℕ → ℕ) (g : Equiv.Perm (Vertex m)) :
    IsTreeAutPerm m g =
      ((∀ v : Vertex m, (g v).val.length = v.val.length) ∧
        ∀ ⦃u v : Vertex m⦄, u.val <+: v.val → (g u).val <+: (g v).val) := rfl

/-- Characterization of `IsTreeAutPerm m g`. -/
@[grind =]
theorem isTreeAutPerm_iff {m : ℕ → ℕ} {g : Equiv.Perm (Vertex m)} :
    IsTreeAutPerm m g ↔
      (∀ v : Vertex m, (g v).val.length = v.val.length) ∧
        ∀ ⦃u v : Vertex m⦄, u.val <+: v.val → (g u).val <+: (g v).val := Iff.rfl

/-- The identity permutation of `Vertex m` is a rooted tree automorphism. -/
theorem isTreeAutPerm_one (m : ℕ → ℕ) : IsTreeAutPerm m (1 : Equiv.Perm (Vertex m)) :=
  ⟨fun _ ↦ rfl, fun _ _ h ↦ h⟩

/-- Subgroup $\mathrm{Aut}(T_m) \le \mathrm{Sym}(\mathrm{Vertex}(T_m))$ of length- and
prefix-preserving permutations of `Vertex m`. -/
@[expose] def autSubgroup (m : ℕ → ℕ) : Subgroup (Equiv.Perm (Vertex m)) where
  carrier := { g | IsTreeAutPerm m g }
  one_mem' := isTreeAutPerm_one m
  mul_mem' hg hh := ⟨fun v ↦ (hg.1 _).trans (hh.1 v), fun _ _ huv ↦ hg.2 (hh.2 huv)⟩
  inv_mem' {g} hg := by
    refine ⟨fun v ↦ by simpa using (hg.1 (g⁻¹ v)).symm, fun v w hvw ↦ ?_⟩
    have hlen_v : (g⁻¹ v).val.length = v.val.length := by simpa using (hg.1 (g⁻¹ v)).symm
    have hle : (g⁻¹ v).val.length ≤ (g⁻¹ w).val.length := by
      rw [hlen_v, show (g⁻¹ w).val.length = w.val.length by simpa using (hg.1 (g⁻¹ w)).symm]
      exact hvw.length_le
    let u : Vertex m := (g⁻¹ w).take (g⁻¹ v).val.length
    have hgu_pref : (g u).val <+: w.val :=
      by simpa [u] using hg.2 ((g⁻¹ w).take_prefix (g⁻¹ v).val.length)
    have hgu_eq : g u = v := Vertex.ext <| by
      rw [List.prefix_iff_eq_take.mp hgu_pref, hg.1, Vertex.take_val, List.length_take,
        Nat.min_eq_left hle, hlen_v, ← List.prefix_iff_eq_take.mp hvw]
    exact (show u = g⁻¹ v from g.injective (by simpa using hgu_eq)) ▸
      (g⁻¹ w).take_prefix (g⁻¹ v).val.length

/-- Membership characterization for `autSubgroup m`. -/
@[simp]
theorem mem_autSubgroup_iff {m : ℕ → ℕ} {g : Equiv.Perm (Vertex m)} :
    g ∈ autSubgroup m ↔ IsTreeAutPerm m g := Iff.rfl

/-- Group $\mathrm{Aut}(T_m)$ of automorphisms of the spherically homogeneous rooted tree $T_m$.
-/
@[expose] def Aut (m : ℕ → ℕ) : Type := ↥(autSubgroup m)

namespace Aut

variable {m : ℕ → ℕ}

/-- Group structure on `HomogeneousTree.Aut m`. -/
instance instGroup : Group (Aut m) := Subgroup.toGroup (autSubgroup m)

/-- Inhabited instance on `HomogeneousTree.Aut m`, witnessed by `1`. -/
instance instInhabited : Inhabited (Aut m) := ⟨1⟩

/-- Equivalence-like coercion of `HomogeneousTree.Aut m` to permutations of `Vertex m`. -/
instance instEquivLike : EquivLike (Aut m) (Vertex m) (Vertex m) where
  coe g := g.val
  inv g := g.val.symm
  left_inv g := g.val.left_inv
  right_inv g := g.val.right_inv
  coe_injective' _ _ heq _ := Subtype.ext (Equiv.ext (congrFun heq))

/-- Function-like coercion of `HomogeneousTree.Aut m` to `Vertex m → Vertex m`. -/
instance instFunLike : FunLike (Aut m) (Vertex m) (Vertex m) := EquivLike.toFunLike

/-- Canonical subgroup inclusion `Aut m →* Equiv.Perm (Vertex m)`. -/
def toPerm (m : ℕ → ℕ) : Aut m →* Equiv.Perm (Vertex m) := (autSubgroup m).subtype

/-- Definitional unfolding of `Aut.toPerm`. -/
theorem toPerm_def (g : Aut m) : toPerm m g = g.val := by rfl
/-- Evaluation of `Aut.toPerm` at `v`. -/
@[simp] theorem toPerm_apply (g : Aut m) (v : Vertex m) : toPerm m g v = g v := by rfl

/-- `Aut.toPerm m` is injective. -/
theorem toPerm_injective : Function.Injective (toPerm m) := Subtype.val_injective

/-- Extensionality for `HomogeneousTree.Aut m`. -/
@[ext]
theorem ext {g h : Aut m} (H : ∀ v : Vertex m, g v = h v) : g = h := DFunLike.ext g h H

/-- Natural left action of `HomogeneousTree.Aut m` on `Vertex m`. -/
instance instMulActionVertex : MulAction (Aut m) (Vertex m) where
  smul g v := g v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Scalar action of `g : Aut m` on `v : Vertex m` is `g v`. -/
theorem smul_vertex_def (g : Aut m) (v : Vertex m) : g • v = g v := rfl
/-- The identity automorphism fixes every vertex. -/
@[simp] theorem one_apply (v : Vertex m) : (1 : Aut m) v = v := rfl
/-- Multiplication in `Aut m` acts by composition. -/
@[simp] theorem mul_apply (g h : Aut m) (v : Vertex m) : (g * h) v = g (h v) := rfl
/-- Left inverse cancellation for `Aut m`. -/
@[simp] theorem inv_apply_self (g : Aut m) (v : Vertex m) :
    g⁻¹ (g v) = v := g.val.symm_apply_apply v
/-- Right inverse cancellation for `Aut m`. -/
@[simp] theorem apply_inv_self (g : Aut m) (v : Vertex m) :
    g (g⁻¹ v) = v := g.val.apply_symm_apply v
/-- Equivalence `g⁻¹ u = v ↔ u = g v` for `Aut m`. -/
theorem inv_apply_eq_iff (g : Aut m) {u v : Vertex m} : g⁻¹ u = v ↔ u = g v := g.val.symm_apply_eq
/-- Automorphisms in `Aut m` preserve vertex length. -/
@[simp] theorem length_apply (g : Aut m) (v : Vertex m) :
    (g v).val.length = v.val.length := g.property.1 v

/-- Automorphisms in `Aut m` fix the root vertex. -/
@[simp] theorem apply_root (g : Aut m) : g (Vertex.root m) = Vertex.root m :=
  Vertex.ext <| List.length_eq_zero_iff.mp <| by rw [length_apply, Vertex.root_val, List.length_nil]

/-- Every automorphism in `Aut m` preserves prefixes. -/
theorem isPrefix_apply (g : Aut m) {u v : Vertex m} (h : u.val <+: v.val) :
    (g u).val <+: (g v).val := g.property.2 h

/-- Automorphisms in `Aut m` preserve and reflect prefixes. -/
@[simp]
theorem prefix_iff (g : Aut m) {u v : Vertex m} : (g u).val <+: (g v).val ↔ u.val <+: v.val :=
  ⟨fun h ↦ by simpa using g⁻¹.isPrefix_apply h, fun h ↦ g.isPrefix_apply h⟩

/-- Every automorphism in `Aut m` is bijective on `Vertex m`. -/
theorem bijective (g : Aut m) : Function.Bijective g := EquivLike.bijective g

/-- Level-$n$ action homomorphism `Aut m →* Equiv.Perm (LevelVertex m n)`. -/
@[expose] def levelHom (m : ℕ → ℕ) (n : ℕ) : Aut m →* Equiv.Perm (LevelVertex m n) where
  toFun g :=
    { toFun := fun v ↦ ⟨g v.val, (g.length_apply v.val).trans v.property⟩
      invFun := fun v ↦ ⟨g⁻¹ v.val, (g⁻¹.length_apply v.val).trans v.property⟩
      left_inv := fun v ↦ LevelVertex.ext (inv_apply_self g v.val)
      right_inv := fun v ↦ LevelVertex.ext (apply_inv_self g v.val) }
  map_one' := by ext1 v; rfl
  map_mul' _ _ := by ext1 v; rfl

/-- Underlying vertex of `Aut.levelHom m n g v` is `g v.val`. -/
@[simp] theorem levelHom_apply_val (n : ℕ) (g : Aut m) (v : LevelVertex m n) :
    (levelHom m n g v).val = g v.val := rfl

/-- Natural left action of `Aut m` on level-`n` vertices `LevelVertex m n`. -/
instance instMulActionLevelVertex (n : ℕ) : MulAction (Aut m) (LevelVertex m n) where
  smul g v := levelHom m n g v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Underlying vertex of `g • v` on `LevelVertex m n` is `g v.val`. -/
@[simp] theorem smul_levelVertex_val {n : ℕ} (g : Aut m) (v : LevelVertex m n) :
    (g • v).val = g v.val := rfl

/-- Coordinate-wise list map permuting the `k`-th entry by `σ : Equiv.Perm (Fin (m k))`. -/
def coordMap (m : ℕ → ℕ) (k : ℕ) (σ : Equiv.Perm (Fin (m k))) (l : List ℕ) : List ℕ :=
  l.mapIdx fun i a ↦ if h : i = k ∧ a < m k then (σ ⟨a, h.2⟩).val else a

/-- `coordMap` preserves vertex coordinate bounds. -/
theorem coordMap_spec (m : ℕ → ℕ) (k : ℕ) (σ : Equiv.Perm (Fin (m k))) (v : Vertex m) :
    ∀ (i : ℕ) (hi : i < (coordMap m k σ v.val).length), (coordMap m k σ v.val)[i] < m i := by
  intro i hi
  simp only [coordMap, List.length_mapIdx] at hi
  simp only [coordMap, List.getElem_mapIdx]
  split_ifs with h
  · exact h.1 ▸ (σ ⟨v.val[i], h.2⟩).isLt
  · exact v.property i hi

/-- `coordMap m k σ⁻¹` is left-inverse to `coordMap m k σ` on `Vertex m`. -/
theorem coordMap_inv (m : ℕ → ℕ) (k : ℕ) (σ : Equiv.Perm (Fin (m k))) (v : Vertex m) :
    coordMap m k σ⁻¹ (coordMap m k σ v.val) = v.val := by
  refine List.ext_getElem (by simp [coordMap]) fun i _ hi₂ ↦ ?_
  simp only [coordMap, List.getElem_mapIdx]
  by_cases hik : i = k
  · subst hik; have hvi : v.val[i] < m i := v.property i hi₂; simp [hvi, (σ ⟨v.val[i], hvi⟩).isLt]
  · simp [hik]

/-- `coordMap` preserves prefixes of vertices. -/
theorem isPrefix_coordMap (m : ℕ → ℕ) (k : ℕ) (σ : Equiv.Perm (Fin (m k)))
    {u v : Vertex m} (huv : u.val <+: v.val) : coordMap m k σ u.val <+: coordMap m k σ v.val := by
  have hlen_le : u.val.length ≤ v.val.length := huv.length_le
  obtain ⟨t, ht⟩ := huv; rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [coordMap, hlen_le]) fun i hi₁ _ ↦ ?_
  have hlen : i < u.val.length := by simpa [coordMap] using hi₁
  have hget : v.val[i]'(lt_of_lt_of_le hlen hlen_le) = u.val[i] := by
    have hq := congrArg (fun s : List ℕ ↦ s[i]?) ht
    rw [List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen,
      List.getElem?_eq_getElem (lt_of_lt_of_le hlen hlen_le)] at hq
    exact Option.some.inj hq.symm
  simp [coordMap, hget]

/-- Coordinate-wise tree automorphism permuting the `k`-th letter of every vertex of length `> k`
according to `σ : Equiv.Perm (Fin (m k))`. -/
def coordPerm (m : ℕ → ℕ) (k : ℕ) (σ : Equiv.Perm (Fin (m k))) : Aut m :=
  ⟨{ toFun := fun v ↦ ⟨coordMap m k σ v.val, coordMap_spec m k σ v⟩
     invFun := fun v ↦ ⟨coordMap m k σ⁻¹ v.val, coordMap_spec m k σ⁻¹ v⟩
     left_inv := fun v ↦ Vertex.ext (coordMap_inv m k σ v)
     right_inv := fun v ↦ Vertex.ext (coordMap_inv m k σ⁻¹ v) },
    fun v ↦ by change (coordMap m k σ v.val).length = v.val.length; simp [coordMap],
    fun {_ _} huv ↦ isPrefix_coordMap m k σ huv⟩

/-- Evaluating `coordPerm m k σ` at index `i < v.val.length`. -/
theorem coordPerm_apply_getElem? (k : ℕ) (σ : Equiv.Perm (Fin (m k))) (v : Vertex m) (i : ℕ)
    (hi : i < v.val.length) :
    (coordPerm m k σ v).val[i]? =
      some (if h : i = k ∧ v.val[i] < m k then (σ ⟨v.val[i], h.2⟩).val else v.val[i]) := by
  change (coordMap m k σ v.val)[i]? = _
  rw [List.getElem?_eq_getElem (by simpa [coordMap] using hi)]; simp [coordMap]

end Aut

/-! ### 3. Stabilizers, Rigid Stabilizers, and Spherical Transitivity -/

section StabilizersAndRigidStabilizers

variable {G : Type*} [Group G] {m : ℕ → ℕ}

/-- Vertex stabilizer $\mathrm{St}_G(v) := \{g \in G \mid \rho(g)(v) = v\} \le G$. -/
@[expose] def vertexStabilizer (ρ : G →* Aut m) (v : Vertex m) : Subgroup G where
  carrier := { g | ρ g v = v }
  one_mem' := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change ρ (g₁ * g₂) v = v
    rw [map_mul, Aut.mul_apply, show ρ g₂ v = v from hg₂, show ρ g₁ v = v from hg₁]
  inv_mem' {g} hg := by
    change ρ g⁻¹ v = v
    rw [map_inv, Aut.inv_apply_eq_iff]
    exact (show ρ g v = v from hg).symm

/-- Definitional unfolding of `vertexStabilizer ρ v`. -/
theorem vertexStabilizer_def (ρ : G →* Aut m) (v : Vertex m) :
    (vertexStabilizer ρ v : Set G) = { g | ρ g v = v } := rfl

/-- Membership in `vertexStabilizer ρ v` holds iff `ρ g v = v`. -/
@[simp, grind =]
theorem mem_vertexStabilizer_iff {ρ : G →* Aut m} {v : Vertex m} {g : G} :
    g ∈ vertexStabilizer ρ v ↔ ρ g v = v := Iff.rfl

/-- The vertex stabilizer of the root vertex is `⊤`. -/
@[simp]
theorem vertexStabilizer_root (ρ : G →* Aut m) : vertexStabilizer ρ (Vertex.root m) = ⊤ := by
  ext g; simp

/-- Conjugation equivariance for vertex stabilizers:
$g\,\mathrm{St}_G(v)\,g^{-1} = \mathrm{St}_G(\rho(g) \cdot v)$. -/
theorem vertexStabilizer_conj (ρ : G →* Aut m) (g : G) (v : Vertex m) :
    (vertexStabilizer ρ v).map (MulAut.conj g).toMonoidHom = vertexStabilizer ρ (ρ g • v) := by
  ext h
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hh ↦ ⟨g⁻¹ * h * g, ?_, ?_⟩⟩
  · rintro ⟨k, hk, rfl⟩
    rw [mem_vertexStabilizer_iff] at hk ⊢
    simp [MulAut.conj_apply, Aut.smul_vertex_def, hk]
  · rw [mem_vertexStabilizer_iff] at hh ⊢
    simp only [map_mul, map_inv, Aut.mul_apply, Aut.inv_apply_eq_iff]
    exact hh
  · simp [MulAut.conj_apply, mul_assoc]

/-- Level-$n$ stabilizer $\mathrm{St}_G(n) := \ker(\pi_n \circ \rho) \le G$. -/
def levelStabilizer (ρ : G →* Aut m) (n : ℕ) : Subgroup G :=
  ((Aut.levelHom m n).comp ρ).ker

/-- Definitional unfolding of `levelStabilizer ρ n`. -/
theorem levelStabilizer_def (ρ : G →* Aut m) (n : ℕ) :
    levelStabilizer ρ n = ((Aut.levelHom m n).comp ρ).ker := by rfl

/-- Membership in `levelStabilizer ρ n` holds iff `ρ g` fixes every level-`n` vertex. -/
@[grind =]
theorem mem_levelStabilizer_iff {ρ : G →* Aut m} {n : ℕ} {g : G} :
    g ∈ levelStabilizer ρ n ↔ ∀ v : LevelVertex m n, ρ g v.val = v.val := by
  rw [levelStabilizer_def, MonoidHom.mem_ker, MonoidHom.comp_apply, Equiv.ext_iff]
  simp only [Equiv.Perm.one_apply, LevelVertex.ext_iff, Aut.levelHom_apply_val]

/-- The level-$n$ stabilizer is the intersection of all level-$n$ vertex stabilizers. -/
theorem levelStabilizer_eq_iInf (ρ : G →* Aut m) (n : ℕ) :
    levelStabilizer ρ n = ⨅ v : LevelVertex m n, vertexStabilizer ρ v.val := by
  ext g; simp [mem_levelStabilizer_iff, Subgroup.mem_iInf]

/-- The level-`0` stabilizer is `⊤`. -/
@[simp]
theorem levelStabilizer_zero (ρ : G →* Aut m) : levelStabilizer ρ 0 = ⊤ := by
  ext g
  simp only [mem_levelStabilizer_iff, Subgroup.mem_top, iff_true]
  intro v
  have hv : v.val = Vertex.root m := Vertex.eq_root_iff.mpr (List.length_eq_zero_iff.mp v.property)
  rw [hv, Aut.apply_root]

/-- Every level stabilizer `levelStabilizer ρ n` is normal in `G`. -/
instance instNormalLevelStabilizer (ρ : G →* Aut m) (n : ℕ) : (levelStabilizer ρ n).Normal := by
  rw [levelStabilizer_def]; infer_instance

/-- Every level stabilizer `levelStabilizer ρ n` has finite index in `G`. -/
instance instFiniteIndexLevelStabilizer (ρ : G →* Aut m) (n : ℕ) :
    (levelStabilizer ρ n).FiniteIndex := by
  rw [levelStabilizer_def]; infer_instance

private theorem Aut.apply_self_of_forall_not_prefix {g : Aut m} {v : Vertex m}
    (hg : ∀ u : Vertex m, ¬ v.val <+: u.val → g u = u) : g v = v := by
  by_contra hne
  have hinv_ne : g⁻¹ v ≠ v := fun h ↦ hne (by simpa using (congrArg g h).symm)
  have hnot_pref : ¬ v.val <+: (g⁻¹ v).val := fun ⟨t, ht⟩ ↦ hinv_ne <| Vertex.ext <| by
    have ht0 : t = [] := by
      have hlen := congrArg List.length ht
      rw [List.length_append, g⁻¹.length_apply] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    simpa [ht0] using ht.symm
  exact hinv_ne (by simpa using (hg (g⁻¹ v) hnot_pref).symm)

/-- Rigid vertex stabilizer
$\mathrm{Rist}_G(v) := \{g \in G \mid \forall u \in V(T_m),\; v \not\le_{\mathrm{pref}} u \implies
\rho(g)(u) = u\} \le G$. -/
@[expose] def rigidVertexStabilizer (ρ : G →* Aut m) (v : Vertex m) : Subgroup G where
  carrier := { g | ∀ u : Vertex m, ¬ v.val <+: u.val → ρ g u = u }
  one_mem' _ _ := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ u hu := by
    simp only [map_mul, Aut.mul_apply, hg₂ u hu, hg₁ u hu]
  inv_mem' {g} hg u hu := by
    have hv : ρ g v = v := Aut.apply_self_of_forall_not_prefix hg
    have hnot : ¬ v.val <+: (ρ g⁻¹ u).val := fun hp ↦ hu <| by
      simpa [hv] using (ρ g).isPrefix_apply hp
    have hfix : ρ g (ρ g⁻¹ u) = ρ g⁻¹ u := hg (ρ g⁻¹ u) hnot
    simpa [← Aut.mul_apply, ← map_mul] using hfix.symm

/-- Definitional unfolding of `rigidVertexStabilizer ρ v`. -/
theorem rigidVertexStabilizer_def (ρ : G →* Aut m) (v : Vertex m) :
    (rigidVertexStabilizer ρ v : Set G) =
      { g | ∀ u : Vertex m, ¬ v.val <+: u.val → ρ g u = u } := rfl

/-- Membership characterization for `rigidVertexStabilizer ρ v`. -/
@[grind =]
theorem mem_rigidVertexStabilizer_iff {ρ : G →* Aut m} {v : Vertex m} {g : G} :
    g ∈ rigidVertexStabilizer ρ v ↔ ∀ u : Vertex m, ¬ v.val <+: u.val → ρ g u = u := Iff.rfl

/-- The rigid vertex stabilizer of the root vertex is `⊤`. -/
@[simp]
theorem rigidVertexStabilizer_root (ρ : G →* Aut m) :
    rigidVertexStabilizer ρ (Vertex.root m) = ⊤ := by
  ext g; simp [mem_rigidVertexStabilizer_iff]

/-- Every rigid vertex stabilizer is contained in the corresponding vertex stabilizer. -/
theorem rigidVertexStabilizer_le_vertexStabilizer (ρ : G →* Aut m) (v : Vertex m) :
    rigidVertexStabilizer ρ v ≤ vertexStabilizer ρ v :=
  fun _ hg ↦ Aut.apply_self_of_forall_not_prefix hg

private theorem not_both_prefix_of_incomparable {u v z : Vertex m} (huv : ¬ u.val <+: v.val)
    (hvu : ¬ v.val <+: u.val) (huz : u.val <+: z.val) (hvz : v.val <+: z.val) : False := by
  obtain ⟨t, ht⟩ := huz
  obtain ⟨s, hs⟩ := hvz
  rcases List.append_eq_append_iff.mp (ht.trans hs.symm) with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
  · exact huv ⟨r, hr.symm⟩
  · exact hvu ⟨r, hr.symm⟩

/-- Images under `ρ` of elements in rigid vertex stabilizers of prefix-incomparable vertices
commute in `Aut m`. -/
theorem commute_apply_of_mem_rigidVertexStabilizer_of_not_prefix {ρ : G →* Aut m}
    {u v : Vertex m} (huv : ¬ u.val <+: v.val) (hvu : ¬ v.val <+: u.val) {g h : G}
    (hg : g ∈ rigidVertexStabilizer ρ u) (hh : h ∈ rigidVertexStabilizer ρ v) :
    Commute (ρ g) (ρ h) := by
  have hgu : ρ g u = u := rigidVertexStabilizer_le_vertexStabilizer ρ u hg
  have hhv : ρ h v = v := rigidVertexStabilizer_le_vertexStabilizer ρ v hh
  rw [commute_iff_eq]
  ext1 z
  by_cases huz : u.val <+: z.val
  · have hvz : ¬ v.val <+: z.val := fun hv ↦ not_both_prefix_of_incomparable huv hvu huz hv
    have hvgz : ¬ v.val <+: (ρ g z).val :=
      fun hv ↦ not_both_prefix_of_incomparable huv hvu (hgu ▸ (ρ g).isPrefix_apply huz) hv
    simp [hh z hvz, hh (ρ g z) hvgz]
  · by_cases hvz : v.val <+: z.val
    · have huhz : ¬ u.val <+: (ρ h z).val :=
        fun hu ↦ not_both_prefix_of_incomparable huv hvu hu (hhv ▸ (ρ h).isPrefix_apply hvz)
      simp [hg (ρ h z) huhz, hg z huz]
    · simp [hh z hvz, hg z huz]

/-- Disjoint-subtree commutativity: when `Function.Injective ρ` and vertices `u, v` are
prefix-incomparable, elements of `rigidVertexStabilizer ρ u` and `rigidVertexStabilizer ρ v`
commute. -/
theorem commute_of_mem_rigidVertexStabilizer_of_not_prefix {ρ : G →* Aut m}
    (hρ : Function.Injective ρ) {u v : Vertex m} (huv : ¬ u.val <+: v.val) (hvu : ¬ v.val <+: u.val)
    {g h : G} (hg : g ∈ rigidVertexStabilizer ρ u) (hh : h ∈ rigidVertexStabilizer ρ v) :
    Commute g h := by
  rw [commute_iff_eq]
  apply hρ
  simp only [map_mul]
  exact (commute_apply_of_mem_rigidVertexStabilizer_of_not_prefix huv hvu hg hh).eq

/-- Distinct vertices at the same level `n` have prefix-incomparable underlying lists. -/
theorem not_prefix_of_levelVertex_ne {n : ℕ} {u v : LevelVertex m n} (huv : u ≠ v) :
    ¬ u.val.val <+: v.val.val := by
  rintro ⟨t, ht⟩
  apply huv
  refine LevelVertex.ext <| Vertex.ext ?_
  have ht0 : t = [] := by
    have hlen := congrArg List.length ht
    rw [List.length_append, u.property, v.property] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  simpa [ht0] using ht

/-- Elements of rigid vertex stabilizers at distinct vertices of the same level commute when
`ρ` is injective. -/
theorem commute_of_mem_rigidVertexStabilizer_of_ne {ρ : G →* Aut m} (hρ : Function.Injective ρ)
    {n : ℕ} {u v : LevelVertex m n} (huv : u ≠ v) {g h : G}
    (hg : g ∈ rigidVertexStabilizer ρ u.val) (hh : h ∈ rigidVertexStabilizer ρ v.val) :
    Commute g h :=
  commute_of_mem_rigidVertexStabilizer_of_not_prefix hρ
    (not_prefix_of_levelVertex_ne huv) (not_prefix_of_levelVertex_ne huv.symm) hg hh

/-- Conjugation equivariance for rigid vertex stabilizers:
`(rigidVertexStabilizer ρ v).map (MulAut.conj g).toMonoidHom = rigidVertexStabilizer ρ (ρ g • v)`.
-/
theorem rigidVertexStabilizer_conj (ρ : G →* Aut m) (g : G) (v : Vertex m) :
    (rigidVertexStabilizer ρ v).map (MulAut.conj g).toMonoidHom =
      rigidVertexStabilizer ρ (ρ g • v) := by
  ext h; rw [Subgroup.mem_map]
  refine ⟨?_, fun hh ↦ ⟨g⁻¹ * h * g, fun u hu ↦ ?_, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
  · rintro ⟨k, hk, rfl⟩ u hu
    have hkfix : ρ k (ρ g⁻¹ u) = ρ g⁻¹ u :=
      hk (ρ g⁻¹ u) fun hp ↦ hu (by simpa [Aut.smul_vertex_def] using (ρ g).isPrefix_apply hp)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [map_mul, map_mul, Aut.mul_apply, Aut.mul_apply, hkfix,
      ← Aut.mul_apply, ← map_mul, mul_inv_cancel, map_one, Aut.one_apply]
  · have hhfix : ρ h (ρ g u) = ρ g u := hh (ρ g u) fun hp ↦
      hu (by simpa only [Aut.smul_vertex_def, Aut.prefix_iff] using hp)
    simp only [map_mul, map_inv, Aut.mul_apply, hhfix, Aut.inv_apply_self]

/-- Intersection of rigid vertex stabilizers at distinct vertices of level `n` is trivial
whenever `Function.Injective ρ`. -/
theorem rigidVertexStabilizer_inf_eq_bot_of_ne {ρ : G →* Aut m} (hρ : Function.Injective ρ)
    {n : ℕ} {u v : LevelVertex m n} (huv : u ≠ v) :
    rigidVertexStabilizer ρ u.val ⊓ rigidVertexStabilizer ρ v.val = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hgu, hgv⟩; rw [Subgroup.mem_bot]; apply hρ; rw [map_one]; ext1 z
  by_cases huz : u.val.val <+: z.val
  · exact hgv z fun hv ↦ not_both_prefix_of_incomparable
      (not_prefix_of_levelVertex_ne huv) (not_prefix_of_levelVertex_ne huv.symm) huz hv
  · exact hgu z huz

/-- Rigid level-$n$ stabilizer $\mathrm{Rist}_G(n) := \bigvee_{v \in L_n} \mathrm{Rist}_G(v) \le G$.
-/
@[expose] def rigidLevelStabilizer (ρ : G →* Aut m) (n : ℕ) : Subgroup G :=
  ⨆ v : LevelVertex m n, rigidVertexStabilizer ρ v.val

/-- Definitional unfolding of `rigidLevelStabilizer ρ n`. -/
theorem rigidLevelStabilizer_def (ρ : G →* Aut m) (n : ℕ) :
    rigidLevelStabilizer ρ n = ⨆ v : LevelVertex m n, rigidVertexStabilizer ρ v.val := rfl

/-- Every level-$n$ rigid vertex stabilizer is contained in `rigidLevelStabilizer ρ n`. -/
theorem rigidVertexStabilizer_le_rigidLevelStabilizer (ρ : G →* Aut m) {n : ℕ}
    (v : LevelVertex m n) : rigidVertexStabilizer ρ v.val ≤ rigidLevelStabilizer ρ n :=
  le_iSup (fun w : LevelVertex m n ↦ rigidVertexStabilizer ρ w.val) v

/-- The level-`0` rigid level stabilizer is `⊤`. -/
@[simp]
theorem rigidLevelStabilizer_zero (ρ : G →* Aut m) : rigidLevelStabilizer ρ 0 = ⊤ := by
  rw [eq_top_iff]
  exact (rigidVertexStabilizer_root ρ) ▸
    rigidVertexStabilizer_le_rigidLevelStabilizer ρ ⟨Vertex.root m, rfl⟩

/-- Every rigid level-$n$ stabilizer is contained in the level-$n$ stabilizer. -/
theorem rigidLevelStabilizer_le_levelStabilizer (ρ : G →* Aut m) (n : ℕ) :
    rigidLevelStabilizer ρ n ≤ levelStabilizer ρ n := by
  refine iSup_le fun v g hg ↦ ?_; rw [mem_levelStabilizer_iff]; intro w
  by_cases hwv : w = v
  · subst hwv; exact rigidVertexStabilizer_le_vertexStabilizer ρ w.val hg
  · exact hg w.val (not_prefix_of_levelVertex_ne (Ne.symm hwv))

/-- Every rigid level-$n$ stabilizer `rigidLevelStabilizer ρ n` is normal in `G`. -/
instance rigidLevelStabilizer_normal (ρ : G →* Aut m) (n : ℕ) :
    (rigidLevelStabilizer ρ n).Normal :=
  ⟨fun _ hh g ↦ by
    rw [← MulAut.conj_apply]
    exact (iSup_le fun v ↦ Subgroup.map_le_iff_le_comap.mp <| by
      rw [rigidVertexStabilizer_conj]
      exact rigidVertexStabilizer_le_rigidLevelStabilizer ρ (ρ g • v) :
      rigidLevelStabilizer ρ n ≤ (rigidLevelStabilizer ρ n).comap (MulAut.conj g).toMonoidHom) hh⟩

/-- In an infinite group `G`, any finite-index rigid level stabilizer `rigidLevelStabilizer ρ n`
is infinite. -/
theorem rigidLevelStabilizer_infinite_of_finiteIndex [Infinite G] (ρ : G →* Aut m) (n : ℕ)
    [(rigidLevelStabilizer ρ n).FiniteIndex] : Infinite (rigidLevelStabilizer ρ n) :=
  not_finite_iff_infinite.mp fun hfin ↦ by
    have : Finite G :=
      (Subgroup.finite_iff_finite_and_finiteIndex (rigidLevelStabilizer ρ n)).mpr
        ⟨hfin, inferInstance⟩
    exact not_finite G

/-- Independence of level-`n` rigid vertex stabilizers when `ρ` is injective. -/
theorem iSupIndep_rigidVertexStabilizer {ρ : G →* Aut m} (hρ : Function.Injective ρ) (n : ℕ) :
    iSupIndep (fun v : LevelVertex m n ↦ rigidVertexStabilizer ρ v.val) := by
  intro v; rw [disjoint_iff, eq_bot_iff]; rintro g ⟨hgv, hgsup⟩; rw [Subgroup.mem_bot]
  let fixSubtree : Subgroup G :=
    { carrier := { x | ∀ z : Vertex m, v.val.val <+: z.val → ρ x z = z }
      one_mem' := fun _ _ ↦ by simp
      mul_mem' := fun hx hy z hz ↦ by simp [hy z hz, hx z hz]
      inv_mem' := fun {x} hx z hz ↦ by
        simpa [← Aut.mul_apply, ← map_mul] using (congrArg (ρ x⁻¹) (hx z hz)).symm }
  have hle : (⨆ (w : LevelVertex m n) (_ : w ≠ v), rigidVertexStabilizer ρ w.val) ≤ fixSubtree :=
    iSup₂_le fun w hw x hx z hz ↦ hx z fun hp ↦ not_both_prefix_of_incomparable
      (not_prefix_of_levelVertex_ne hw) (not_prefix_of_levelVertex_ne hw.symm) hp hz
  exact hρ (by
    rw [map_one]; ext1 z; exact if hz : v.val.val <+: z.val then hle hgsup z hz else hgv z hz)

/-- Internal direct product decomposition
$\prod_{|v|=n} \mathrm{Rist}_G(v) \xrightarrow{\sim} \mathrm{Rist}_G(n)$ when `ρ` is injective. -/
noncomputable def rigidLevelStabilizerMulEquiv {ρ : G →* Aut m} (hρ : Function.Injective ρ)
    (n : ℕ) :
    (∀ v : LevelVertex m n, rigidVertexStabilizer ρ v.val) ≃* rigidLevelStabilizer ρ n :=
  (MonoidHom.ofInjective
    (Subgroup.injective_noncommPiCoprod_of_iSupIndep (iSupIndep_rigidVertexStabilizer hρ n) :
      Function.Injective
        (Subgroup.noncommPiCoprod fun (_ _ : LevelVertex m n) huv _ _ hx hy ↦
          commute_of_mem_rigidVertexStabilizer_of_ne hρ huv hx hy))).trans
    (MulEquiv.subgroupCongr Subgroup.noncommPiCoprod_range)

/-- Definitional unfolding of `HomogeneousTree.rigidLevelStabilizerMulEquiv`. -/
theorem rigidLevelStabilizerMulEquiv_def {ρ : G →* Aut m} (hρ : Function.Injective ρ)
    (n : ℕ) :
    rigidLevelStabilizerMulEquiv hρ n =
      (MonoidHom.ofInjective
        (Subgroup.injective_noncommPiCoprod_of_iSupIndep (iSupIndep_rigidVertexStabilizer hρ n) :
          Function.Injective
            (Subgroup.noncommPiCoprod fun (_ _ : LevelVertex m n) huv _ _ hx hy ↦
              commute_of_mem_rigidVertexStabilizer_of_ne hρ huv hx hy))).trans
        (MulEquiv.subgroupCongr Subgroup.noncommPiCoprod_range) := by rfl

/-- Underlying element in `G` of `HomogeneousTree.rigidLevelStabilizerMulEquiv hρ n f` equals
`Subgroup.noncommPiCoprod`. -/
@[simp, grind =]
theorem coe_rigidLevelStabilizerMulEquiv_apply {ρ : G →* Aut m} (hρ : Function.Injective ρ)
    (n : ℕ) (f : ∀ v : LevelVertex m n, rigidVertexStabilizer ρ v.val) :
    ((rigidLevelStabilizerMulEquiv hρ n f : rigidLevelStabilizer ρ n) : G) =
      Subgroup.noncommPiCoprod
        (fun (_ _ : LevelVertex m n) huv _ _ hx hy ↦
          commute_of_mem_rigidVertexStabilizer_of_ne hρ huv hx hy) f := by rfl

/-- Evaluation of `HomogeneousTree.rigidLevelStabilizerMulEquiv` on a single-coordinate factor
`Pi.mulSingle v x`. -/
@[simp, grind =]
theorem rigidLevelStabilizerMulEquiv_apply_mulSingle {ρ : G →* Aut m}
    (hρ : Function.Injective ρ) {n : ℕ} (v : LevelVertex m n)
    (x : rigidVertexStabilizer ρ v.val) :
    rigidLevelStabilizerMulEquiv hρ n (Pi.mulSingle v x) =
      ⟨x.val, rigidVertexStabilizer_le_rigidLevelStabilizer ρ v x.property⟩ :=
  Subtype.ext <| (coe_rigidLevelStabilizerMulEquiv_apply hρ n (Pi.mulSingle v x)).trans
    (Subgroup.noncommPiCoprod_mulSingle
      (hcomm := fun (_ _ : LevelVertex m n) huv _ _ hx hy ↦
        commute_of_mem_rigidVertexStabilizer_of_ne hρ huv hx hy) v x)

/-- Inverse evaluation of `HomogeneousTree.rigidLevelStabilizerMulEquiv` on a single rigid
vertex stabilizer element. -/
@[simp, grind =]
theorem rigidLevelStabilizerMulEquiv_symm_apply_mulSingle {ρ : G →* Aut m}
    (hρ : Function.Injective ρ) {n : ℕ} (v : LevelVertex m n)
    (x : rigidVertexStabilizer ρ v.val) :
    (rigidLevelStabilizerMulEquiv hρ n).symm
        ⟨x.val, rigidVertexStabilizer_le_rigidLevelStabilizer ρ v x.property⟩ =
      Pi.mulSingle v x :=
  (rigidLevelStabilizerMulEquiv hρ n).symm_apply_eq.mpr
    (rigidLevelStabilizerMulEquiv_apply_mulSingle hρ v x).symm

/-- An action $\rho : G \to \mathrm{Aut}(T_m)$ is *spherically transitive* if $G$ acts
pretransitively on `LevelVertex m n` (via `ρ`) for every `n : ℕ`. -/
def IsSphericallyTransitive (ρ : G →* Aut m) : Prop :=
  ∀ n : ℕ, let _ := MulAction.compHom (LevelVertex m n) ρ
    MulAction.IsPretransitive G (LevelVertex m n)

/-- Definitional unfolding of `HomogeneousTree.IsSphericallyTransitive`. -/
theorem isSphericallyTransitive_def (ρ : G →* Aut m) :
    IsSphericallyTransitive ρ =
      (∀ n : ℕ, let _ := MulAction.compHom (LevelVertex m n) ρ
        MulAction.IsPretransitive G (LevelVertex m n)) := by rfl

/-- Characterization of `IsSphericallyTransitive ρ` via level-by-level transitivity. -/
@[grind =]
theorem isSphericallyTransitive_iff {ρ : G →* Aut m} :
    IsSphericallyTransitive ρ ↔ ∀ (n : ℕ) (u v : LevelVertex m n), ∃ g : G, ρ g • u = v :=
  ⟨fun h n u v ↦ @MulAction.exists_smul_eq G (LevelVertex m n)
    (MulAction.compHom _ ρ).toSMul (h n) u v,
   fun h n ↦ @MulAction.IsPretransitive.mk G (LevelVertex m n)
    (MulAction.compHom _ ρ).toSMul (h n)⟩

/-- Transporter existence on level `n` under a spherically transitive action. -/
theorem IsSphericallyTransitive.exists_smul_eq {ρ : G →* Aut m} (hρ : IsSphericallyTransitive ρ)
    {n : ℕ} (u v : LevelVertex m n) : ∃ g : G, ρ g • u = v :=
  isSphericallyTransitive_iff.mp hρ n u v

/-- Any group acting spherically transitively on a tree with `∀ n, 2 ≤ m n` is infinite. -/
theorem IsSphericallyTransitive.infinite (hm : ∀ n, 2 ≤ m n) {ρ : G →* Aut m}
    (hρ : IsSphericallyTransitive ρ) : Infinite G := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨u₀⟩ := nonempty_levelVertex (fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_two (hm i))
    (Nat.card G)
  have hsurj : Function.Surjective (fun g : G ↦ ρ g • u₀) := fun v ↦ hρ.exists_smul_eq u₀ v
  have hle : Fintype.card (LevelVertex m (Nat.card G)) ≤ Nat.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ hsurj
  exact Nat.not_lt.mpr (le_trans (two_pow_le_card_levelVertex hm (Nat.card G)) hle)
    Nat.lt_two_pow_self

end StabilizersAndRigidStabilizers

/-! ### 4. Full Automorphism Group Spherical Transitivity and Rigid Decomposition -/

namespace Aut

variable {m : ℕ → ℕ}

/-- The full automorphism group `HomogeneousTree.Aut m` acts spherically transitively on $T_m$. -/
theorem isSphericallyTransitive_id (m : ℕ → ℕ) :
    IsSphericallyTransitive (MonoidHom.id (Aut m)) := by
  rw [isSphericallyTransitive_iff]; intro n u v
  have hstep : ∀ k ≤ n, ∃ g : Aut m, ∀ i < k, (g u.val).val[i]? = v.val.val[i]? := fun k hk ↦ by
    induction k with
    | zero => exact ⟨1, fun _ hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hk)
      have hku : k < (g u.val).val.length := by simpa [u.property] using hk
      have hkv : k < v.val.val.length := by simpa [v.property] using hk
      let a : Fin (m k) := ⟨(g u.val).val[k]'hku, (g u.val).property k hku⟩
      let b : Fin (m k) := ⟨v.val.val[k]'hkv, v.val.property k hkv⟩
      refine ⟨coordPerm m k (Equiv.swap a b) * g, fun i hi ↦ ?_⟩
      have higu : i < (g u.val).val.length := by rw [length_apply, u.property]; omega
      change (coordPerm m k (Equiv.swap a b) (g u.val)).val[i]? = v.val.val[i]?
      rw [coordPerm_apply_getElem? k (Equiv.swap a b) (g u.val) i higu]
      split_ifs with hc
      · obtain ⟨rfl, _⟩ := hc
        rw [congrArg Fin.val (Equiv.swap_apply_left a b), ← List.getElem?_eq_getElem hkv]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · rw [← List.getElem?_eq_getElem higu]; exact hg i hik
        · exact absurd ⟨rfl, (g u.val).property i hku⟩ hc
  obtain ⟨g, hg⟩ := hstep n le_rfl
  refine ⟨g, LevelVertex.ext <| Vertex.ext <| List.ext_getElem? fun i ↦ ?_⟩
  change (g u.val).val[i]? = v.val.val[i]?
  by_cases hin : i < n
  · exact hg i hin
  · rw [List.getElem?_eq_none (by rw [length_apply, u.property]; omega),
      List.getElem?_eq_none (by rw [v.property]; omega)]

private noncomputable def restrictAt (g : Aut m) (v : Vertex m) (hgv : g v = v) : Aut m :=
  let _ := Classical.propDecidable
  ⟨{ toFun := fun u ↦ if v.val <+: u.val then g u else u
     invFun := fun u ↦ if v.val <+: u.val then g⁻¹ u else u
     left_inv := fun u ↦ by
       by_cases hu : v.val <+: u.val
       · simp [hu, hgv ▸ g.isPrefix_apply hu]
       · simp [hu]
     right_inv := fun u ↦ by
       have hginv : g⁻¹ v = v := by rw [inv_apply_eq_iff, hgv]
       by_cases hu : v.val <+: u.val
       · simp [hu, hginv ▸ g⁻¹.isPrefix_apply hu]
       · simp [hu] },
    fun u ↦ by by_cases hu : v.val <+: u.val <;> simp [hu],
    fun {u₁ u₂} hu ↦ by
      by_cases h₁ : v.val <+: u₁.val
      · simp [h₁, h₁.trans hu, g.isPrefix_apply hu]
      · by_cases h₂ : v.val <+: u₂.val
        · simp only [Equiv.coe_fn_mk, h₁, ↓reduceIte, h₂]
          have ⟨t, ht⟩ := hu; have ⟨s, hs⟩ := h₂
          have hu₁v : u₁.val <+: v.val := by
            rcases List.append_eq_append_iff.mp (ht.trans hs.symm) with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
            · exact ⟨r, hr.symm⟩
            · exact absurd ⟨r, hr.symm⟩ h₁
          exact hu₁v.trans (hgv ▸ g.isPrefix_apply h₂)
        · simp [h₁, h₂, hu]⟩

private theorem restrictAt_apply (g : Aut m) (v : Vertex m) (hgv : g v = v) (u : Vertex m) :
    restrictAt g v hgv u = @ite _ (v.val <+: u.val) (Classical.propDecidable _) (g u) u := rfl

private theorem noncommProd_rigid_apply {n : ℕ} (s : Finset (LevelVertex m n))
    (f : LevelVertex m n → Aut m)
    (hf : ∀ v, f v ∈ rigidVertexStabilizer (MonoidHom.id (Aut m)) v.val)
    (hcomm : (↑s : Set (LevelVertex m n)).Pairwise fun u v ↦ Commute (f u) (f v)) (u : Vertex m) :
    ((∀ v ∈ s, ¬ v.val.val <+: u.val) → s.noncommProd f hcomm u = u) ∧
      (∀ v₀ ∈ s, v₀.val.val <+: u.val → s.noncommProd f hcomm u = f v₀ u) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ih_not, ih_mem⟩ := ih (hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
    refine ⟨fun hno ↦ ?_, fun v₀ hv₀ hp ↦ ?_⟩
    · rw [Finset.noncommProd_insert_of_notMem s a f hcomm ha, mul_apply,
        ih_not fun v hv ↦ hno v (Finset.mem_insert_of_mem hv)]
      exact hf a u (hno a (Finset.mem_insert_self a s))
    · rw [Finset.noncommProd_insert_of_notMem s a f hcomm ha, mul_apply]
      rcases Finset.mem_insert.mp hv₀ with rfl | hv₀s
      · rw [ih_not fun w hw hwu ↦ not_both_prefix_of_incomparable
          (not_prefix_of_levelVertex_ne (by rintro rfl; exact ha hw))
          (not_prefix_of_levelVertex_ne (by rintro rfl; exact ha hw)) hwu hp]
      · rw [ih_mem v₀ hv₀s hp]
        have hne : a ≠ v₀ := fun h ↦ ha (h ▸ hv₀s)
        exact hf a (f v₀ u) fun hap ↦ not_both_prefix_of_incomparable
          (not_prefix_of_levelVertex_ne hne) (not_prefix_of_levelVertex_ne hne.symm)
          hap (rigidVertexStabilizer_le_vertexStabilizer _ v₀.val (hf v₀) ▸
            (f v₀).isPrefix_apply hp)

/-- When `∀ k, 1 ≤ m k`, the level-`n` rigid level stabilizer of `Aut m` coincides with its
level-`n` stabilizer. -/
theorem rigidLevelStabilizer_eq_levelStabilizer (hm : ∀ k, 1 ≤ m k) (n : ℕ) :
    rigidLevelStabilizer (MonoidHom.id (Aut m)) n = levelStabilizer (MonoidHom.id (Aut m)) n := by
  refine le_antisymm (rigidLevelStabilizer_le_levelStabilizer _ n) fun g hg ↦ ?_
  rw [mem_levelStabilizer_iff] at hg
  have hle_n : ∀ u : Vertex m, u.val.length ≤ n → g u = u := fun u hu ↦ by
    let w : LevelVertex m n :=
      ⟨⟨u.val ++ List.replicate (n - u.val.length) 0, fun i hi ↦ by
          rw [List.length_append, List.length_replicate] at hi
          by_cases hiu : i < u.val.length
          · rw [List.getElem_append_left hiu]; exact u.property i hiu
          · rw [List.getElem_append_right (Nat.le_of_not_lt hiu), List.getElem_replicate]
            exact hm i⟩,
        by rw [List.length_append, List.length_replicate]; omega⟩
    obtain ⟨t, ht⟩ := (congrArg Subtype.val (hg w)) ▸
      g.isPrefix_apply (v := w.val) (List.prefix_append u.val _)
    have hgu_len : (g u).val.length = u.val.length := length_apply g u
    have htake := congrArg (List.take u.val.length) ht
    rw [List.take_append_of_le_length hgu_len.ge,
      show (g u).val.take u.val.length = (g u).val from List.take_of_length_le hgu_len.le,
      List.take_left] at htake
    exact Vertex.ext htake
  let f : LevelVertex m n → Aut m := fun v ↦ restrictAt g v.val (hg v)
  have hf_mem : ∀ v, f v ∈ rigidVertexStabilizer (MonoidHom.id (Aut m)) v.val := fun v u hu ↦ by
    rw [show (MonoidHom.id (Aut m)) (f v) u = restrictAt g v.val (hg v) u from rfl,
      restrictAt_apply]; simp [hu]
  have hcomm : (↑(Finset.univ : Finset (LevelVertex m n)) : Set (LevelVertex m n)).Pairwise
      fun u v ↦ Commute (f u) (f v) := fun _ _ _ _ huv ↦
    commute_of_mem_rigidVertexStabilizer_of_ne Function.injective_id huv (hf_mem _) (hf_mem _)
  have hprod_eq : Finset.univ.noncommProd f hcomm = g := by
    ext1 u; by_cases hun : u.val.length < n
    · exact ((noncommProd_rigid_apply Finset.univ f hf_mem hcomm u).1 fun v _ hv ↦ by
        have := hv.length_le; rw [v.property] at this; omega).trans (hle_n u hun.le).symm
    · let v₀ : LevelVertex m n := ⟨u.take n, Vertex.length_take_of_le u (Nat.le_of_not_lt hun)⟩
      rw [(noncommProd_rigid_apply Finset.univ f hf_mem hcomm u).2 v₀
        (Finset.mem_univ v₀) (u.take_prefix n)]
      rw [show f v₀ u = restrictAt g v₀.val (hg v₀) u from rfl, restrictAt_apply]
      simp [show v₀.val.val <+: u.val from u.take_prefix n]
  rw [← hprod_eq]
  exact Subgroup.noncommProd_mem _ hcomm fun v _ ↦
    rigidVertexStabilizer_le_rigidLevelStabilizer _ v (hf_mem v)

/-- When `∀ k, 1 ≤ m k`, every rigid level stabilizer of `HomogeneousTree.Aut m` has finite
index. -/
theorem finiteIndex_rigidLevelStabilizer (hm : ∀ k, 1 ≤ m k) (n : ℕ) :
    (rigidLevelStabilizer (MonoidHom.id (Aut m)) n).FiniteIndex := by
  rw [rigidLevelStabilizer_eq_levelStabilizer hm n]; infer_instance

end Aut

end HomogeneousTree

/-! ### 5. Branch Groups (`PaperLib.Group.IsBranchGroup`) and Obstructions -/

namespace Group

/-- A group `G` is a *branch group* if it admits a faithful, spherically transitive action
$\rho : G \to \mathrm{Aut}(T_m)$ on some spherically homogeneous rooted tree with branching degrees
$m(n) \ge 2$ such that every rigid level stabilizer $\mathrm{Rist}_G(n)$ has finite index in `G`.
-/
class IsBranchGroup (G : Type*) [Group G] : Prop where
  /-- Existence of a faithful spherically transitive branch action with finite-index rigid level
  stabilizers. -/
  exists_branchAction :
    ∃ (m : ℕ → ℕ), (∀ n, 2 ≤ m n) ∧
      ∃ (ρ : G →* HomogeneousTree.Aut m),
        Function.Injective ρ ∧ HomogeneousTree.IsSphericallyTransitive ρ ∧
          ∀ n, (HomogeneousTree.rigidLevelStabilizer ρ n).FiniteIndex

/-- Definitional unfolding of `PaperLib.Group.IsBranchGroup`. -/
theorem isBranchGroup_def (G : Type*) [Group G] :
    IsBranchGroup G =
      (∃ (m : ℕ → ℕ), (∀ n, 2 ≤ m n) ∧
        ∃ (ρ : G →* HomogeneousTree.Aut m),
          Function.Injective ρ ∧ HomogeneousTree.IsSphericallyTransitive ρ ∧
            ∀ n, (HomogeneousTree.rigidLevelStabilizer ρ n).FiniteIndex) :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `PaperLib.Group.IsBranchGroup`. -/
@[grind =]
theorem isBranchGroup_iff (G : Type*) [Group G] :
    IsBranchGroup G ↔
      ∃ (m : ℕ → ℕ), (∀ n, 2 ≤ m n) ∧
        ∃ (ρ : G →* HomogeneousTree.Aut m),
          Function.Injective ρ ∧ HomogeneousTree.IsSphericallyTransitive ρ ∧
            ∀ n, (HomogeneousTree.rigidLevelStabilizer ρ n).FiniteIndex :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Every branch group is infinite. -/
theorem IsBranchGroup.infinite {G : Type*} [Group G] (hG : IsBranchGroup G) : Infinite G :=
  let ⟨_, hm, _, _, htrans, _⟩ := hG.exists_branchAction; htrans.infinite hm

/-- Every `PaperLib.Group.IsBranchGroup G` instance implies `Infinite G`. -/
scoped instance (priority := 100) IsBranchGroup.instInfinite {G : Type*} [Group G]
    [hG : IsBranchGroup G] : Infinite G :=
  hG.infinite

/-- The branch-group property transfers forward along any multiplicative equivalence. -/
theorem IsBranchGroup.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsBranchGroup G) : IsBranchGroup H := by
  obtain ⟨m, hm, ρ, hinj, htrans, hrist⟩ := hG.exists_branchAction
  let σ : H →* HomogeneousTree.Aut m := ρ.comp e.symm.toMonoidHom
  refine ⟨⟨m, hm, σ, hinj.comp e.symm.injective, ?_, fun n ↦ ?_⟩⟩
  · rw [HomogeneousTree.isSphericallyTransitive_iff]
    intro n u v; obtain ⟨g, hg⟩ := htrans.exists_smul_eq u v; exact ⟨e g, by simpa [σ] using hg⟩
  · have hfiG : (HomogeneousTree.rigidLevelStabilizer ρ n).FiniteIndex := hrist n
    have : ((HomogeneousTree.rigidLevelStabilizer ρ n).map e.toMonoidHom).FiniteIndex :=
      Subgroup.FiniteIndex.map_of_surjective _ e.surjective
    have hle : (HomogeneousTree.rigidLevelStabilizer ρ n).map e.toMonoidHom ≤
        HomogeneousTree.rigidLevelStabilizer σ n :=
      Subgroup.map_le_iff_le_comap.mpr <| iSup_le fun v g hg ↦
        HomogeneousTree.rigidVertexStabilizer_le_rigidLevelStabilizer σ v fun u hu ↦ by
          simpa [σ] using hg u hu
    exact Subgroup.finiteIndex_of_le hle

end Group

namespace MulEquiv

/-- Multiplicative equivalences preserve `PaperLib.Group.IsBranchGroup`. -/
theorem isBranchGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsBranchGroup G ↔ Group.IsBranchGroup H :=
  ⟨Group.IsBranchGroup.of_mulEquiv e, Group.IsBranchGroup.of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

/-- No finite group is a branch group. -/
theorem not_isBranchGroup_of_finite {G : Type*} [Group G] [Finite G] : ¬ IsBranchGroup G :=
  fun hG ↦ hG.infinite.false

/-- No virtually abelian group is a branch group. -/
theorem not_isBranchGroup_of_isVirtuallyAbelian {G : Type*} [Group G]
    (hva : _root_.Group.IsVirtuallyAbelian G) : ¬ IsBranchGroup G := by
  intro hG; have hinfG : Infinite G := hG.infinite
  obtain ⟨m, _, ρ, hρ_inj, htrans, hrist⟩ := hG.exists_branchAction
  obtain ⟨A, hA_comm, hA_fi⟩ := (_root_.Group.isVirtuallyAbelian_iff G).mp hva
  obtain ⟨x₀, hx₀A, hx₀_ne⟩ : ∃ x ∈ A, x ≠ (1 : G) := by
    by_contra hnone; push Not at hnone
    have hbot : A = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hnone x hx)
    have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex (⊥ : Subgroup G)).mpr
      ⟨inferInstance, hbot ▸ hA_fi⟩
    exact hinfG.false
  obtain ⟨w, hw⟩ : ∃ w : HomogeneousTree.Vertex m, ρ x₀ w ≠ w := by
    by_contra hfix; push Not at hfix
    exact hx₀_ne (hρ_inj (by simpa using HomogeneousTree.Aut.ext hfix))
  let n : ℕ := w.val.length; let u : HomogeneousTree.LevelVertex m n := ⟨w, rfl⟩
  have hux₀ : ρ x₀ • u ≠ u := fun heq ↦ hw (congrArg Subtype.val heq)
  have hdisj : A ⊓ HomogeneousTree.rigidVertexStabilizer ρ u.val = ⊥ := by
    rw [eq_bot_iff]; rintro h ⟨hhA, hhu⟩; rw [Subgroup.mem_bot]
    have hmul := congrArg Subtype.val (hA_comm.is_comm.comm ⟨x₀, hx₀A⟩ ⟨h, hhA⟩)
    have hcomm : x₀ * h * x₀⁻¹ = h := by
      simp only [Subgroup.coe_mul] at hmul; rw [hmul, mul_inv_cancel_right]
    have hconj : h ∈ HomogeneousTree.rigidVertexStabilizer ρ (ρ x₀ • u.val) := by
      rw [← hcomm, ← MulAut.conj_apply, ← HomogeneousTree.rigidVertexStabilizer_conj]
      exact ⟨h, hhu, rfl⟩
    have hmem : h ∈ HomogeneousTree.rigidVertexStabilizer ρ u.val ⊓
        HomogeneousTree.rigidVertexStabilizer ρ (ρ x₀ • u).val := ⟨hhu, hconj⟩
    rwa [HomogeneousTree.rigidVertexStabilizer_inf_eq_bot_of_ne hρ_inj hux₀.symm,
      Subgroup.mem_bot] at hmem
  have hfin_u : Finite (HomogeneousTree.rigidVertexStabilizer ρ u.val) := by
    have : Finite (G ⧸ A) := @Subgroup.finite_quotient_of_finiteIndex G _ A hA_fi
    exact Finite.of_injective
      (fun h : HomogeneousTree.rigidVertexStabilizer ρ u.val ↦ (QuotientGroup.mk h.val : G ⧸ A))
      fun h₁ h₂ heq ↦ Subtype.ext <| by
        have hm : h₁.val⁻¹ * h₂.val ∈ A ⊓ HomogeneousTree.rigidVertexStabilizer ρ u.val :=
          ⟨QuotientGroup.eq.mp heq, Subgroup.mul_mem _ (Subgroup.inv_mem _ h₁.property) h₂.property⟩
        rwa [hdisj, Subgroup.mem_bot, inv_mul_eq_one] at hm
  have hfin_all : ∀ v : HomogeneousTree.LevelVertex m n,
      Finite (HomogeneousTree.rigidVertexStabilizer ρ v.val) := fun v ↦ by
    obtain ⟨g, hg⟩ := htrans.exists_smul_eq u v
    have hconj : (HomogeneousTree.rigidVertexStabilizer ρ u.val).map
        (MulAut.conj g).toMonoidHom = HomogeneousTree.rigidVertexStabilizer ρ v.val := by
      rw [HomogeneousTree.rigidVertexStabilizer_conj]
      exact congrArg (fun x : HomogeneousTree.LevelVertex m n ↦
        HomogeneousTree.rigidVertexStabilizer ρ x.val) hg
    exact Finite.of_equiv (HomogeneousTree.rigidVertexStabilizer ρ u.val)
      (((_root_.MulEquiv.subgroupCongr hconj).symm.trans
        (Subgroup.equivMapOfInjective (HomogeneousTree.rigidVertexStabilizer ρ u.val)
          (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm).toEquiv.symm)
  have : Finite (HomogeneousTree.rigidLevelStabilizer ρ n) :=
    Finite.of_equiv _ (HomogeneousTree.rigidLevelStabilizerMulEquiv hρ_inj n).toEquiv
  have : (HomogeneousTree.rigidLevelStabilizer ρ n).FiniteIndex := hrist n
  exact (HomogeneousTree.rigidLevelStabilizer_infinite_of_finiteIndex ρ n).false

/-- No commutative group is a branch group. -/
theorem not_isBranchGroup_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G] :
    ¬ IsBranchGroup G :=
  not_isBranchGroup_of_isVirtuallyAbelian _root_.Group.IsVirtuallyAbelian.of_isMulCommutative

/-- Whenever `∀ n, 2 ≤ m n`, `HomogeneousTree.Aut m` is a branch group. -/
theorem isBranchGroup_homogeneousAut {m : ℕ → ℕ} (hm : ∀ n, 2 ≤ m n) :
    IsBranchGroup (HomogeneousTree.Aut m) :=
  ⟨m, hm, MonoidHom.id _, Function.injective_id,
    HomogeneousTree.Aut.isSphericallyTransitive_id m,
    fun n ↦ HomogeneousTree.Aut.finiteIndex_rigidLevelStabilizer
      (fun k ↦ Nat.le_trans (by decide : 1 ≤ 2) (hm k)) n⟩

end Group

/-! ### 6. Bridge from `TreeAut X` and Positive / Negative Witnesses -/

namespace TreeAut

open _root_.TreeAut

section HomogeneousTreeBridge

variable (X : Type*) [Fintype X]

/-- Canonical bijection between words `List X` and vertices of
`HomogeneousTree.Vertex (fun _ ↦ Fintype.card X)`, induced by `Fintype.equivFin X`. -/
noncomputable def vertexEquiv :
    List X ≃ HomogeneousTree.Vertex (fun _ ↦ Fintype.card X) where
  toFun l :=
    ⟨l.map (fun x ↦ (Fintype.equivFin X x).val), fun i hi ↦ by
      simp only [List.length_map] at hi
      rw [List.getElem_map]
      exact (Fintype.equivFin X l[i]).isLt⟩
  invFun v := List.ofFn (fun i : Fin v.val.length ↦
    (Fintype.equivFin X).symm ⟨v.val[i.val], v.property i.val i.isLt⟩)
  left_inv l := List.ext_getElem (by simp) fun i _ _ ↦ by simp
  right_inv v := HomogeneousTree.Vertex.ext <| List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- Underlying list of `TreeAut.vertexEquiv X l`. -/
@[simp]
theorem vertexEquiv_apply_val (l : List X) :
    (vertexEquiv X l).val = l.map (fun x ↦ (Fintype.equivFin X x).val) := by rfl

/-- Definitional unfolding of `TreeAut.vertexEquiv`. -/
theorem vertexEquiv_def (l : List X) :
    vertexEquiv X l =
      ⟨l.map (fun x ↦ (Fintype.equivFin X x).val), fun i hi ↦ by
        simp only [List.length_map] at hi; rw [List.getElem_map]
        exact (Fintype.equivFin X l[i]).isLt⟩ := by rfl

/-- Inverse evaluation of `TreeAut.vertexEquiv X`. -/
theorem vertexEquiv_symm_apply
    (v : HomogeneousTree.Vertex (fun _ ↦ Fintype.card X)) :
    (vertexEquiv X).symm v =
      List.ofFn (fun i : Fin v.val.length ↦
        (Fintype.equivFin X).symm ⟨v.val[i.val], v.property i.val i.isLt⟩) := by rfl

/-- `TreeAut.vertexEquiv X` preserves word lengths. -/
theorem length_vertexEquiv (l : List X) : (vertexEquiv X l).val.length = l.length := by simp

/-- `TreeAut.vertexEquiv X` preserves and reflects prefixes. -/
theorem prefix_vertexEquiv_iff {l₁ l₂ : List X} :
    (vertexEquiv X l₁).val <+: (vertexEquiv X l₂).val ↔ l₁ <+: l₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  induction l₁ generalizing l₂ with
  | nil => exact List.nil_prefix
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      rw [vertexEquiv_apply_val, vertexEquiv_apply_val, List.map_cons, List.map_cons,
        List.cons_prefix_cons] at h
      exact List.cons_prefix_cons.mpr ⟨(Fintype.equivFin X).injective (Fin.ext h.1), ih h.2⟩

/-- Inverse of `TreeAut.vertexEquiv X` preserves and reflects prefixes. -/
@[simp]
theorem prefix_vertexEquiv_symm_iff
    {u v : HomogeneousTree.Vertex (fun _ ↦ Fintype.card X)} :
    (vertexEquiv X).symm u <+: (vertexEquiv X).symm v ↔ u.val <+: v.val := by
  rw [← prefix_vertexEquiv_iff (X := X)]
  simp only [Equiv.apply_symm_apply]

/-- Canonical bijection between `List.Vector X n` and `HomogeneousTree.LevelVertex` at level `n`.
-/
noncomputable def levelVertexEquiv (n : ℕ) :
    List.Vector X n ≃ HomogeneousTree.LevelVertex (fun _ ↦ Fintype.card X) n where
  toFun v := ⟨vertexEquiv X v.toList, by simp [v.toList_length]⟩
  invFun v := ⟨(vertexEquiv X).symm v.val, by
    have h := length_vertexEquiv X ((vertexEquiv X).symm v.val)
    rw [Equiv.apply_symm_apply, v.property] at h; exact h.symm⟩
  left_inv v := List.Vector.eq _ _ (by simp)
  right_inv v := HomogeneousTree.LevelVertex.ext (by simp)

/-- Underlying vertex of `TreeAut.levelVertexEquiv X n v`. -/
@[simp]
theorem levelVertexEquiv_apply_val (n : ℕ) (v : List.Vector X n) :
    (levelVertexEquiv X n v).val = vertexEquiv X v.toList := by rfl

/-- Definitional unfolding of `TreeAut.levelVertexEquiv`. -/
theorem levelVertexEquiv_def (n : ℕ) (v : List.Vector X n) :
    levelVertexEquiv X n v = ⟨vertexEquiv X v.toList, by simp [v.toList_length]⟩ := by rfl

/-- Underlying word of `(TreeAut.levelVertexEquiv X n).symm v`. -/
@[simp]
theorem levelVertexEquiv_symm_apply_val (n : ℕ)
    (v : HomogeneousTree.LevelVertex (fun _ ↦ Fintype.card X) n) :
    ((levelVertexEquiv X n).symm v).val = (vertexEquiv X).symm v.val := by rfl

/-- Canonical group isomorphism `TreeAut X ≃* HomogeneousTree.Aut (fun _ ↦ Fintype.card X)`. -/
noncomputable def toHomogeneousAutEquiv :
    TreeAut X ≃* HomogeneousTree.Aut (fun _ ↦ Fintype.card X) where
  toFun g :=
    ⟨(vertexEquiv X).permCongr (_root_.TreeAut.toPerm g),
      fun v ↦ by
        simp only [Equiv.permCongr_apply, length_vertexEquiv, toPerm_apply, length_apply]
        rw [← length_vertexEquiv X ((vertexEquiv X).symm v), Equiv.apply_symm_apply],
      fun {_ _} huv ↦ by
        simpa only [Equiv.permCongr_apply, prefix_vertexEquiv_iff, toPerm_apply, prefix_iff,
          prefix_vertexEquiv_symm_iff] using huv⟩
  invFun g :=
    ⟨(vertexEquiv X).symm.permCongr (HomogeneousTree.Aut.toPerm _ g),
      fun v ↦ by
        have h1 := length_vertexEquiv X ((vertexEquiv X).symm (g (vertexEquiv X v)))
        rw [Equiv.apply_symm_apply, g.length_apply, length_vertexEquiv] at h1; exact h1.symm,
      fun {_ _} huv ↦ by
        simpa only [Equiv.permCongr_apply, Equiv.symm_symm, prefix_vertexEquiv_symm_iff,
          HomogeneousTree.Aut.toPerm_apply, HomogeneousTree.Aut.prefix_iff,
          prefix_vertexEquiv_iff] using huv⟩
  left_inv g := _root_.TreeAut.ext fun v ↦ by
    change (vertexEquiv X).symm (vertexEquiv X (g ((vertexEquiv X).symm (vertexEquiv X v)))) = g v
    simp
  right_inv g := HomogeneousTree.Aut.ext fun v ↦ by
    change (vertexEquiv X) ((vertexEquiv X).symm (g (vertexEquiv X ((vertexEquiv X).symm v)))) = g v
    simp
  map_mul' g h := HomogeneousTree.Aut.ext fun v ↦ by
    change (vertexEquiv X) ((g * h) ((vertexEquiv X).symm v)) =
      (vertexEquiv X) (g ((vertexEquiv X).symm ((vertexEquiv X) (h ((vertexEquiv X).symm v)))))
    simp

/-- Definitional unfolding of `TreeAut.toHomogeneousAutEquiv` on the underlying permutation. -/
theorem toHomogeneousAutEquiv_def (g : TreeAut X) :
    ((toHomogeneousAutEquiv X g : HomogeneousTree.Aut (fun _ ↦ Fintype.card X)).val :
      Equiv.Perm (HomogeneousTree.Vertex (fun _ ↦ Fintype.card X))) =
      (vertexEquiv X).permCongr (_root_.TreeAut.toPerm g) := by rfl

/-- Forward evaluation of `TreeAut.toHomogeneousAutEquiv X` on a vertex `v`. -/
@[simp]
theorem toHomogeneousAutEquiv_apply (g : TreeAut X)
    (v : HomogeneousTree.Vertex (fun _ ↦ Fintype.card X)) :
    toHomogeneousAutEquiv X g v = vertexEquiv X (g ((vertexEquiv X).symm v)) := by rfl

/-- Inverse evaluation of `TreeAut.toHomogeneousAutEquiv X` on a word `l`. -/
@[simp]
theorem toHomogeneousAutEquiv_symm_apply
    (g : HomogeneousTree.Aut (fun _ ↦ Fintype.card X)) (l : List X) :
    (toHomogeneousAutEquiv X).symm g l = (vertexEquiv X).symm (g (vertexEquiv X l)) := by rfl

/-- Canonical embedding homomorphism `TreeAut X →* HomogeneousTree.Aut (fun _ ↦ Fintype.card X)`
induced by `Fintype.equivFin X`. -/
noncomputable def toHomogeneousAut :
    TreeAut X →* HomogeneousTree.Aut (fun _ ↦ Fintype.card X) :=
  (toHomogeneousAutEquiv X).toMonoidHom

/-- Definitional unfolding of `TreeAut.toHomogeneousAut`. -/
theorem toHomogeneousAut_def :
    toHomogeneousAut X = (toHomogeneousAutEquiv X).toMonoidHom := by rfl

/-- `TreeAut.toHomogeneousAut X` is injective. -/
theorem toHomogeneousAut_injective : Function.Injective (toHomogeneousAut X) :=
  (toHomogeneousAutEquiv X).injective

/-- Evaluation of `toHomogeneousAut X g` at `vertexEquiv X l` equals `vertexEquiv X (g l)`. -/
@[simp]
theorem toHomogeneousAut_apply_vertexEquiv (g : TreeAut X) (l : List X) :
    toHomogeneousAut X g (vertexEquiv X l) = vertexEquiv X (g l) := by
  change (vertexEquiv X) (g ((vertexEquiv X).symm (vertexEquiv X l))) = vertexEquiv X (g l); simp

/-- Equivariance of `levelVertexEquiv X n` with respect to `toHomogeneousAut X`. -/
@[simp]
theorem toHomogeneousAut_smul_levelVertexEquiv (g : TreeAut X) {n : ℕ} (v : List.Vector X n) :
    toHomogeneousAut X g • levelVertexEquiv X n v = levelVertexEquiv X n (g • v) := by
  apply HomogeneousTree.LevelVertex.ext
  change toHomogeneousAut X g (vertexEquiv X v.toList) = vertexEquiv X (g • v).toList
  rw [toHomogeneousAut_apply_vertexEquiv, smul_vector_toList]

end HomogeneousTreeBridge

/-- A subgroup `G ≤ TreeAut X` is level-transitive iff `(toHomogeneousAut X).comp G.subtype` is
spherically transitive. -/
theorem isLevelTransitive_iff_isSphericallyTransitive {X : Type*} [Fintype X]
    (G : Subgroup (TreeAut X)) :
    IsLevelTransitive G ↔
      HomogeneousTree.IsSphericallyTransitive ((toHomogeneousAut X).comp G.subtype) := by
  rw [isLevelTransitive_iff, HomogeneousTree.isSphericallyTransitive_iff]
  refine ⟨fun h n u v ↦ ?_, fun h n ↦ ⟨fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hgu⟩ := (h n).exists_smul_eq
      ((levelVertexEquiv X n).symm u) ((levelVertexEquiv X n).symm v)
    refine ⟨⟨g, hg⟩, ?_⟩
    have hcongr := congrArg (levelVertexEquiv X n) (hgu : g • (levelVertexEquiv X n).symm u = _)
    rw [Equiv.apply_symm_apply] at hcongr
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← hcongr]
    simpa using toHomogeneousAut_smul_levelVertexEquiv X g ((levelVertexEquiv X n).symm u)
  · obtain ⟨⟨g, hg⟩, hgu⟩ := h n (levelVertexEquiv X n u) (levelVertexEquiv X n v)
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, toHomogeneousAut_smul_levelVertexEquiv] at hgu
    exact ⟨⟨g, hg⟩, (levelVertexEquiv X n).injective hgu⟩

/-- Interoperation of rigid vertex stabilizers between `TreeAut` and `HomogeneousTree`. -/
theorem subgroupOf_rigidVertexStabilizer_eq {X : Type*} [Fintype X]
    (G : Subgroup (TreeAut X)) (v : List X) :
    (rigidVertexStabilizer G v).subgroupOf G =
      HomogeneousTree.rigidVertexStabilizer ((toHomogeneousAut X).comp G.subtype)
        (vertexEquiv X v) := by
  ext ⟨g, hg⟩
  rw [Subgroup.mem_subgroupOf, mem_rigidVertexStabilizer_iff,
    HomogeneousTree.mem_rigidVertexStabilizer_iff]
  refine ⟨fun ⟨_, hfix⟩ u hu ↦ ?_, fun hfix ↦ ⟨hg, fun u hu ↦ ?_⟩⟩
  · obtain ⟨l, rfl⟩ := (vertexEquiv X).surjective u
    rw [prefix_vertexEquiv_iff] at hu; simp [hfix l hu]
  · have hu' : ¬ (vertexEquiv X v).val <+: (vertexEquiv X u).val := by rwa [prefix_vertexEquiv_iff]
    have h := hfix (vertexEquiv X u) hu'
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, toHomogeneousAut_apply_vertexEquiv] at h
    exact (vertexEquiv X).injective h

private def branchingLayer {X : Type*} (K : Subgroup (TreeAut X)) : ℕ → Subgroup (TreeAut X)
  | 0 => K
  | n + 1 => branchingProduct (branchingLayer K n)

private theorem branchingLayer_le {X : Type*} {G K : Subgroup (TreeAut X)}
    (hK : IsRegularBranchOver G K) : ∀ n, branchingLayer K n ≤ K
  | 0 => le_rfl
  | n + 1 => fun _ hg ↦ hK.branchingProduct_le ⟨hg.1, fun x ↦ branchingLayer_le hK n (hg.2 x)⟩

private theorem branchingLayer_relIndex_ne_zero {X : Type*} [Finite X]
    {G K : Subgroup (TreeAut X)} (hK : IsRegularBranchOver G K) :
    ∀ n, (branchingLayer K n).relIndex G ≠ 0
  | 0 => hK.relIndex_ne_zero
  | n + 1 => by
    cases nonempty_fintype X
    have ihn := branchingLayer_relIndex_ne_zero hK n
    have hleK := branchingLayer_le hK n
    have hleP : branchingLayer K (n + 1) ≤ branchingProduct K := fun _ hg ↦
      ⟨hg.1, fun x ↦ hleK (hg.2 x)⟩
    have hBnK : ((branchingLayer K n).subgroupOf K).FiniteIndex := ⟨fun h0 ↦ by
      have hr := Subgroup.relIndex_mul_relIndex (branchingLayer K n) K G hleK hK.le
      change (branchingLayer K n).relIndex K = 0 at h0; rw [h0, zero_mul] at hr; exact ihn hr.symm⟩
    have hPi :
        (Subgroup.pi Set.univ (fun _ : X ↦ (branchingLayer K n).subgroupOf K)).FiniteIndex := by
      have heq : Subgroup.pi Set.univ (fun _ : X ↦ (branchingLayer K n).subgroupOf K) =
          ⨅ x : X, ((branchingLayer K n).subgroupOf K).comap
            (Pi.evalMonoidHom (fun _ : X ↦ K) x) := by
        ext f; simp [Subgroup.mem_pi, Subgroup.mem_iInf]
      rw [heq]; exact Subgroup.finiteIndex_iInf fun _ ↦ inferInstance
    have hcom : (branchingLayer K (n + 1)).subgroupOf (branchingProduct K) =
        (Subgroup.pi Set.univ (fun _ : X ↦ (branchingLayer K n).subgroupOf K)).comap
          (branchingProductMulEquiv K).toMonoidHom := by
      ext ⟨g, hg⟩; exact ⟨fun h x _ ↦ h.2 x, fun h ↦ ⟨hg.1, fun x ↦ h x (Set.mem_univ x)⟩⟩
    have hBP : ((branchingLayer K (n + 1)).subgroupOf (branchingProduct K)).FiniteIndex := by
      rw [hcom]; infer_instance
    rw [← Subgroup.relIndex_mul_relIndex (branchingLayer K (n + 1)) K G
        (hleP.trans hK.branchingProduct_le) hK.le,
      ← Subgroup.relIndex_mul_relIndex (branchingLayer K (n + 1)) (branchingProduct K) K
        hleP hK.branchingProduct_le]
    exact mul_ne_zero (mul_ne_zero hBP.index_ne_zero hK.relIndex_branchingProduct_ne_zero)
      hK.relIndex_ne_zero

private theorem rigidLift_singleton_mem_rigidVertexStabilizer {X : Type*}
    {G K : Subgroup (TreeAut X)} (hK : IsRegularBranchOver G K) (x : X) (w : List X)
    {h : TreeAut X} (hh : h ∈ rigidVertexStabilizer K w) :
    rigidLift [x] h ∈ rigidVertexStabilizer K (x :: w) := by
  refine ⟨hK.rigidLift_mem [x] hh.1, fun u hu ↦ ?_⟩
  by_cases hxu : [x] <+: u
  · obtain ⟨t, rfl⟩ := hxu
    rw [List.singleton_append, ← List.singleton_append (x := x) (l := t), rigidLift_apply_append,
      hh.2 t fun hp ↦ hu (by simpa [List.cons_prefix_cons] using hp)]
  · exact rigidLift_apply_of_not_prefix hxu h

private theorem noncommProd_rigidLift_singleton_apply {X : Type*} [DecidableEq X] (s : Finset X)
    (f : X → TreeAut X) (hcomm : (↑s : Set X).Pairwise fun x y ↦
      Commute (rigidLift [x] (f x)) (rigidLift [y] (f y))) (x₀ : X) (t : List X) :
    s.noncommProd (fun x ↦ rigidLift [x] (f x)) hcomm (x₀ :: t) =
      if x₀ ∈ s then x₀ :: f x₀ t else x₀ :: t := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ hcomm ha, mul_apply,
      ih (hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))]
    by_cases hx₀s : x₀ ∈ s
    · simp only [hx₀s, Finset.mem_insert_of_mem, ↓reduceIte]
      exact rigidLift_apply_of_not_prefix (fun hp ↦ by
        have h := (List.cons_prefix_cons.mp hp).1; exact ha (h ▸ hx₀s)) _
    · simp only [hx₀s, ↓reduceIte]
      by_cases hxa : x₀ = a
      · subst hxa; simp only [Finset.mem_insert_self, ↓reduceIte]
        rw [← List.singleton_append (x := x₀) (l := t), rigidLift_apply_append,
          List.singleton_append]
      · simp only [Finset.mem_insert, hxa, hx₀s, or_self, ↓reduceIte]
        exact rigidLift_apply_of_not_prefix (fun hp ↦ hxa (List.cons_prefix_cons.mp hp).1.symm) _

private theorem branchingLayer_le_iSup_rigidVertexStabilizer {X : Type*} [Finite X]
    {G K : Subgroup (TreeAut X)} (hK : IsRegularBranchOver G K) :
    ∀ n, branchingLayer K n ≤ ⨆ v : List.Vector X n, rigidVertexStabilizer K v.val
  | 0 => fun _ hg ↦ (le_iSup (fun v : List.Vector X 0 ↦ rigidVertexStabilizer K v.val) ⟨[], rfl⟩)
      (by simpa [branchingLayer] using hg)
  | n + 1 => fun g hg ↦ by
    classical
    cases nonempty_fintype X
    have hg1 : g.firstLevelPerm = 1 := (mem_branchingProduct_iff_firstLevelPerm.mp hg).1
    have hcomm : (↑(Finset.univ : Finset X) : Set X).Pairwise fun x y ↦
        Commute (rigidLift [x] (g.restrictLetter x)) (rigidLift [y] (g.restrictLetter y)) :=
      fun _ _ _ _ hxy ↦ commute_of_mem_rigidVertexStabilizer_of_incomparable
        (G := ⊤) (H := ⊤) (fun hp ↦ hxy (List.cons_prefix_cons.mp hp).1)
        (fun hp ↦ hxy (List.cons_prefix_cons.mp hp).1.symm)
        (rigidLift_mem_rigidVertexStabilizer_top _ _) (rigidLift_mem_rigidVertexStabilizer_top _ _)
    have hprod :
        Finset.univ.noncommProd (fun x : X ↦ rigidLift [x] (g.restrictLetter x)) hcomm = g := by
      ext1 u; cases u with
      | nil => simp
      | cons x₀ t =>
        rw [noncommProd_rigidLift_singleton_apply Finset.univ _ hcomm x₀ t]
        simp only [Finset.mem_univ, ↓reduceIte]; rw [apply_cons, hg1, Equiv.Perm.one_apply]
    rw [← hprod]; refine Subgroup.noncommProd_mem _ hcomm fun x _ ↦ ?_
    have hle_comap : (⨆ w : List.Vector X n, rigidVertexStabilizer K w.val) ≤
        (⨆ v : List.Vector X (n + 1), rigidVertexStabilizer K v.val).comap (rigidLift [x]) :=
      iSup_le fun w ↦ Subgroup.map_le_iff_le_comap.mp <| by
        rintro _ ⟨h, hh, rfl⟩
        exact (le_iSup (fun v : List.Vector X (n + 1) ↦ rigidVertexStabilizer K v.val)
          (List.Vector.cons x w)) (rigidLift_singleton_mem_rigidVertexStabilizer hK x w.val hh)
    exact hle_comap (branchingLayer_le_iSup_rigidVertexStabilizer hK n (hg.2 x))

/-- Every regular branch subgroup `G ≤ TreeAut X` over a finite alphabet `X` with
`2 ≤ Fintype.card X` is a branch group (`Group.IsBranchGroup G`). -/
theorem IsRegularBranch.isBranchGroup {X : Type*} [Fintype X] (hX : 2 ≤ Fintype.card X)
    {G : Subgroup (TreeAut X)} (hG : IsRegularBranch G) : Group.IsBranchGroup G := by
  obtain ⟨K, hK⟩ := hG
  refine ⟨⟨fun _ ↦ Fintype.card X, fun _ ↦ hX, (toHomogeneousAut X).comp G.subtype,
    (toHomogeneousAut_injective X).comp G.subtype_injective,
    (isLevelTransitive_iff_isSphericallyTransitive G).mp hK.isLevelTransitive, fun n ↦ ?_⟩⟩
  let R := HomogeneousTree.rigidLevelStabilizer ((toHomogeneousAut X).comp G.subtype) n
  have hle_Rmap : ⨆ v : List.Vector X n, rigidVertexStabilizer K v.val ≤ R.map G.subtype :=
    iSup_le fun v ↦ by
      have hv_le : rigidVertexStabilizer K v.val ≤ rigidVertexStabilizer G v.val :=
        fun _ hx ↦ ⟨hK.le hx.1, hx.2⟩
      refine hv_le.trans fun g hg ↦ ?_
      have hg_sub : (⟨g, hg.1⟩ : G) ∈ (rigidVertexStabilizer G v.val).subgroupOf G := hg
      rw [subgroupOf_rigidVertexStabilizer_eq] at hg_sub
      exact ⟨⟨g, hg.1⟩, HomogeneousTree.rigidVertexStabilizer_le_rigidLevelStabilizer
        ((toHomogeneousAut X).comp G.subtype) (levelVertexEquiv X n v) hg_sub, rfl⟩
  have hsub_le : (branchingLayer K n).subgroupOf G ≤ R := fun ⟨g, hgG⟩ hgB ↦ by
    obtain ⟨⟨x, hxG⟩, hxR, hxg⟩ := hle_Rmap (branchingLayer_le_iSup_rigidVertexStabilizer hK n hgB)
    exact (Subtype.ext hxg : (⟨x, hxG⟩ : G) = ⟨g, hgG⟩) ▸ hxR
  have hfi : ((branchingLayer K n).subgroupOf G).FiniteIndex :=
    ⟨branchingLayer_relIndex_ne_zero hK n⟩
  exact Subgroup.finiteIndex_of_le hsub_le

end TreeAut

namespace Group

/-- For any finite alphabet `X` with `2 ≤ Fintype.card X`, `TreeAut X` is a branch group. -/
theorem isBranchGroup_treeAut_of_two_le_card {X : Type*} [Fintype X] (hX : 2 ≤ Fintype.card X) :
    IsBranchGroup (TreeAut X) :=
  (MulEquiv.isBranchGroup_iff (TreeAut.toHomogeneousAutEquiv X)).mpr
    (isBranchGroup_homogeneousAut (fun _ ↦ hX))

/-- The full binary rooted tree automorphism group `TreeAut (Fin 2)` is a branch group. -/
theorem isBranchGroup_treeAut : IsBranchGroup (TreeAut (Fin 2)) :=
  isBranchGroup_treeAut_of_two_le_card (by simp)

/-- The trivial group `Unit` is not a branch group. -/
theorem not_isBranchGroup_unit : ¬ IsBranchGroup Unit := not_isBranchGroup_of_finite

/-- The infinite cyclic group `Multiplicative ℤ` is not a branch group. -/
theorem not_isBranchGroup_multiplicative_int : ¬ IsBranchGroup (Multiplicative ℤ) :=
  not_isBranchGroup_of_isMulCommutative

/-- The infinite dihedral group `DihedralGroup 0` is virtually abelian and non-abelian, hence not
a branch group. -/
theorem not_isBranchGroup_dihedralGroup_zero : ¬ IsBranchGroup (DihedralGroup 0) := by
  let rot : Subgroup (DihedralGroup 0) :=
    { carrier := { g | ∃ i : ZMod 0, g = DihedralGroup.r i }
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, DihedralGroup.r_mul_r i j⟩
      inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩ }
  have hcomm : IsMulCommutative rot := ⟨⟨fun x y ↦ Subtype.ext <| by
    obtain ⟨i, hi⟩ := x.property; obtain ⟨j, hj⟩ := y.property
    simp only [Subgroup.coe_mul, hi, hj, DihedralGroup.r_mul_r, add_comm]⟩⟩
  have hq_fin : Finite (DihedralGroup 0 ⧸ rot) := Finite.of_surjective
    (fun b : Bool ↦ QuotientGroup.mk (if b then DihedralGroup.r 0 else DihedralGroup.sr 0))
    fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rcases g with i | i
      · exact ⟨true, QuotientGroup.eq.mpr ⟨i, by simp⟩⟩
      · exact ⟨false, QuotientGroup.eq.mpr ⟨i, by simp⟩⟩
  exact not_isBranchGroup_of_isVirtuallyAbelian
    ⟨rot, hcomm, Subgroup.finiteIndex_of_finite_quotient⟩

end Group

end PaperLib
