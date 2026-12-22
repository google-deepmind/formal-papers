module

public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Branch
public import PaperLib.GroupTheory.Profinite.JustInfinite.HomogeneousTree

/-!
# Bridge Between `SeqTreeAut` Branch Subgroups and `PaperLib.Group.IsBranchGroup`

This module connects spherically homogeneous rooted tree automorphisms `SeqTreeAut X` over
levelwise finite alphabets $X : \mathbb{N} \to \mathrm{Type}^*$ to the canonical homogeneous
degree-sequence rooted tree `PaperLib.HomogeneousTree.Aut (fun n ↦ Nat.card (X n))` and the
canonical abstract branch-group class `PaperLib.Group.IsBranchGroup`.

## Main definitions

- `PaperLib.SeqTreeWord.toHomogeneousVertex`, `PaperLib.LevelWord.toHomogeneousLevelVertex`:
  canonical bijections identifying finite-alphabet sequence-tree words and level words with
  `PaperLib.HomogeneousTree.Vertex` and `PaperLib.HomogeneousTree.LevelVertex`.
- `PaperLib.SeqTreeAut.toHomogeneousAutFinEquiv`, `PaperLib.SeqTreeAut.vertexFinEquiv`,
  `PaperLib.SeqTreeAut.levelVertexFinEquiv`, `PaperLib.SeqTreeAut.toHomogeneousAutEquiv`,
  `PaperLib.SeqTreeAut.toHomogeneousAut`: canonical automorphism group isomorphisms and embeddings
  into `PaperLib.HomogeneousTree.Aut`.

## Main results

- `PaperLib.SeqTreeAut.isLevelTransitive_iff_isSphericallyTransitive`,
  `PaperLib.SeqTreeAut.subgroupOf_rigidVertexStabilizer_eq`,
  `PaperLib.SeqTreeAut.subgroupOf_rigidLevelStabilizer_le`: correspondence of level/spherical
  transitivity and rigid stabilizers across the bridge.
- `PaperLib.SeqTreeAut.IsBranchSubgroup.isBranchGroup`,
  `PaperLib.Group.IsBranchGroup.of_mulEquiv_seqBranchSubgroup`,
  `PaperLib.SeqTreeAut.isBranchGroup_top`, `PaperLib.SeqTreeAut.growingFin_isBranchGroup`:
  transfer of branch subgroups and full automorphism groups to `PaperLib.Group.IsBranchGroup`.

## References

- R. I. Grigorchuk, *Just Infinite Branch Groups*, in *New Horizons in Pro-$p$ Groups*,
  Birkhäuser (2000), DOI: `10.1007/978-1-4612-1380-2_4`.
- L. Bartholdi, R. I. Grigorchuk, and Z. Šunić, *Branch groups*, in *Handbook of Algebra*,
  Vol. 3, Elsevier (2003), DOI: `10.1016/s1570-7954(03)80078-5`.
- V. Nekrashevych, *Self-Similar Groups*, AMS Mathematical Surveys and Monographs 117 (2005),
  DOI: `10.1090/surv/117`.
* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped _root_.SeqTreeWord

/-! ### 1. Vertex and Level-Word Bridges -/

namespace SeqTreeWord

/-- Canonical bijection between `SeqTreeWord (fun n ↦ Fin (m n))` and `HomogeneousTree.Vertex m`.
-/
def toHomogeneousVertex (m : ℕ → ℕ) :
    SeqTreeWord (fun n ↦ Fin (m n)) ≃ HomogeneousTree.Vertex m where
  toFun w :=
    ⟨List.ofFn (fun i : Fin w.1 ↦ (w.2 i).val), fun i hi ↦ by
      simp only [List.length_ofFn] at hi
      rw [List.getElem_ofFn]
      exact (w.2 ⟨i, hi⟩).isLt⟩
  invFun v := ⟨v.val.length, fun i ↦ ⟨v.val[i.val], v.property i.val i.isLt⟩⟩
  left_inv w := _root_.SeqTreeWord.ext List.length_ofFn fun i hi ↦ Fin.ext <| by
    simp only [List.getElem_ofFn]
  right_inv v := HomogeneousTree.Vertex.ext <| List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- Underlying list of `PaperLib.SeqTreeWord.toHomogeneousVertex m w`. -/
@[simp]
theorem toHomogeneousVertex_apply_val (m : ℕ → ℕ) (w : SeqTreeWord (fun n ↦ Fin (m n))) :
    (toHomogeneousVertex m w).val = List.ofFn (fun i : Fin w.1 ↦ (w.2 i).val) := by rfl

/-- `PaperLib.SeqTreeWord.toHomogeneousVertex` preserves word lengths. -/
theorem length_toHomogeneousVertex (m : ℕ → ℕ) (w : SeqTreeWord (fun n ↦ Fin (m n))) :
    (toHomogeneousVertex m w).val.length = w.1 := by simp

/-- `PaperLib.SeqTreeWord.toHomogeneousVertex` preserves and reflects prefixes. -/
theorem isPrefix_toHomogeneousVertex_iff (m : ℕ → ℕ)
    {u v : SeqTreeWord (fun n ↦ Fin (m n))} :
    (toHomogeneousVertex m u).val <+: (toHomogeneousVertex m v).val ↔ u ≤_pref v := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨hle, h⟩ ↦ ?_⟩
  · have hlen := congrArg List.length ht
    simp only [toHomogeneousVertex_apply_val, List.length_append, List.length_ofFn] at hlen
    refine ⟨by omega, fun i ↦ Fin.ext ?_⟩
    have hi := congrArg (fun l ↦ l[i.val]?) ht
    rw [List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp),
      List.getElem?_eq_getElem (by simp; omega)] at hi
    simpa [List.getElem_ofFn] using hi
  · refine ⟨List.ofFn (fun j : Fin (v.1 - u.1) ↦ (v.2 ⟨u.1 + j.val, by omega⟩).val),
      List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_⟩
    simp only [toHomogeneousVertex_apply_val] at hi₁ hi₂ ⊢
    simp only [List.length_append, List.length_ofFn] at hi₁ hi₂
    by_cases hiu : i < u.1
    · rw [List.getElem_append_left (by simpa using hiu), List.getElem_ofFn, List.getElem_ofFn]
      exact congrArg Fin.val (h ⟨i, hiu⟩)
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hiu),
        List.getElem_ofFn, List.getElem_ofFn]
      exact congrArg (fun k ↦ (v.2 k).val) <|
        Fin.ext (by simp only [List.length_ofFn]; exact Nat.add_sub_cancel' (Nat.le_of_not_lt hiu))

/-- Inverse of `PaperLib.SeqTreeWord.toHomogeneousVertex` preserves and reflects prefixes. -/
@[simp]
theorem isPrefix_toHomogeneousVertex_symm_iff (m : ℕ → ℕ) {u v : HomogeneousTree.Vertex m} :
    (toHomogeneousVertex m).symm u ≤_pref (toHomogeneousVertex m).symm v ↔ u.val <+: v.val := by
  rw [← isPrefix_toHomogeneousVertex_iff m, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end SeqTreeWord

namespace LevelWord

/-- Canonical bijection between `LevelWord (fun k ↦ Fin (m k)) n` and
`PaperLib.HomogeneousTree.LevelVertex m n`. -/
def toHomogeneousLevelVertex (m : ℕ → ℕ) (n : ℕ) :
    LevelWord (fun k ↦ Fin (m k)) n ≃ HomogeneousTree.LevelVertex m n :=
  (HomogeneousTree.levelVertexEquivPiFin m n).symm

/-- Underlying vertex of `PaperLib.LevelWord.toHomogeneousLevelVertex m n v`. -/
@[simp]
theorem toHomogeneousLevelVertex_val (m : ℕ → ℕ) (n : ℕ)
    (v : LevelWord (fun k ↦ Fin (m k)) n) :
    (toHomogeneousLevelVertex m n v).val = SeqTreeWord.toHomogeneousVertex m ⟨n, v⟩ :=
  HomogeneousTree.Vertex.ext (HomogeneousTree.levelVertexEquivPiFin_symm_apply_val m n v)

end LevelWord

/-! ### 2. Automorphism Group Bridge and Branch Transfer -/

namespace SeqTreeAut

open _root_.SeqTreeAut

/-- Canonical group isomorphism
`SeqTreeAut (fun n ↦ Fin (m n)) ≃* PaperLib.HomogeneousTree.Aut m`. -/
def toHomogeneousAutFinEquiv (m : ℕ → ℕ) :
    SeqTreeAut (fun n ↦ Fin (m n)) ≃* HomogeneousTree.Aut m where
  toFun g :=
    ⟨(SeqTreeWord.toHomogeneousVertex m).permCongr (toPerm g),
      fun v ↦ by
        simp only [Equiv.permCongr_apply, SeqTreeWord.length_toHomogeneousVertex,
          toPerm_apply, length_apply]
        rw [← SeqTreeWord.length_toHomogeneousVertex m ((SeqTreeWord.toHomogeneousVertex m).symm v),
          Equiv.apply_symm_apply],
      fun {_ _} huv ↦ by
        simpa only [Equiv.permCongr_apply, SeqTreeWord.isPrefix_toHomogeneousVertex_iff,
          toPerm_apply, prefix_iff, SeqTreeWord.isPrefix_toHomogeneousVertex_symm_iff] using huv⟩
  invFun g :=
    ⟨(SeqTreeWord.toHomogeneousVertex m).symm.permCongr (HomogeneousTree.Aut.toPerm m g),
      fun v ↦ by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, HomogeneousTree.Aut.toPerm_apply]
        have h1 := SeqTreeWord.length_toHomogeneousVertex m
          ((SeqTreeWord.toHomogeneousVertex m).symm (g (SeqTreeWord.toHomogeneousVertex m v)))
        rw [Equiv.apply_symm_apply, g.length_apply,
          SeqTreeWord.length_toHomogeneousVertex] at h1
        exact h1.symm,
      fun {_ _} huv ↦ by
        simpa only [Equiv.permCongr_apply, Equiv.symm_symm,
          SeqTreeWord.isPrefix_toHomogeneousVertex_symm_iff,
          HomogeneousTree.Aut.toPerm_apply, HomogeneousTree.Aut.prefix_iff,
          SeqTreeWord.isPrefix_toHomogeneousVertex_iff] using huv⟩
  left_inv g := _root_.SeqTreeAut.ext fun v ↦ by
    let g' : HomogeneousTree.Aut m :=
      ⟨(SeqTreeWord.toHomogeneousVertex m).permCongr (toPerm g),
        fun w ↦ by
          simp only [Equiv.permCongr_apply, SeqTreeWord.length_toHomogeneousVertex,
            toPerm_apply, length_apply]
          rw [← SeqTreeWord.length_toHomogeneousVertex m
            ((SeqTreeWord.toHomogeneousVertex m).symm w), Equiv.apply_symm_apply],
        fun {_ _} huv ↦ by
          simpa only [Equiv.permCongr_apply, SeqTreeWord.isPrefix_toHomogeneousVertex_iff,
            toPerm_apply, prefix_iff, SeqTreeWord.isPrefix_toHomogeneousVertex_symm_iff] using huv⟩
    change (SeqTreeWord.toHomogeneousVertex m).symm
      (HomogeneousTree.Aut.toPerm m g' (SeqTreeWord.toHomogeneousVertex m v)) = g v
    rw [HomogeneousTree.Aut.toPerm_apply]
    change (SeqTreeWord.toHomogeneousVertex m).symm
      (SeqTreeWord.toHomogeneousVertex m
        (g ((SeqTreeWord.toHomogeneousVertex m).symm
          (SeqTreeWord.toHomogeneousVertex m v)))) = g v
    simp
  right_inv g := HomogeneousTree.Aut.ext fun v ↦ by
    change SeqTreeWord.toHomogeneousVertex m
      ((SeqTreeWord.toHomogeneousVertex m).symm
        (HomogeneousTree.Aut.toPerm m g (SeqTreeWord.toHomogeneousVertex m
          ((SeqTreeWord.toHomogeneousVertex m).symm v)))) = g v
    simp
  map_mul' g h := HomogeneousTree.Aut.ext fun v ↦ by
    change SeqTreeWord.toHomogeneousVertex m
      ((g * h) ((SeqTreeWord.toHomogeneousVertex m).symm v)) =
        SeqTreeWord.toHomogeneousVertex m
          (g ((SeqTreeWord.toHomogeneousVertex m).symm
            (SeqTreeWord.toHomogeneousVertex m
              (h ((SeqTreeWord.toHomogeneousVertex m).symm v)))))
    simp

/-- Forward evaluation of `PaperLib.SeqTreeAut.toHomogeneousAutFinEquiv m` at a vertex `v`. -/
@[simp]
theorem toHomogeneousAutFinEquiv_apply (m : ℕ → ℕ) (g : SeqTreeAut (fun n ↦ Fin (m n)))
    (v : HomogeneousTree.Vertex m) :
    toHomogeneousAutFinEquiv m g v =
      SeqTreeWord.toHomogeneousVertex m (g ((SeqTreeWord.toHomogeneousVertex m).symm v)) := by rfl

/-- Inverse evaluation of `PaperLib.SeqTreeAut.toHomogeneousAutFinEquiv m` at a word `w`. -/
@[simp]
theorem toHomogeneousAutFinEquiv_symm_apply (m : ℕ → ℕ) (g : HomogeneousTree.Aut m)
    (w : SeqTreeWord (fun n ↦ Fin (m n))) :
    (toHomogeneousAutFinEquiv m).symm g w =
      (SeqTreeWord.toHomogeneousVertex m).symm
        (g (SeqTreeWord.toHomogeneousVertex m w)) := by
  change (SeqTreeWord.toHomogeneousVertex m).symm
    (HomogeneousTree.Aut.toPerm m g (SeqTreeWord.toHomogeneousVertex m w)) = _
  rw [HomogeneousTree.Aut.toPerm_apply]

section FiniteAlphabet

variable (X : ℕ → Type*) [∀ n, Finite (X n)]

/-- Canonical bijection `SeqTreeWord X ≃ PaperLib.HomogeneousTree.Vertex (fun n ↦ Nat.card (X n))`
induced by `Finite.equivFin`. -/
@[expose] noncomputable def vertexFinEquiv :
    SeqTreeWord X ≃ HomogeneousTree.Vertex (fun n ↦ Nat.card (X n)) :=
  (_root_.SeqTreeWord.relabelEquiv fun n ↦ Finite.equivFin (X n)).trans
    (SeqTreeWord.toHomogeneousVertex fun n ↦ Nat.card (X n))

/-- Canonical bijection
`LevelWord X n ≃ PaperLib.HomogeneousTree.LevelVertex (fun k ↦ Nat.card (X k)) n`
induced by `Finite.equivFin`. -/
noncomputable def levelVertexFinEquiv (n : ℕ) :
    LevelWord X n ≃ HomogeneousTree.LevelVertex (fun k ↦ Nat.card (X k)) n :=
  (Equiv.piCongrRight fun i : Fin n ↦ Finite.equivFin (X i.val)).trans
    (LevelWord.toHomogeneousLevelVertex (fun k ↦ Nat.card (X k)) n)

/-- Underlying vertex of `PaperLib.SeqTreeAut.levelVertexFinEquiv X n v`. -/
@[simp]
theorem levelVertexFinEquiv_val (n : ℕ) (v : LevelWord X n) :
    (levelVertexFinEquiv X n v).val = vertexFinEquiv X ⟨n, v⟩ :=
  LevelWord.toHomogeneousLevelVertex_val (fun k ↦ Nat.card (X k)) n _

/-- `PaperLib.SeqTreeAut.vertexFinEquiv` preserves and reflects prefixes. -/
theorem isPrefix_vertexFinEquiv_iff {u v : SeqTreeWord X} :
    (vertexFinEquiv X u).val <+: (vertexFinEquiv X v).val ↔ u ≤_pref v := by
  simp only [vertexFinEquiv, Equiv.trans_apply, SeqTreeWord.isPrefix_toHomogeneousVertex_iff,
    _root_.SeqTreeWord.relabelEquiv_isPrefix_iff]

/-- Canonical group isomorphism
`SeqTreeAut X ≃* PaperLib.HomogeneousTree.Aut (fun n ↦ Nat.card (X n))` over levelwise finite
alphabets. -/
@[expose] noncomputable def toHomogeneousAutEquiv :
    SeqTreeAut X ≃* HomogeneousTree.Aut (fun n ↦ Nat.card (X n)) :=
  (relabelMulEquiv fun n ↦ Finite.equivFin (X n)).trans
    (toHomogeneousAutFinEquiv fun n ↦ Nat.card (X n))

/-- Canonical embedding homomorphism
`SeqTreeAut X →* PaperLib.HomogeneousTree.Aut (fun n ↦ Nat.card (X n))`. -/
noncomputable def toHomogeneousAut :
    SeqTreeAut X →* HomogeneousTree.Aut (fun n ↦ Nat.card (X n)) :=
  (toHomogeneousAutEquiv X).toMonoidHom

/-- Definitional unfolding of `PaperLib.SeqTreeAut.toHomogeneousAut`. -/
theorem toHomogeneousAut_def :
    toHomogeneousAut X = (toHomogeneousAutEquiv X).toMonoidHom := by rfl

/-- `PaperLib.SeqTreeAut.toHomogeneousAut X` is injective (indeed bijective). -/
theorem toHomogeneousAut_injective : Function.Injective (toHomogeneousAut X) :=
  (toHomogeneousAutEquiv X).injective

/-- Evaluation of `PaperLib.SeqTreeAut.toHomogeneousAut X g` at `vertexFinEquiv X u`. -/
@[simp]
theorem toHomogeneousAut_apply_vertexFinEquiv (g : SeqTreeAut X) (u : SeqTreeWord X) :
    toHomogeneousAut X g (vertexFinEquiv X u) = vertexFinEquiv X (g u) := by
  change SeqTreeWord.toHomogeneousVertex _
      (relabelMulEquiv (fun n ↦ Finite.equivFin (X n)) g
        ((SeqTreeWord.toHomogeneousVertex _).symm
          (SeqTreeWord.toHomogeneousVertex _
            (_root_.SeqTreeWord.relabelEquiv (fun n ↦ Finite.equivFin (X n)) u)))) =
    SeqTreeWord.toHomogeneousVertex _
      (_root_.SeqTreeWord.relabelEquiv (fun n ↦ Finite.equivFin (X n)) (g u))
  simp

/-- Equivariance of `levelVertexFinEquiv X n` with respect to `toHomogeneousAut X`. -/
@[simp]
theorem toHomogeneousAut_smul_levelVertexFinEquiv (g : SeqTreeAut X) {n : ℕ}
    (v : LevelWord X n) :
    toHomogeneousAut X g • levelVertexFinEquiv X n v = levelVertexFinEquiv X n (g • v) := by
  apply HomogeneousTree.LevelVertex.ext
  rw [HomogeneousTree.Aut.smul_levelVertex_val, levelVertexFinEquiv_val, levelVertexFinEquiv_val,
    toHomogeneousAut_apply_vertexFinEquiv, mk_smul_levelWord]

/-- A subgroup `G ≤ SeqTreeAut X` is level-transitive iff `(toHomogeneousAut X).comp G.subtype`
is spherically transitive. -/
theorem isLevelTransitive_iff_isSphericallyTransitive (G : Subgroup (SeqTreeAut X)) :
    IsLevelTransitive G ↔
      HomogeneousTree.IsSphericallyTransitive ((toHomogeneousAut X).comp G.subtype) := by
  rw [isLevelTransitive_iff, HomogeneousTree.isSphericallyTransitive_iff]
  refine ⟨fun h n u v ↦ ?_, fun h n ↦ ⟨fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hgu⟩ := (h n).exists_smul_eq
      ((levelVertexFinEquiv X n).symm u) ((levelVertexFinEquiv X n).symm v)
    refine ⟨⟨g, hg⟩, ?_⟩
    have hcongr :=
      congrArg (levelVertexFinEquiv X n) (hgu : g • (levelVertexFinEquiv X n).symm u = _)
    rw [Equiv.apply_symm_apply] at hcongr
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← hcongr]
    simpa using toHomogeneousAut_smul_levelVertexFinEquiv X g ((levelVertexFinEquiv X n).symm u)
  · obtain ⟨⟨g, hg⟩, hgu⟩ := h n (levelVertexFinEquiv X n u) (levelVertexFinEquiv X n v)
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype,
      toHomogeneousAut_smul_levelVertexFinEquiv] at hgu
    exact ⟨⟨g, hg⟩, (levelVertexFinEquiv X n).injective hgu⟩

/-- Interoperation of rigid vertex stabilizers between `SeqTreeAut` and `HomogeneousTree`. -/
theorem subgroupOf_rigidVertexStabilizer_eq (G : Subgroup (SeqTreeAut X)) {n : ℕ}
    (v : LevelWord X n) :
    (rigidVertexStabilizer G v).subgroupOf G =
      HomogeneousTree.rigidVertexStabilizer ((toHomogeneousAut X).comp G.subtype)
        (vertexFinEquiv X ⟨n, v⟩) := by
  ext ⟨g, hg⟩
  rw [Subgroup.mem_subgroupOf, mem_rigidVertexStabilizer_iff,
    HomogeneousTree.mem_rigidVertexStabilizer_iff]
  refine ⟨fun ⟨_, hfix⟩ u hu ↦ ?_, fun hfix ↦ ⟨hg, fun u hu ↦ ?_⟩⟩
  · obtain ⟨w, rfl⟩ := (vertexFinEquiv X).surjective u
    rw [isPrefix_vertexFinEquiv_iff] at hu
    simp [hfix w hu]
  · have hu' : ¬ (vertexFinEquiv X ⟨n, v⟩).val <+: (vertexFinEquiv X u).val := by
      rwa [isPrefix_vertexFinEquiv_iff]
    have h := hfix (vertexFinEquiv X u) hu'
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
      toHomogeneousAut_apply_vertexFinEquiv] at h
    exact (vertexFinEquiv X).injective h

/-- The rigid level-`n` stabilizer of `G ≤ SeqTreeAut X` lies inside the transferred
`HomogeneousTree.rigidLevelStabilizer`. -/
theorem subgroupOf_rigidLevelStabilizer_le (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    (rigidLevelStabilizer G n).subgroupOf G ≤
      HomogeneousTree.rigidLevelStabilizer ((toHomogeneousAut X).comp G.subtype) n := by
  let R := HomogeneousTree.rigidLevelStabilizer ((toHomogeneousAut X).comp G.subtype) n
  have hle_map : rigidLevelStabilizer G n ≤ R.map G.subtype := by
    rw [rigidLevelStabilizer_def]
    refine iSup_le fun v g hg ↦ ?_
    have hgG : g ∈ G := rigidVertexStabilizer_le G v hg
    have hg_sub : (⟨g, hgG⟩ : G) ∈ (rigidVertexStabilizer G v).subgroupOf G := hg
    rw [subgroupOf_rigidVertexStabilizer_eq, ← levelVertexFinEquiv_val] at hg_sub
    exact ⟨⟨g, hgG⟩, HomogeneousTree.rigidVertexStabilizer_le_rigidLevelStabilizer
      ((toHomogeneousAut X).comp G.subtype) (levelVertexFinEquiv X n v) hg_sub, rfl⟩
  intro ⟨g, hg⟩ hgR
  obtain ⟨⟨x, hxG⟩, hxR, hxg⟩ := hle_map hgR
  exact (Subtype.ext hxg : (⟨x, hxG⟩ : G) = ⟨g, hg⟩) ▸ hxR

end FiniteAlphabet

/-- Every branch subgroup `H ≤ SeqTreeAut X` over levelwise finite alphabets with
`∀ n, 2 ≤ Nat.card (X n)` is a branch group (`PaperLib.Group.IsBranchGroup H`). -/
theorem IsBranchSubgroup.isBranchGroup {X : ℕ → Type*} [∀ n, Finite (X n)]
    (hX : ∀ n, 2 ≤ Nat.card (X n)) {H : Subgroup (SeqTreeAut X)}
    (hH : IsBranchSubgroup H) : Group.IsBranchGroup H := by
  refine ⟨⟨fun n ↦ Nat.card (X n), hX, (toHomogeneousAut X).comp H.subtype,
    (toHomogeneousAut_injective X).comp H.subtype_injective,
    (isLevelTransitive_iff_isSphericallyTransitive X H).mp hH.isLevelTransitive, fun n ↦ ?_⟩⟩
  have := hH.finiteIndex_rigidLevelStabilizer_subgroupOf n
  exact Subgroup.finiteIndex_of_le (subgroupOf_rigidLevelStabilizer_le X H n)

end SeqTreeAut

namespace Group

/-- Any group isomorphic to a branch subgroup `H ≤ SeqTreeAut X` over levelwise finite alphabets
with `∀ n, 2 ≤ Nat.card (X n)` is a `PaperLib.Group.IsBranchGroup`. -/
theorem IsBranchGroup.of_mulEquiv_seqBranchSubgroup {G : Type*} [Group G]
    {X : ℕ → Type*} [∀ n, Finite (X n)] (hX : ∀ n, 2 ≤ Nat.card (X n))
    {H : Subgroup (SeqTreeAut X)} (hH : _root_.SeqTreeAut.IsBranchSubgroup H) (e : G ≃* H) :
    IsBranchGroup G :=
  (MulEquiv.isBranchGroup_iff e).mpr (SeqTreeAut.IsBranchSubgroup.isBranchGroup hX hH)

end Group

namespace SeqTreeAut

/-- Over levelwise finite alphabets with `∀ n, 2 ≤ Nat.card (X n)`, `SeqTreeAut X` is an
abstract branch group. -/
theorem isBranchGroup_top {X : ℕ → Type*} [∀ n, Finite (X n)] (hX : ∀ n, 2 ≤ Nat.card (X n)) :
    Group.IsBranchGroup (SeqTreeAut X) :=
  Group.IsBranchGroup.of_mulEquiv_seqBranchSubgroup hX _root_.SeqTreeAut.isBranchSubgroup_top
    Subgroup.topEquiv.symm

/-- `SeqTreeAut (fun n ↦ Fin (n + 2))` is an abstract branch group. -/
theorem growingFin_isBranchGroup : Group.IsBranchGroup (SeqTreeAut (fun n ↦ Fin (n + 2))) :=
  isBranchGroup_top (fun _ ↦ by simp)

end SeqTreeAut

end PaperLib

end
