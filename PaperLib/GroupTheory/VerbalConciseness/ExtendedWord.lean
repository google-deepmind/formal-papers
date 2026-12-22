module

public import PaperLib.GroupTheory.VerbalConciseness.OuterCommutator

/-!
# Extended Outer Commutator Words and Outer Commutator Terms

This module formalizes extended words (`Group.ExtendedWord`), their auxiliary-variable degree
and count, free-group embeddings, normal-subset and subgroup evaluations, the `[Fe-Pi]` Lemma 3.2
bounded-length product absorption bound (`Group.ExtendedWord.evalSet_subset_subsetPow`), and
outer commutator terms (`Group.OuterCommutatorTerm`) for substituting tuples of normal subgroups.

## Main declarations

* **Extended words**:
  `Group.ExtendedWord`, `Group.ExtendedWord.degree`, `Group.ExtendedWord.auxCount`,
  `Group.ExtendedWord.eval`, `Group.ExtendedWord.toFreeGroup`,
  `Group.ExtendedWord.evalWord_toFreeGroup`,
  `Group.ExtendedWord.isOuterCommutatorOn_toFreeGroup`,
  `Group.ExtendedWord.evalSet`, `Group.ExtendedWord.mem_evalSet_iff`,
  `Group.ExtendedWord.eval_mem_evalSet`, `Group.ExtendedWord.evalSet_eq_wordSubsetValues`,
  `Group.ExtendedWord.isNormalSubset_evalSet`, `Group.ExtendedWord.evalSubgroup`,
  `Group.ExtendedWord.evalSubgroup_normal`,
  `Group.ExtendedWord.evalSubgroup_closure_eq_closure_evalSet`,
  `Group.ExtendedWord.evalSubgroup_eq_closure_evalSet`,
  `Group.ExtendedWord.evalSet_subset_subsetPow`,
  `Group.ExtendedWord.evalSet_subset_subsetPow_const`.
* **Outer commutator terms**:
  `Group.OuterCommutatorTerm`, `Group.OuterCommutatorTerm.evalSet`,
  `Group.OuterCommutatorTerm.evalSubgroup`,
  `Group.OuterCommutatorTerm.isNormalSubset_evalSet`,
  `Group.OuterCommutatorTerm.evalSubgroup_normal`,
  `Group.OuterCommutatorTerm.evalSubgroup_closure_eq_closure_evalSet`,
  `Group.OuterCommutatorTerm.evalSubgroup_le_of_mem_range`,
  `Group.OuterCommutatorTerm.evalSubgroup_le_component`,
  `Group.OuterCommutatorTerm.evalSet_subset_subsetPow`,
  `Group.OuterCommutatorTerm.evalSet_subset_subsetPow_of_mem_range`.
* **Concrete witness**:
  `Group.ExtendedWord.extendedWord_solvable_witness`.

## References

* Gustavo A. Fernández-Alcober, Matteo Pintonello, *Conciseness on normal subgroups and new
  concise words from outer commutator words*, arXiv:2404.00023 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open scoped commutatorElement

namespace Group

/-! ### 1. Extended Words of Outer Commutator Trees -/

/-- Extended word `v` of an outer commutator tree `t`, built recursively from base trees by
commutators (`comm`) and auxiliary commutator wrappings (`wrapLeft`, `wrapRight`). -/
inductive ExtendedWord : OuterCommutatorTree → Type
  | base (t : OuterCommutatorTree) : ExtendedWord t
  | wrapLeft (c : OuterCommutatorTree) {t : OuterCommutatorTree} (v : ExtendedWord t) :
      ExtendedWord t
  | wrapRight {t : OuterCommutatorTree} (v : ExtendedWord t) (c : OuterCommutatorTree) :
      ExtendedWord t
  | comm {tl tr : OuterCommutatorTree} (vl : ExtendedWord tl) (vr : ExtendedWord tr) :
      ExtendedWord (.comm tl tr)

namespace ExtendedWord

/-- Auxiliary wrapping degree of an extended word `v` (number of `wrapLeft`/`wrapRight` layers,
additive across `comm`). -/
@[expose] def degree : {t : OuterCommutatorTree} → ExtendedWord t → ℕ
  | _, .base _ => 0
  | _, .wrapLeft _ v => v.degree + 1
  | _, .wrapRight v _ => v.degree + 1
  | _, .comm vl vr => vl.degree + vr.degree

/-- Degree of a base extended word is `0`. -/
@[simp, grind =]
theorem degree_base (t : OuterCommutatorTree) : (base t).degree = 0 :=
  rfl

/-- Degree adds `1` under `wrapLeft`. -/
@[simp, grind =]
theorem degree_wrapLeft (c : OuterCommutatorTree) {t : OuterCommutatorTree} (v : ExtendedWord t) :
    (wrapLeft c v).degree = v.degree + 1 :=
  rfl

/-- Degree adds `1` under `wrapRight`. -/
@[simp, grind =]
theorem degree_wrapRight {t : OuterCommutatorTree} (v : ExtendedWord t) (c : OuterCommutatorTree) :
    (wrapRight v c).degree = v.degree + 1 :=
  rfl

/-- Degree adds under `comm`. -/
@[simp, grind =]
theorem degree_comm {tl tr : OuterCommutatorTree} (vl : ExtendedWord tl) (vr : ExtendedWord tr) :
    (comm vl vr).degree = vl.degree + vr.degree :=
  rfl

/-- Number of auxiliary variables in `ExtendedWord t`. -/
@[expose] def auxCount : {t : OuterCommutatorTree} → ExtendedWord t → ℕ
  | _, .base _ => 0
  | _, .wrapLeft c v => c.arity + v.auxCount
  | _, .wrapRight v c => v.auxCount + c.arity
  | _, .comm vl vr => vl.auxCount + vr.auxCount

/-- Auxiliary count of a base extended word is `0`. -/
@[simp, grind =]
theorem auxCount_base (t : OuterCommutatorTree) : (base t).auxCount = 0 :=
  rfl

/-- Auxiliary count under `wrapLeft`. -/
@[simp, grind =]
theorem auxCount_wrapLeft (c : OuterCommutatorTree) {t : OuterCommutatorTree}
    (v : ExtendedWord t) : (wrapLeft c v).auxCount = c.arity + v.auxCount :=
  rfl

/-- Auxiliary count under `wrapRight`. -/
@[simp, grind =]
theorem auxCount_wrapRight {t : OuterCommutatorTree} (v : ExtendedWord t)
    (c : OuterCommutatorTree) : (wrapRight v c).auxCount = v.auxCount + c.arity :=
  rfl

/-- Auxiliary count under `comm`. -/
@[simp, grind =]
theorem auxCount_comm {tl tr : OuterCommutatorTree} (vl : ExtendedWord tl)
    (vr : ExtendedWord tr) : (comm vl vr).auxCount = vl.auxCount + vr.auxCount :=
  rfl

section Eval

variable {G : Type*} [Group G]

/-- Element evaluation `v.eval x y : G` at primary assignment `x : Fin t.arity → G` and
auxiliary assignment `y : Fin v.auxCount → G`. -/
@[expose] def eval :
    {t : OuterCommutatorTree} → (v : ExtendedWord t) → (Fin t.arity → G) → (Fin v.auxCount → G) → G
  | _, .base t, x, _ => FreeGroup.evalWord t.toFreeGroup x
  | _, .wrapLeft c v, x, y =>
    ⁅FreeGroup.evalWord c.toFreeGroup (fun i ↦ y (Fin.castAdd v.auxCount i)),
      v.eval x (fun k ↦ y (Fin.natAdd c.arity k))⁆
  | _, .wrapRight v c, x, y =>
    ⁅v.eval x (fun i ↦ y (Fin.castAdd c.arity i)),
      FreeGroup.evalWord c.toFreeGroup (fun k ↦ y (Fin.natAdd v.auxCount k))⁆
  | _, .comm vl vr, x, y =>
    ⁅vl.eval (fun j ↦ x (Fin.castAdd _ j)) (fun j ↦ y (Fin.castAdd vr.auxCount j)),
      vr.eval (fun k ↦ x (Fin.natAdd _ k)) (fun k ↦ y (Fin.natAdd vl.auxCount k))⁆

/-- Evaluation of `base t`. -/
@[simp, grind =]
theorem eval_base (t : OuterCommutatorTree) (x : Fin t.arity → G)
    (y : Fin (base t).auxCount → G) : (base t).eval x y = FreeGroup.evalWord t.toFreeGroup x :=
  rfl

/-- Evaluation of `wrapLeft c v`. -/
@[simp, grind =]
theorem eval_wrapLeft (c : OuterCommutatorTree) {t : OuterCommutatorTree} (v : ExtendedWord t)
    (x : Fin t.arity → G) (y : Fin (wrapLeft c v).auxCount → G) :
    (wrapLeft c v).eval x y =
      ⁅FreeGroup.evalWord c.toFreeGroup (fun i ↦ y (Fin.castAdd v.auxCount i)),
        v.eval x (fun k ↦ y (Fin.natAdd c.arity k))⁆ :=
  rfl

/-- Evaluation of `wrapRight v c`. -/
@[simp, grind =]
theorem eval_wrapRight {t : OuterCommutatorTree} (v : ExtendedWord t) (c : OuterCommutatorTree)
    (x : Fin t.arity → G) (y : Fin (wrapRight v c).auxCount → G) :
    (wrapRight v c).eval x y =
      ⁅v.eval x (fun i ↦ y (Fin.castAdd c.arity i)),
        FreeGroup.evalWord c.toFreeGroup (fun k ↦ y (Fin.natAdd v.auxCount k))⁆ :=
  rfl

/-- Evaluation of `comm vl vr`. -/
@[simp, grind =]
theorem eval_comm {tl tr : OuterCommutatorTree} (vl : ExtendedWord tl) (vr : ExtendedWord tr)
    (x : Fin (OuterCommutatorTree.comm tl tr).arity → G)
    (y : Fin (comm vl vr).auxCount → G) :
    (comm vl vr).eval x y =
      ⁅vl.eval (fun j ↦ x (Fin.castAdd tr.arity j)) (fun j ↦ y (Fin.castAdd vr.auxCount j)),
        vr.eval (fun k ↦ x (Fin.natAdd tl.arity k)) (fun k ↦ y (Fin.natAdd vl.auxCount k))⁆ :=
  rfl

/-- Set of values `v.evalSet SX SY` of an extended word `v` on primary subset tuple
`SX : Fin t.arity → Set G` and auxiliary subset tuple `SY : Fin v.auxCount → Set G`. -/
@[expose] def evalSet :
    {t : OuterCommutatorTree} → (v : ExtendedWord t) →
      (Fin t.arity → Set G) → (Fin v.auxCount → Set G) → Set G
  | _, .base t, SX, _ => t.evalSet SX
  | _, .wrapLeft c v, SX, SY =>
    commutatorSubset (c.evalSet (fun i ↦ SY (Fin.castAdd v.auxCount i)))
      (v.evalSet SX (fun k ↦ SY (Fin.natAdd c.arity k)))
  | _, .wrapRight v c, SX, SY =>
    commutatorSubset (v.evalSet SX (fun i ↦ SY (Fin.castAdd c.arity i)))
      (c.evalSet (fun k ↦ SY (Fin.natAdd v.auxCount k)))
  | _, .comm vl vr, SX, SY =>
    commutatorSubset
      (vl.evalSet (fun j ↦ SX (Fin.castAdd _ j)) (fun j ↦ SY (Fin.castAdd vr.auxCount j)))
      (vr.evalSet (fun k ↦ SX (Fin.natAdd _ k)) (fun k ↦ SY (Fin.natAdd vl.auxCount k)))

/-- `evalSet` on `base t`. -/
@[simp, grind =]
theorem evalSet_base (t : OuterCommutatorTree) (SX : Fin t.arity → Set G)
    (SY : Fin (base t).auxCount → Set G) : (base t).evalSet SX SY = t.evalSet SX :=
  rfl

/-- `evalSet` on `wrapLeft c v`. -/
@[simp, grind =]
theorem evalSet_wrapLeft (c : OuterCommutatorTree) {t : OuterCommutatorTree} (v : ExtendedWord t)
    (SX : Fin t.arity → Set G) (SY : Fin (wrapLeft c v).auxCount → Set G) :
    (wrapLeft c v).evalSet SX SY =
      commutatorSubset (c.evalSet (fun i ↦ SY (Fin.castAdd v.auxCount i)))
        (v.evalSet SX (fun k ↦ SY (Fin.natAdd c.arity k))) :=
  rfl

/-- `evalSet` on `wrapRight v c`. -/
@[simp, grind =]
theorem evalSet_wrapRight {t : OuterCommutatorTree} (v : ExtendedWord t) (c : OuterCommutatorTree)
    (SX : Fin t.arity → Set G) (SY : Fin (wrapRight v c).auxCount → Set G) :
    (wrapRight v c).evalSet SX SY =
      commutatorSubset (v.evalSet SX (fun i ↦ SY (Fin.castAdd c.arity i)))
        (c.evalSet (fun k ↦ SY (Fin.natAdd v.auxCount k))) :=
  rfl

/-- `evalSet` on `comm vl vr`. -/
@[simp, grind =]
theorem evalSet_comm {tl tr : OuterCommutatorTree} (vl : ExtendedWord tl) (vr : ExtendedWord tr)
    (SX : Fin (OuterCommutatorTree.comm tl tr).arity → Set G)
    (SY : Fin (comm vl vr).auxCount → Set G) :
    (comm vl vr).evalSet SX SY =
      commutatorSubset
        (vl.evalSet (fun j ↦ SX (Fin.castAdd tr.arity j)) (fun j ↦ SY (Fin.castAdd vr.auxCount j)))
        (vr.evalSet (fun k ↦ SX (Fin.natAdd tl.arity k)) (fun k ↦ SY (Fin.natAdd vl.auxCount k))) :=
  rfl

/-- Membership characterization for `ExtendedWord.evalSet`. -/
theorem mem_evalSet_iff :
    ∀ {t : OuterCommutatorTree} (v : ExtendedWord t)
      (SX : Fin t.arity → Set G) (SY : Fin v.auxCount → Set G) (g : G),
      g ∈ v.evalSet SX SY ↔
        ∃ (x : Fin t.arity → G) (y : Fin v.auxCount → G),
          (∀ i, x i ∈ SX i) ∧ (∀ j, y j ∈ SY j) ∧ v.eval x y = g
  | _, .base t, SX, SY, g => by
    rw [evalSet_base, OuterCommutatorTree.mem_evalSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, Fin.elim0, hx, fun j ↦ Fin.elim0 j, rfl⟩
    · rintro ⟨x, _, hx, _, rfl⟩
      exact ⟨x, hx, rfl⟩
  | _, .wrapLeft c v, SX, SY, g => by
    rw [evalSet_wrapLeft]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [OuterCommutatorTree.mem_evalSet_iff] at ha
      obtain ⟨yc, hyc, rfl⟩ := ha
      obtain ⟨x, yv, hx, hyv, rfl⟩ :=
        (mem_evalSet_iff v SX (fun k ↦ SY (Fin.natAdd c.arity k)) b).mp hb
      let y : Fin (wrapLeft c v).auxCount → G := Fin.addCases yc yv
      refine ⟨x, y, hx, fun j ↦ ?_, ?_⟩
      · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
        · simpa [y] using hyc i
        · simpa [y] using hyv k
      · rw [eval_wrapLeft]
        congr 1
        · congr 1; ext i; simp [y]
        · congr 1; ext k; simp [y]
    · rintro ⟨x, y, hx, hy, rfl⟩
      refine ⟨_, (OuterCommutatorTree.mem_evalSet_iff c _ _).mpr
        ⟨_, fun i ↦ hy (Fin.castAdd v.auxCount i), rfl⟩,
        _, (mem_evalSet_iff v SX _ _).mpr
        ⟨x, fun k ↦ y (Fin.natAdd c.arity k), hx, fun k ↦ hy (Fin.natAdd c.arity k), rfl⟩, rfl⟩
  | _, .wrapRight v c, SX, SY, g => by
    rw [evalSet_wrapRight]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨x, yv, hx, hyv, rfl⟩ :=
        (mem_evalSet_iff v SX (fun i ↦ SY (Fin.castAdd c.arity i)) a).mp ha
      rw [OuterCommutatorTree.mem_evalSet_iff] at hb
      obtain ⟨yc, hyc, rfl⟩ := hb
      let y : Fin (wrapRight v c).auxCount → G := Fin.addCases yv yc
      refine ⟨x, y, hx, fun j ↦ ?_, ?_⟩
      · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
        · simpa [y] using hyv i
        · simpa [y] using hyc k
      · rw [eval_wrapRight]
        congr 1
        · congr 1; ext i; simp [y]
        · congr 1; ext k; simp [y]
    · rintro ⟨x, y, hx, hy, rfl⟩
      refine ⟨_, (mem_evalSet_iff v SX _ _).mpr
        ⟨x, fun i ↦ y (Fin.castAdd c.arity i), hx, fun i ↦ hy (Fin.castAdd c.arity i), rfl⟩,
        _, (OuterCommutatorTree.mem_evalSet_iff c _ _).mpr
        ⟨_, fun k ↦ hy (Fin.natAdd v.auxCount k), rfl⟩, rfl⟩
  | _, .comm (tl := tl) (tr := tr) vl vr, SX, SY, g => by
    rw [evalSet_comm]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨xl, yl, hxl, hyl, rfl⟩ := (mem_evalSet_iff vl _ _ a).mp ha
      obtain ⟨xr, yr, hxr, hyr, rfl⟩ := (mem_evalSet_iff vr _ _ b).mp hb
      let x : Fin (OuterCommutatorTree.comm tl tr).arity → G := Fin.addCases xl xr
      let y : Fin (comm vl vr).auxCount → G := Fin.addCases yl yr
      refine ⟨x, y, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
      · refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
        · simpa [x] using hxl j
        · simpa [x] using hxr k
      · refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) j
        · simpa [y] using hyl j
        · simpa [y] using hyr k
      · rw [eval_comm]
        congr 1
        · congr 1
          · ext j; simp [x]
          · ext j; simp [y]
        · congr 1
          · ext k; simp [x]
          · ext k; simp [y]
    · rintro ⟨x, y, hx, hy, rfl⟩
      refine ⟨_, (mem_evalSet_iff vl _ _ _).mpr
        ⟨fun j ↦ x (Fin.castAdd tr.arity j), fun j ↦ y (Fin.castAdd vr.auxCount j),
          fun j ↦ hx (Fin.castAdd tr.arity j), fun j ↦ hy (Fin.castAdd vr.auxCount j), rfl⟩,
        _, (mem_evalSet_iff vr _ _ _).mpr
        ⟨fun k ↦ x (Fin.natAdd tl.arity k), fun k ↦ y (Fin.natAdd vl.auxCount k),
          fun k ↦ hx (Fin.natAdd tl.arity k), fun k ↦ hy (Fin.natAdd vl.auxCount k), rfl⟩,
        rfl⟩

/-- Any assignment `x : Fin t.arity → G`, `y : Fin v.auxCount → G` taking values in `SX`, `SY`
evaluates into `v.evalSet SX SY`. -/
theorem eval_mem_evalSet {t : OuterCommutatorTree} (v : ExtendedWord t)
    {SX : Fin t.arity → Set G} {SY : Fin v.auxCount → Set G}
    {x : Fin t.arity → G} {y : Fin v.auxCount → G}
    (hx : ∀ i, x i ∈ SX i) (hy : ∀ j, y j ∈ SY j) :
    v.eval x y ∈ v.evalSet SX SY :=
  (mem_evalSet_iff v SX SY (v.eval x y)).mpr ⟨x, y, hx, hy, rfl⟩

/-- If every `SX i` and `SY j` is a normal subset of `G`, then `v.evalSet SX SY` is normal. -/
theorem isNormalSubset_evalSet :
    ∀ {t : OuterCommutatorTree} (v : ExtendedWord t)
      {SX : Fin t.arity → Set G} {SY : Fin v.auxCount → Set G},
      (∀ i, IsNormalSubset (SX i)) → (∀ j, IsNormalSubset (SY j)) →
      IsNormalSubset (v.evalSet SX SY)
  | _, .base t, _, _, hSX, _ => OuterCommutatorTree.isNormalSubset_evalSet t hSX
  | _, .wrapLeft c v, _, _, hSX, hSY =>
    (OuterCommutatorTree.isNormalSubset_evalSet c
      fun i ↦ hSY (Fin.castAdd v.auxCount i)).commutatorSubset
      (isNormalSubset_evalSet v hSX fun k ↦ hSY (Fin.natAdd c.arity k))
  | _, .wrapRight v c, _, _, hSX, hSY =>
    (isNormalSubset_evalSet v hSX fun i ↦ hSY (Fin.castAdd c.arity i)).commutatorSubset
      (OuterCommutatorTree.isNormalSubset_evalSet c fun k ↦ hSY (Fin.natAdd v.auxCount k))
  | _, .comm vl vr, _, _, hSX, hSY =>
    (isNormalSubset_evalSet vl (fun j ↦ hSX (Fin.castAdd _ j))
      (fun j ↦ hSY (Fin.castAdd vr.auxCount j))).commutatorSubset
      (isNormalSubset_evalSet vr (fun k ↦ hSX (Fin.natAdd _ k))
        (fun k ↦ hSY (Fin.natAdd vl.auxCount k)))

/-- Subgroup evaluation `v.evalSubgroup NX NY` on primary normal subgroups `NX` and auxiliary
normal subgroups `NY`. -/
@[expose] def evalSubgroup :
    {t : OuterCommutatorTree} → (v : ExtendedWord t) →
      (Fin t.arity → Subgroup G) → (Fin v.auxCount → Subgroup G) → Subgroup G
  | _, .base t, NX, _ => t.evalSubgroup NX
  | _, .wrapLeft c v, NX, NY =>
    ⁅c.evalSubgroup (fun i ↦ NY (Fin.castAdd v.auxCount i)),
      v.evalSubgroup NX (fun k ↦ NY (Fin.natAdd c.arity k))⁆
  | _, .wrapRight v c, NX, NY =>
    ⁅v.evalSubgroup NX (fun i ↦ NY (Fin.castAdd c.arity i)),
      c.evalSubgroup (fun k ↦ NY (Fin.natAdd v.auxCount k))⁆
  | _, .comm vl vr, NX, NY =>
    ⁅vl.evalSubgroup (fun j ↦ NX (Fin.castAdd _ j)) (fun j ↦ NY (Fin.castAdd vr.auxCount j)),
      vr.evalSubgroup (fun k ↦ NX (Fin.natAdd _ k)) (fun k ↦ NY (Fin.natAdd vl.auxCount k))⁆

/-- `evalSubgroup` on `base t`. -/
@[simp, grind =]
theorem evalSubgroup_base (t : OuterCommutatorTree) (NX : Fin t.arity → Subgroup G)
    (NY : Fin (base t).auxCount → Subgroup G) : (base t).evalSubgroup NX NY = t.evalSubgroup NX :=
  rfl

/-- `evalSubgroup` on `wrapLeft c v`. -/
@[simp, grind =]
theorem evalSubgroup_wrapLeft (c : OuterCommutatorTree) {t : OuterCommutatorTree}
    (v : ExtendedWord t) (NX : Fin t.arity → Subgroup G)
    (NY : Fin (wrapLeft c v).auxCount → Subgroup G) :
    (wrapLeft c v).evalSubgroup NX NY =
      ⁅c.evalSubgroup (fun i ↦ NY (Fin.castAdd v.auxCount i)),
        v.evalSubgroup NX (fun k ↦ NY (Fin.natAdd c.arity k))⁆ :=
  rfl

/-- `evalSubgroup` on `wrapRight v c`. -/
@[simp, grind =]
theorem evalSubgroup_wrapRight {t : OuterCommutatorTree} (v : ExtendedWord t)
    (c : OuterCommutatorTree) (NX : Fin t.arity → Subgroup G)
    (NY : Fin (wrapRight v c).auxCount → Subgroup G) :
    (wrapRight v c).evalSubgroup NX NY =
      ⁅v.evalSubgroup NX (fun i ↦ NY (Fin.castAdd c.arity i)),
        c.evalSubgroup (fun k ↦ NY (Fin.natAdd v.auxCount k))⁆ :=
  rfl

/-- `evalSubgroup` on `comm vl vr`. -/
@[simp, grind =]
theorem evalSubgroup_comm {tl tr : OuterCommutatorTree} (vl : ExtendedWord tl)
    (vr : ExtendedWord tr) (NX : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (NY : Fin (comm vl vr).auxCount → Subgroup G) :
    (comm vl vr).evalSubgroup NX NY =
      ⁅vl.evalSubgroup (fun j ↦ NX (Fin.castAdd tr.arity j))
          (fun j ↦ NY (Fin.castAdd vr.auxCount j)),
        vr.evalSubgroup (fun k ↦ NX (Fin.natAdd tl.arity k))
          (fun k ↦ NY (Fin.natAdd vl.auxCount k))⁆ :=
  rfl

/-- If every component of `NX` and `NY` is normal in `G`, then `v.evalSubgroup NX NY` is normal. -/
theorem evalSubgroup_normal :
    ∀ {t : OuterCommutatorTree} (v : ExtendedWord t)
      (NX : Fin t.arity → Subgroup G) (NY : Fin v.auxCount → Subgroup G),
      (∀ i, (NX i).Normal) → (∀ j, (NY j).Normal) → (v.evalSubgroup NX NY).Normal
  | _, .base t, NX, _, hNX, _ => OuterCommutatorTree.evalSubgroup_normal t NX hNX
  | _, .wrapLeft c v, NX, NY, hNX, hNY => by
    have _ := OuterCommutatorTree.evalSubgroup_normal c (fun i ↦ NY (Fin.castAdd v.auxCount i))
      fun i ↦ hNY (Fin.castAdd v.auxCount i)
    have _ := evalSubgroup_normal v NX (fun k ↦ NY (Fin.natAdd c.arity k)) hNX
      fun k ↦ hNY (Fin.natAdd c.arity k)
    rw [evalSubgroup_wrapLeft]
    infer_instance
  | _, .wrapRight v c, NX, NY, hNX, hNY => by
    have _ := evalSubgroup_normal v NX (fun i ↦ NY (Fin.castAdd c.arity i)) hNX
      fun i ↦ hNY (Fin.castAdd c.arity i)
    have _ := OuterCommutatorTree.evalSubgroup_normal c (fun k ↦ NY (Fin.natAdd v.auxCount k))
      fun k ↦ hNY (Fin.natAdd v.auxCount k)
    rw [evalSubgroup_wrapRight]
    infer_instance
  | _, .comm vl vr, NX, NY, hNX, hNY => by
    have _ := evalSubgroup_normal vl (fun j ↦ NX (Fin.castAdd _ j))
      (fun j ↦ NY (Fin.castAdd vr.auxCount j)) (fun j ↦ hNX (Fin.castAdd _ j))
      fun j ↦ hNY (Fin.castAdd vr.auxCount j)
    have _ := evalSubgroup_normal vr (fun k ↦ NX (Fin.natAdd _ k))
      (fun k ↦ NY (Fin.natAdd vl.auxCount k)) (fun k ↦ hNX (Fin.natAdd _ k))
      fun k ↦ hNY (Fin.natAdd vl.auxCount k)
    rw [evalSubgroup_comm]
    infer_instance

/-- When every `SX i` and `SY j` is a normal subset, evaluating `v` on the generated subgroups
coincides with `Subgroup.closure (v.evalSet SX SY)`. -/
theorem evalSubgroup_closure_eq_closure_evalSet :
    ∀ {t : OuterCommutatorTree} (v : ExtendedWord t)
      {SX : Fin t.arity → Set G} {SY : Fin v.auxCount → Set G},
      (∀ i, IsNormalSubset (SX i)) → (∀ j, IsNormalSubset (SY j)) →
      v.evalSubgroup (fun i ↦ Subgroup.closure (SX i)) (fun j ↦ Subgroup.closure (SY j)) =
        Subgroup.closure (v.evalSet SX SY)
  | _, .base t, SX, _, hSX, _ =>
    OuterCommutatorTree.evalSubgroup_closure_eq_closure_evalSet t hSX
  | _, .wrapLeft c v, SX, SY, hSX, hSY => by
    have hc := OuterCommutatorTree.evalSubgroup_closure_eq_closure_evalSet c
      (S := fun i ↦ SY (Fin.castAdd v.auxCount i)) fun i ↦ hSY (Fin.castAdd v.auxCount i)
    have hv := evalSubgroup_closure_eq_closure_evalSet v (SX := SX)
      (SY := fun k ↦ SY (Fin.natAdd c.arity k)) hSX fun k ↦ hSY (Fin.natAdd c.arity k)
    have hnc := OuterCommutatorTree.isNormalSubset_evalSet c fun i ↦ hSY (Fin.castAdd v.auxCount i)
    have hnv := isNormalSubset_evalSet v hSX fun k ↦ hSY (Fin.natAdd c.arity k)
    rw [evalSubgroup_wrapLeft, evalSet_wrapLeft,
      ← Subgroup.commutator_closure_eq_closure_commutatorSubset hnc hnv]
    exact congrArg₂ (fun A B : Subgroup G ↦ ⁅A, B⁆) hc hv
  | _, .wrapRight v c, SX, SY, hSX, hSY => by
    have hv := evalSubgroup_closure_eq_closure_evalSet v (SX := SX)
      (SY := fun i ↦ SY (Fin.castAdd c.arity i)) hSX fun i ↦ hSY (Fin.castAdd c.arity i)
    have hc := OuterCommutatorTree.evalSubgroup_closure_eq_closure_evalSet c
      (S := fun k ↦ SY (Fin.natAdd v.auxCount k)) fun k ↦ hSY (Fin.natAdd v.auxCount k)
    have hnv := isNormalSubset_evalSet v hSX fun i ↦ hSY (Fin.castAdd c.arity i)
    have hnc := OuterCommutatorTree.isNormalSubset_evalSet c fun k ↦ hSY (Fin.natAdd v.auxCount k)
    rw [evalSubgroup_wrapRight, evalSet_wrapRight,
      ← Subgroup.commutator_closure_eq_closure_commutatorSubset hnv hnc]
    exact congrArg₂ (fun A B : Subgroup G ↦ ⁅A, B⁆) hv hc
  | _, .comm (tl := tl) (tr := tr) vl vr, SX, SY, hSX, hSY => by
    have hl := evalSubgroup_closure_eq_closure_evalSet vl
      (SX := fun j ↦ SX (Fin.castAdd tr.arity j)) (SY := fun j ↦ SY (Fin.castAdd vr.auxCount j))
      (fun j ↦ hSX (Fin.castAdd tr.arity j)) (fun j ↦ hSY (Fin.castAdd vr.auxCount j))
    have hr := evalSubgroup_closure_eq_closure_evalSet vr
      (SX := fun k ↦ SX (Fin.natAdd tl.arity k)) (SY := fun k ↦ SY (Fin.natAdd vl.auxCount k))
      (fun k ↦ hSX (Fin.natAdd tl.arity k)) (fun k ↦ hSY (Fin.natAdd vl.auxCount k))
    have hnl := isNormalSubset_evalSet vl
      (SX := fun j ↦ SX (Fin.castAdd tr.arity j)) (SY := fun j ↦ SY (Fin.castAdd vr.auxCount j))
      (fun j ↦ hSX (Fin.castAdd tr.arity j)) (fun j ↦ hSY (Fin.castAdd vr.auxCount j))
    have hnr := isNormalSubset_evalSet vr
      (SX := fun k ↦ SX (Fin.natAdd tl.arity k)) (SY := fun k ↦ SY (Fin.natAdd vl.auxCount k))
      (fun k ↦ hSX (Fin.natAdd tl.arity k)) (fun k ↦ hSY (Fin.natAdd vl.auxCount k))
    rw [evalSubgroup_comm, evalSet_comm,
      ← Subgroup.commutator_closure_eq_closure_commutatorSubset hnl hnr]
    exact congrArg₂ (fun A B : Subgroup G ↦ ⁅A, B⁆) hl hr

/-- For normal subgroups `NX` and `NY`, `v.evalSubgroup NX NY` is generated by
`v.evalSet (fun i ↦ (NX i : Set G)) (fun j ↦ (NY j : Set G))`. -/
theorem evalSubgroup_eq_closure_evalSet {t : OuterCommutatorTree} (v : ExtendedWord t)
    (NX : Fin t.arity → Subgroup G) (NY : Fin v.auxCount → Subgroup G)
    (hNX : ∀ i, (NX i).Normal) (hNY : ∀ j, (NY j).Normal) :
    v.evalSubgroup NX NY =
      Subgroup.closure (v.evalSet (fun i ↦ (NX i : Set G)) (fun j ↦ (NY j : Set G))) := by
  have hSX : ∀ i, IsNormalSubset ((NX i : Set G)) := fun i ↦
    @isNormalSubset_of_normal G _ (NX i) (hNX i)
  have hSY : ∀ j, IsNormalSubset ((NY j : Set G)) := fun j ↦
    @isNormalSubset_of_normal G _ (NY j) (hNY j)
  simpa using evalSubgroup_closure_eq_closure_evalSet v hSX hSY

/-- `[Fe-Pi]` Lemma 3.2: if every `SX i` is a normal subset of `G` and
`TX i ⊆ Group.subsetPow (SX i) (m i)` for every `i : Fin t.arity`, then for any
`TY : Fin v.auxCount → Set G`,
`v.evalSet TX TY ⊆ Group.subsetPow (t.evalSet SX) ((∏ i, m i) * 2 ^ v.degree)`. -/
theorem evalSet_subset_subsetPow :
    ∀ {t : OuterCommutatorTree} (v : ExtendedWord t)
      {SX TX : Fin t.arity → Set G} (TY : Fin v.auxCount → Set G) {m : Fin t.arity → ℕ},
      (∀ i, IsNormalSubset (SX i)) →
      (∀ i, TX i ⊆ subsetPow (SX i) (m i)) →
      v.evalSet TX TY ⊆ subsetPow (t.evalSet SX) ((∏ i, m i) * 2 ^ v.degree)
  | _, .base t, SX, TX, _, m, hSX, hTX => by
    rw [evalSet_base, degree_base, pow_zero, mul_one]
    exact OuterCommutatorTree.evalSet_subsetPow_prod t hSX hTX
  | _, .wrapLeft c v, SX, TX, TY, m, hSX, hTX => by
    have ih := evalSet_subset_subsetPow v (TY ∘ Fin.natAdd c.arity) hSX hTX
    have hnorm := OuterCommutatorTree.isNormalSubset_evalSet _ hSX
    rintro _ ⟨a, _, b, hb, rfl⟩
    have hmem := hnorm.commutatorElement_mem_subsetPow_two_mul_right (ih hb) a
    have hexp : 2 * ((∏ i, m i) * 2 ^ v.degree) =
        (∏ i, m i) * 2 ^ (wrapLeft c v).degree := by
      rw [degree_wrapLeft, pow_succ]
      ring
    rwa [hexp] at hmem
  | _, .wrapRight v c, SX, TX, TY, m, hSX, hTX => by
    have ih := evalSet_subset_subsetPow v (TY ∘ Fin.castAdd c.arity) hSX hTX
    have hnorm := OuterCommutatorTree.isNormalSubset_evalSet _ hSX
    rintro _ ⟨a, ha, b, _, rfl⟩
    have hmem := hnorm.commutatorElement_mem_subsetPow_two_mul_left (ih ha) b
    have hexp : 2 * ((∏ i, m i) * 2 ^ v.degree) =
        (∏ i, m i) * 2 ^ (wrapRight v c).degree := by
      rw [degree_wrapRight, pow_succ]
      ring
    rwa [hexp] at hmem
  | _, .comm (tl := tl) (tr := tr) vl vr, SX, TX, TY, m, hSX, hTX => by
    have ihl := evalSet_subset_subsetPow vl (TY ∘ Fin.castAdd vr.auxCount)
      (fun j ↦ hSX (Fin.castAdd tr.arity j)) (fun j ↦ hTX (Fin.castAdd tr.arity j))
    have ihr := evalSet_subset_subsetPow vr (TY ∘ Fin.natAdd vl.auxCount)
      (fun k ↦ hSX (Fin.natAdd tl.arity k)) (fun k ↦ hTX (Fin.natAdd tl.arity k))
    have hl := OuterCommutatorTree.isNormalSubset_evalSet tl fun j ↦ hSX (Fin.castAdd tr.arity j)
    have hr := OuterCommutatorTree.isNormalSubset_evalSet tr fun k ↦ hSX (Fin.natAdd tl.arity k)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hmem := hl.commutatorElement_mem_commutatorSubset_subsetPow hr (ihl ha) (ihr hb)
    have hprod : (∏ i : Fin (OuterCommutatorTree.comm tl tr).arity, m i) =
        (∏ j : Fin tl.arity, m (Fin.castAdd tr.arity j)) *
          (∏ k : Fin tr.arity, m (Fin.natAdd tl.arity k)) := by
      let e : Fin (tl.arity + tr.arity) ≃ Fin (OuterCommutatorTree.comm tl tr).arity :=
        finCongr (OuterCommutatorTree.arity_comm tl tr).symm
      rw [← Equiv.prod_comp e m, Fin.prod_univ_add]
      rfl
    have hexp :
        ((∏ j : Fin tl.arity, m (Fin.castAdd tr.arity j)) * 2 ^ vl.degree) *
            ((∏ k : Fin tr.arity, m (Fin.natAdd tl.arity k)) * 2 ^ vr.degree) =
          (∏ i : Fin (OuterCommutatorTree.comm tl tr).arity, m i) *
            2 ^ (comm vl vr).degree := by
      rw [hprod, degree_comm, pow_add]
      ring
    rw [OuterCommutatorTree.evalSet_comm, ← hexp]
    exact hmem

/-- Constant-exponent specialization of `ExtendedWord.evalSet_subset_subsetPow`:
if every `SX i` is normal and `TX i ⊆ Group.subsetPow (SX i) M`, then
`v.evalSet TX TY ⊆ Group.subsetPow (t.evalSet SX) (M ^ t.arity * 2 ^ v.degree)`. -/
theorem evalSet_subset_subsetPow_const {t : OuterCommutatorTree} (v : ExtendedWord t)
    {SX TX : Fin t.arity → Set G} (TY : Fin v.auxCount → Set G) {M : ℕ}
    (hSX : ∀ i, IsNormalSubset (SX i)) (hTX : ∀ i, TX i ⊆ subsetPow (SX i) M) :
    v.evalSet TX TY ⊆ subsetPow (t.evalSet SX) (M ^ t.arity * 2 ^ v.degree) := by
  have h := evalSet_subset_subsetPow v TY (m := fun _ ↦ M) hSX hTX
  simpa only [Finset.prod_const, Finset.card_fin] using h

end Eval

section FreeGroupWord

/-- Embeds an extended word `v : ExtendedWord t` as a free-group word over
`Fin t.arity ⊕ Fin v.auxCount`. -/
@[expose] def toFreeGroup :
    {t : OuterCommutatorTree} → (v : ExtendedWord t) → FreeGroup (Fin t.arity ⊕ Fin v.auxCount)
  | _, .base t => FreeGroup.lift (FreeGroup.of ∘ Sum.inl) t.toFreeGroup
  | t, .wrapLeft c v =>
    let fl : Fin c.arity → Fin t.arity ⊕ Fin (c.arity + v.auxCount) :=
      Sum.inr ∘ Fin.castAdd v.auxCount
    let fr : Fin t.arity ⊕ Fin v.auxCount → Fin t.arity ⊕ Fin (c.arity + v.auxCount) :=
      Sum.map id (Fin.natAdd c.arity)
    (⁅FreeGroup.lift (FreeGroup.of ∘ fl) c.toFreeGroup,
      FreeGroup.lift (FreeGroup.of ∘ fr) v.toFreeGroup⁆ :
      FreeGroup (Fin t.arity ⊕ Fin (c.arity + v.auxCount)))
  | t, .wrapRight v c =>
    let fl : Fin t.arity ⊕ Fin v.auxCount → Fin t.arity ⊕ Fin (v.auxCount + c.arity) :=
      Sum.map id (Fin.castAdd c.arity)
    let fr : Fin c.arity → Fin t.arity ⊕ Fin (v.auxCount + c.arity) :=
      Sum.inr ∘ Fin.natAdd v.auxCount
    (⁅FreeGroup.lift (FreeGroup.of ∘ fl) v.toFreeGroup,
      FreeGroup.lift (FreeGroup.of ∘ fr) c.toFreeGroup⁆ :
      FreeGroup (Fin t.arity ⊕ Fin (v.auxCount + c.arity)))
  | _, .comm (tl := tl) (tr := tr) vl vr =>
    let fl : Fin tl.arity ⊕ Fin vl.auxCount →
        Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount) :=
      Sum.map (Fin.castAdd tr.arity) (Fin.castAdd vr.auxCount)
    let fr : Fin tr.arity ⊕ Fin vr.auxCount →
        Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount) :=
      Sum.map (Fin.natAdd tl.arity) (Fin.natAdd vl.auxCount)
    (⁅FreeGroup.lift (FreeGroup.of ∘ fl) vl.toFreeGroup,
      FreeGroup.lift (FreeGroup.of ∘ fr) vr.toFreeGroup⁆ :
      FreeGroup (Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount)))

/-- Evaluation of `v.toFreeGroup` at `Sum.elim x y` equals `v.eval x y`. -/
theorem evalWord_toFreeGroup {G : Type*} [Group G] :
    ∀ {t : OuterCommutatorTree} (v : ExtendedWord t)
      (x : Fin t.arity → G) (y : Fin v.auxCount → G),
      FreeGroup.evalWord v.toFreeGroup (Sum.elim x y) = v.eval x y
  | _, .base t, x, y => by
    let y' : Fin 0 → G := y
    change FreeGroup.evalWord (FreeGroup.lift (FreeGroup.of ∘ Sum.inl) t.toFreeGroup)
      (Sum.elim x y') = _
    rw [FreeGroup.evalWord_lift_of_comp, eval_base]
    rfl
  | t, .wrapLeft c v, x, y => by
    let y' : Fin (c.arity + v.auxCount) → G := y
    let fl : Fin c.arity → Fin t.arity ⊕ Fin (c.arity + v.auxCount) :=
      Sum.inr ∘ Fin.castAdd v.auxCount
    let fr : Fin t.arity ⊕ Fin v.auxCount → Fin t.arity ⊕ Fin (c.arity + v.auxCount) :=
      Sum.map id (Fin.natAdd c.arity)
    change FreeGroup.evalWord
      (⁅FreeGroup.lift (FreeGroup.of ∘ fl) c.toFreeGroup,
        FreeGroup.lift (FreeGroup.of ∘ fr) v.toFreeGroup⁆ :
        FreeGroup (Fin t.arity ⊕ Fin (c.arity + v.auxCount)))
      (Sum.elim x y') = _
    rw [FreeGroup.evalWord_commutatorElement, FreeGroup.evalWord_lift_of_comp,
      FreeGroup.evalWord_lift_of_comp]
    have hcomp : Sum.elim x y' ∘ fr = Sum.elim x (fun k ↦ y' (Fin.natAdd c.arity k)) := by
      ext s
      cases s <;> rfl
    rw [hcomp, evalWord_toFreeGroup v x (fun k ↦ y' (Fin.natAdd c.arity k)), eval_wrapLeft]
    rfl
  | t, .wrapRight v c, x, y => by
    let y' : Fin (v.auxCount + c.arity) → G := y
    let fl : Fin t.arity ⊕ Fin v.auxCount → Fin t.arity ⊕ Fin (v.auxCount + c.arity) :=
      Sum.map id (Fin.castAdd c.arity)
    let fr : Fin c.arity → Fin t.arity ⊕ Fin (v.auxCount + c.arity) :=
      Sum.inr ∘ Fin.natAdd v.auxCount
    change FreeGroup.evalWord
      (⁅FreeGroup.lift (FreeGroup.of ∘ fl) v.toFreeGroup,
        FreeGroup.lift (FreeGroup.of ∘ fr) c.toFreeGroup⁆ :
        FreeGroup (Fin t.arity ⊕ Fin (v.auxCount + c.arity)))
      (Sum.elim x y') = _
    rw [FreeGroup.evalWord_commutatorElement, FreeGroup.evalWord_lift_of_comp,
      FreeGroup.evalWord_lift_of_comp]
    have hcomp : Sum.elim x y' ∘ fl = Sum.elim x (fun i ↦ y' (Fin.castAdd c.arity i)) := by
      ext s
      cases s <;> rfl
    rw [hcomp, evalWord_toFreeGroup v x (fun i ↦ y' (Fin.castAdd c.arity i)), eval_wrapRight]
    rfl
  | _, .comm (tl := tl) (tr := tr) vl vr, x, y => by
    let x' : Fin (tl.arity + tr.arity) → G := x
    let y' : Fin (vl.auxCount + vr.auxCount) → G := y
    let fl : Fin tl.arity ⊕ Fin vl.auxCount →
        Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount) :=
      Sum.map (Fin.castAdd tr.arity) (Fin.castAdd vr.auxCount)
    let fr : Fin tr.arity ⊕ Fin vr.auxCount →
        Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount) :=
      Sum.map (Fin.natAdd tl.arity) (Fin.natAdd vl.auxCount)
    change FreeGroup.evalWord
      (⁅FreeGroup.lift (FreeGroup.of ∘ fl) vl.toFreeGroup,
        FreeGroup.lift (FreeGroup.of ∘ fr) vr.toFreeGroup⁆ :
        FreeGroup (Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount)))
      (Sum.elim x' y') = _
    rw [FreeGroup.evalWord_commutatorElement, FreeGroup.evalWord_lift_of_comp,
      FreeGroup.evalWord_lift_of_comp]
    have hcl : Sum.elim x' y' ∘ fl =
        Sum.elim (fun j ↦ x' (Fin.castAdd tr.arity j))
          (fun j ↦ y' (Fin.castAdd vr.auxCount j)) := by
      ext s
      cases s <;> rfl
    have hcr : Sum.elim x' y' ∘ fr =
        Sum.elim (fun k ↦ x' (Fin.natAdd tl.arity k))
          (fun k ↦ y' (Fin.natAdd vl.auxCount k)) := by
      ext s
      cases s <;> rfl
    rw [hcl, hcr, evalWord_toFreeGroup vl, evalWord_toFreeGroup vr, eval_comm]

private theorem isOuterCommutatorOn_lift_of_inj {α β : Type*} {f : α → β}
    (hf : Function.Injective f) :
    ∀ {A : Set α} {w : FreeGroup α}, FreeGroup.IsOuterCommutatorOn A w →
      FreeGroup.IsOuterCommutatorOn (f '' A) (FreeGroup.lift (FreeGroup.of ∘ f) w)
  | _, _, .of a => by
    rw [Set.image_singleton, FreeGroup.lift_apply_of]
    exact FreeGroup.IsOuterCommutatorOn.of (f a)
  | _, _, .comm hAB hu hv => by
    rw [Set.image_union, map_commutatorElement]
    exact FreeGroup.IsOuterCommutatorOn.comm (Set.disjoint_image_iff hf |>.mpr hAB)
      (isOuterCommutatorOn_lift_of_inj hf hu)
      (isOuterCommutatorOn_lift_of_inj hf hv)

/-- Every `ExtendedWord.toFreeGroup` is an outer commutator word on `Set.univ`. -/
theorem isOuterCommutatorOn_toFreeGroup :
    ∀ {t : OuterCommutatorTree} (v : ExtendedWord t),
      FreeGroup.IsOuterCommutatorOn Set.univ v.toFreeGroup
  | _, .base t => by
    have h : FreeGroup.IsOuterCommutatorOn
        (Set.range (Sum.inl : Fin t.arity → Fin t.arity ⊕ Fin 0))
        (FreeGroup.lift (FreeGroup.of ∘ Sum.inl) t.toFreeGroup) := by
      simpa only [Set.image_univ] using
        isOuterCommutatorOn_lift_of_inj Sum.inl_injective
          (FreeGroup.isOuterCommutatorOn_toFreeGroup t)
    have huniv : Set.range (Sum.inl : Fin t.arity → Fin t.arity ⊕ Fin 0) = Set.univ := by
      ext s
      rcases s with i | j
      · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i, rfl⟩⟩
      · exact Fin.elim0 j
    change FreeGroup.IsOuterCommutatorOn Set.univ
      (FreeGroup.lift (FreeGroup.of ∘ Sum.inl) t.toFreeGroup : FreeGroup (Fin t.arity ⊕ Fin 0))
    rw [← huniv]
    exact h
  | t, .wrapLeft c v => by
    let fl : Fin c.arity → Fin t.arity ⊕ Fin (c.arity + v.auxCount) :=
      Sum.inr ∘ Fin.castAdd v.auxCount
    let fr : Fin t.arity ⊕ Fin v.auxCount → Fin t.arity ⊕ Fin (c.arity + v.auxCount) :=
      Sum.map id (Fin.natAdd c.arity)
    have hfl : Function.Injective fl :=
      Sum.inr_injective.comp (Fin.castAdd_injective _ _)
    have hfr : Function.Injective fr :=
      Function.Injective.sumMap Function.injective_id (Fin.natAdd_injective _ _)
    have hdisj : Disjoint (fl '' Set.univ) (fr '' Set.univ) := by
      rw [Set.disjoint_left]
      rintro x ⟨i, _, rfl⟩ ⟨s, _, hs⟩
      rcases s with k | j
      · dsimp only [fl, fr, Sum.map_inl, Function.comp_apply] at hs
        cases hs
      · dsimp only [fl, fr, Sum.map_inr, Function.comp_apply] at hs
        have hv := congrArg Fin.val (Sum.inr.inj hs)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
    have huniv : fl '' Set.univ ∪ fr '' Set.univ = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_image, Set.mem_univ, true_and, iff_true]
      rcases s with i | j
      · exact Or.inr ⟨Sum.inl i, rfl⟩
      · exact Fin.addCases (fun i ↦ Or.inl ⟨i, rfl⟩) (fun k ↦ Or.inr ⟨Sum.inr k, rfl⟩) j
    have hl := isOuterCommutatorOn_lift_of_inj hfl (FreeGroup.isOuterCommutatorOn_toFreeGroup c)
    have hr := isOuterCommutatorOn_lift_of_inj hfr (isOuterCommutatorOn_toFreeGroup v)
    change FreeGroup.IsOuterCommutatorOn Set.univ
      (⁅FreeGroup.lift (FreeGroup.of ∘ fl) c.toFreeGroup,
        FreeGroup.lift (FreeGroup.of ∘ fr) v.toFreeGroup⁆ :
        FreeGroup (Fin t.arity ⊕ Fin (c.arity + v.auxCount)))
    rw [← huniv]
    exact FreeGroup.IsOuterCommutatorOn.comm hdisj hl hr
  | t, .wrapRight v c => by
    let fl : Fin t.arity ⊕ Fin v.auxCount → Fin t.arity ⊕ Fin (v.auxCount + c.arity) :=
      Sum.map id (Fin.castAdd c.arity)
    let fr : Fin c.arity → Fin t.arity ⊕ Fin (v.auxCount + c.arity) :=
      Sum.inr ∘ Fin.natAdd v.auxCount
    have hfl : Function.Injective fl :=
      Function.Injective.sumMap Function.injective_id (Fin.castAdd_injective _ _)
    have hfr : Function.Injective fr :=
      Sum.inr_injective.comp (Fin.natAdd_injective _ _)
    have hdisj : Disjoint (fl '' Set.univ) (fr '' Set.univ) := by
      rw [Set.disjoint_left]
      rintro x ⟨s, _, rfl⟩ ⟨i, _, hi⟩
      rcases s with k | j
      · dsimp only [fl, fr, Sum.map_inl, Function.comp_apply] at hi
        cases hi
      · dsimp only [fl, fr, Sum.map_inr, Function.comp_apply] at hi
        have hv := congrArg Fin.val (Sum.inr.inj hi)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
    have huniv : fl '' Set.univ ∪ fr '' Set.univ = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_image, Set.mem_univ, true_and, iff_true]
      rcases s with i | j
      · exact Or.inl ⟨Sum.inl i, rfl⟩
      · exact Fin.addCases (fun i ↦ Or.inl ⟨Sum.inr i, rfl⟩) (fun k ↦ Or.inr ⟨k, rfl⟩) j
    have hl := isOuterCommutatorOn_lift_of_inj hfl (isOuterCommutatorOn_toFreeGroup v)
    have hr := isOuterCommutatorOn_lift_of_inj hfr (FreeGroup.isOuterCommutatorOn_toFreeGroup c)
    change FreeGroup.IsOuterCommutatorOn Set.univ
      (⁅FreeGroup.lift (FreeGroup.of ∘ fl) v.toFreeGroup,
        FreeGroup.lift (FreeGroup.of ∘ fr) c.toFreeGroup⁆ :
        FreeGroup (Fin t.arity ⊕ Fin (v.auxCount + c.arity)))
    rw [← huniv]
    exact FreeGroup.IsOuterCommutatorOn.comm hdisj hl hr
  | _, .comm (tl := tl) (tr := tr) vl vr => by
    let fl : Fin tl.arity ⊕ Fin vl.auxCount →
        Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount) :=
      Sum.map (Fin.castAdd tr.arity) (Fin.castAdd vr.auxCount)
    let fr : Fin tr.arity ⊕ Fin vr.auxCount →
        Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount) :=
      Sum.map (Fin.natAdd tl.arity) (Fin.natAdd vl.auxCount)
    have hfl : Function.Injective fl :=
      Function.Injective.sumMap (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _)
    have hfr : Function.Injective fr :=
      Function.Injective.sumMap (Fin.natAdd_injective _ _) (Fin.natAdd_injective _ _)
    have hdisj : Disjoint (fl '' Set.univ) (fr '' Set.univ) := by
      rw [Set.disjoint_left]
      rintro x ⟨s, _, rfl⟩ ⟨t, _, ht⟩
      rcases s with i | j <;> rcases t with k | l
      · dsimp only [fl, fr, Sum.map_inl] at ht
        have hv := congrArg Fin.val (Sum.inl.inj ht)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      · dsimp only [fl, fr, Sum.map_inl, Sum.map_inr] at ht
        cases ht
      · dsimp only [fl, fr, Sum.map_inl, Sum.map_inr] at ht
        cases ht
      · dsimp only [fl, fr, Sum.map_inr] at ht
        have hv := congrArg Fin.val (Sum.inr.inj ht)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
    have huniv : fl '' Set.univ ∪ fr '' Set.univ = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_image, Set.mem_univ, true_and, iff_true]
      rcases s with i | j
      · exact Fin.addCases (fun a ↦ Or.inl ⟨Sum.inl a, rfl⟩)
          (fun b ↦ Or.inr ⟨Sum.inl b, rfl⟩) i
      · exact Fin.addCases (fun a ↦ Or.inl ⟨Sum.inr a, rfl⟩)
          (fun b ↦ Or.inr ⟨Sum.inr b, rfl⟩) j
    have hl := isOuterCommutatorOn_lift_of_inj hfl (isOuterCommutatorOn_toFreeGroup vl)
    have hr := isOuterCommutatorOn_lift_of_inj hfr (isOuterCommutatorOn_toFreeGroup vr)
    change FreeGroup.IsOuterCommutatorOn Set.univ
      (⁅FreeGroup.lift (FreeGroup.of ∘ fl) vl.toFreeGroup,
        FreeGroup.lift (FreeGroup.of ∘ fr) vr.toFreeGroup⁆ :
        FreeGroup (Fin (tl.arity + tr.arity) ⊕ Fin (vl.auxCount + vr.auxCount)))
    rw [← huniv]
    exact FreeGroup.IsOuterCommutatorOn.comm hdisj hl hr

/-- `v.evalSet SX SY` coincides with `Group.wordSubsetValues v.toFreeGroup (Sum.elim SX SY)`. -/
theorem evalSet_eq_wordSubsetValues {G : Type*} [Group G] {t : OuterCommutatorTree}
    (v : ExtendedWord t) (SX : Fin t.arity → Set G) (SY : Fin v.auxCount → Set G) :
    v.evalSet SX SY = wordSubsetValues v.toFreeGroup (Sum.elim SX SY) := by
  ext g
  rw [mem_evalSet_iff, mem_wordSubsetValues_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨Sum.elim x y, fun s ↦ ?_, evalWord_toFreeGroup v x y⟩
    cases s with
    | inl i => exact hx i
    | inr j => exact hy j
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inl, z ∘ Sum.inr, fun i ↦ hz (.inl i), fun j ↦ hz (.inr j), ?_⟩
    have hz_eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
      ext s
      cases s <;> rfl
    rw [← evalWord_toFreeGroup v (z ∘ Sum.inl) (z ∘ Sum.inr), hz_eq]

end FreeGroupWord

/-! ### 2. Concrete `[Nontrivial]` Extended-Word Witness -/

/-- `[Nontrivial]` witness on `Equiv.Perm (Fin 4)` for `ExtendedWord`: wrapping `solvableTree 1`
once via `wrapLeft` gives an extended word of degree `1` and auxiliary count `1` whose `evalSet`
absorbs into `subsetPow` at `2 ^ 1 = 2`, while evaluating non-trivially on transpositions. -/
theorem extendedWord_solvable_witness :
    let t := OuterCommutatorTree.solvableTree 1
    let v : ExtendedWord t := ExtendedWord.wrapLeft .leaf (ExtendedWord.base t)
    let G := Equiv.Perm (Fin 4)
    let S : Set G := conjugatesOf (Equiv.swap 0 1)
    Nontrivial G ∧
      v.degree = 1 ∧
      v.auxCount = 1 ∧
      FreeGroup.IsOuterCommutatorOn Set.univ v.toFreeGroup ∧
      v.eval ![Equiv.swap 0 1, Equiv.swap 1 2] ![Equiv.swap 2 3] ∈
        v.evalSet (fun _ ↦ S) (fun _ ↦ S) ∧
      v.evalSet (fun _ ↦ S) (fun _ ↦ S) ⊆
        subsetPow (t.evalSet (fun _ ↦ S)) (1 ^ t.arity * 2 ^ 1) := by
  intro t v G S
  have hS : IsNormalSubset S := isNormalSubset_conjugatesOf _
  have h01 : Equiv.swap (0 : Fin 4) 1 ∈ S := mem_conjugatesOf_self
  have h12 : Equiv.swap (1 : Fin 4) 2 ∈ S := isConj_iff.mpr ⟨Equiv.swap 0 2, by decide⟩
  have h23 : Equiv.swap (2 : Fin 4) 3 ∈ S :=
    isConj_iff.mpr ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩
  have hmem : v.eval ![Equiv.swap 0 1, Equiv.swap 1 2] ![Equiv.swap 2 3] ∈
      v.evalSet (fun _ ↦ S) (fun _ ↦ S) := by
    refine eval_mem_evalSet v (fun i ↦ ?_) (fun j ↦ ?_)
    · fin_cases i
      · exact h01
      · exact h12
    · fin_cases j
      exact h23
  refine ⟨inferInstance, rfl, rfl, isOuterCommutatorOn_toFreeGroup v, hmem, ?_⟩
  exact evalSet_subset_subsetPow_const v (fun _ ↦ S) (fun _ ↦ hS)
    fun _ ↦ subset_subsetPow_one S

end ExtendedWord

/-! ### 3. Outer Commutator Terms -/

/-- An outer commutator tree together with a variable-selection map into `Fin r`, representing
an outer commutator word evaluated on components of an `r`-tuple of subgroups or subsets. -/
structure OuterCommutatorTerm (r : ℕ) where
  /-- Underlying outer commutator tree. -/
  tree : OuterCommutatorTree
  /-- Variable-selection map assigning each leaf of `tree` to an ambient index in `Fin r`. -/
  vars : Fin tree.arity → Fin r

namespace OuterCommutatorTerm

section Eval

variable {r : ℕ} {G : Type*} [Group G]

/-- Subset evaluation `w.evalSet S` of an `OuterCommutatorTerm r` on `S : Fin r → Set G`. -/
@[expose] def evalSet (w : OuterCommutatorTerm r) (S : Fin r → Set G) : Set G :=
  w.tree.evalSet (S ∘ w.vars)

/-- Definitional unfolding of `OuterCommutatorTerm.evalSet`. -/
theorem evalSet_def (w : OuterCommutatorTerm r) (S : Fin r → Set G) :
    w.evalSet S = w.tree.evalSet (S ∘ w.vars) :=
  rfl

/-- Subgroup evaluation `w.evalSubgroup N` of an `OuterCommutatorTerm r` on
`N : Fin r → Subgroup G`. -/
@[expose] def evalSubgroup (w : OuterCommutatorTerm r) (N : Fin r → Subgroup G) : Subgroup G :=
  w.tree.evalSubgroup (N ∘ w.vars)

/-- Definitional unfolding of `OuterCommutatorTerm.evalSubgroup`. -/
theorem evalSubgroup_def (w : OuterCommutatorTerm r) (N : Fin r → Subgroup G) :
    w.evalSubgroup N = w.tree.evalSubgroup (N ∘ w.vars) :=
  rfl

/-- If every `S i` is a normal subset of `G`, then `w.evalSet S` is normal. -/
theorem isNormalSubset_evalSet (w : OuterCommutatorTerm r) {S : Fin r → Set G}
    (hS : ∀ i, IsNormalSubset (S i)) : IsNormalSubset (w.evalSet S) :=
  OuterCommutatorTree.isNormalSubset_evalSet w.tree fun j ↦ hS (w.vars j)

/-- If every `N i` is normal in `G`, then `w.evalSubgroup N` is normal. -/
theorem evalSubgroup_normal (w : OuterCommutatorTerm r) (N : Fin r → Subgroup G)
    (hN : ∀ i, (N i).Normal) : (w.evalSubgroup N).Normal :=
  OuterCommutatorTree.evalSubgroup_normal w.tree (N ∘ w.vars) fun j ↦ hN (w.vars j)

/-- When every `S i` is normal, `w.evalSubgroup (fun i ↦ Subgroup.closure (S i))` coincides with
`Subgroup.closure (w.evalSet S)`. -/
theorem evalSubgroup_closure_eq_closure_evalSet (w : OuterCommutatorTerm r) {S : Fin r → Set G}
    (hS : ∀ i, IsNormalSubset (S i)) :
    w.evalSubgroup (fun i ↦ Subgroup.closure (S i)) = Subgroup.closure (w.evalSet S) :=
  OuterCommutatorTree.evalSubgroup_closure_eq_closure_evalSet w.tree fun j ↦ hS (w.vars j)

/-- If `a ∈ Set.range w.vars`, then `w.evalSubgroup N ≤ N a` whenever all `N i` are normal. -/
theorem evalSubgroup_le_of_mem_range (w : OuterCommutatorTerm r) (N : Fin r → Subgroup G)
    (hN : ∀ i, (N i).Normal) {a : Fin r} (ha : a ∈ Set.range w.vars) :
    w.evalSubgroup N ≤ N a := by
  obtain ⟨j, rfl⟩ := ha
  exact OuterCommutatorTree.evalSubgroup_le_component w.tree (N ∘ w.vars)
    (fun k ↦ hN (w.vars k)) j

/-- For any index `j : Fin w.tree.arity`, `w.evalSubgroup N ≤ N (w.vars j)` whenever all
`N i` are normal. -/
theorem evalSubgroup_le_component (w : OuterCommutatorTerm r) (N : Fin r → Subgroup G)
    (hN : ∀ i, (N i).Normal) (j : Fin w.tree.arity) :
    w.evalSubgroup N ≤ N (w.vars j) :=
  OuterCommutatorTree.evalSubgroup_le_component w.tree (N ∘ w.vars) (fun k ↦ hN (w.vars k)) j

/-- For normal subsets `S : Fin r → Set G` and any `j : Fin w.tree.arity`,
`w.evalSet S ⊆ Group.subsetPow (S (w.vars j)) (2 ^ w.tree.height)`. -/
theorem evalSet_subset_subsetPow (w : OuterCommutatorTerm r) {S : Fin r → Set G}
    (hS : ∀ i, IsNormalSubset (S i)) (j : Fin w.tree.arity) :
    w.evalSet S ⊆ subsetPow (S (w.vars j)) (2 ^ w.tree.height) :=
  OuterCommutatorTree.evalSet_subset_subsetPow w.tree (fun k ↦ hS (w.vars k)) j

/-- If `a ∈ Set.range w.vars` and every `S i` is normal, then
`w.evalSet S ⊆ Group.subsetPow (S a) (2 ^ w.tree.height)`. -/
theorem evalSet_subset_subsetPow_of_mem_range (w : OuterCommutatorTerm r) {S : Fin r → Set G}
    (hS : ∀ i, IsNormalSubset (S i)) {a : Fin r} (ha : a ∈ Set.range w.vars) :
    w.evalSet S ⊆ subsetPow (S a) (2 ^ w.tree.height) := by
  obtain ⟨j, rfl⟩ := ha
  exact evalSet_subset_subsetPow w hS j

end Eval

end OuterCommutatorTerm

end Group

end
