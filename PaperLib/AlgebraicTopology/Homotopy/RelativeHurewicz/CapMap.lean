module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Pair.Class
public import TauCeti.AlgebraicTopology.Singular.Cubical.Basic
public import TauCeti.Topology.Homotopy.Cube.Basic
public import TauCeti.Topology.Homotopy.Cube.Concatenation

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Cube-Pair Cap and Reflection Maps for Relative Hurewicz Face Relations

To prove the alternating cubical face relation for relative homotopy classes
`TauCeti.RelHomotopyGroup.pairClass` on a simply connected subspace `B ⊆ Y`, this module introduces
the cubical cap map `capMapI` and coordinate reflection `reflectMapI` on `Fin (m + 1) → I` together
with the relative cube-class assignment `relCubeClass` and codimension-`2` boundary predicate
`FacesBoundaryIn`.

1. **Product-cube conversion and relative cube classes**: `toProdCube` splits off coordinate `0` of
   a singular `(m + 1)`-cube via `cubeSplitHomeomorph`, and `relCubeClass` records the resulting
   class in `RelHomotopyGroup (Fin m) ⟨TopPair.ofSubset B, b⟩` (defaulting to `default` off
   boundary-in-`B` cubes, and vanishing on cubes in `B` or degenerate cubes);
2. **Cap and reflection endomorphisms**: `capMapI k` pushes the `(k + 1)`-st `1`-face into `B` by
   gluing it onto the `k`-th `0`-face, while `reflectMapI i` reverses coordinate `i` via `σ`;
3. **Face-composition formulas**: all faces of `c ∘ capMapI k.succ` and `c ∘ reflectMapI i` express
   explicitly via `cubeTransAt` and `cubeSymmAt` (up to right-hand caps with range in `B`), and
   both `capMapI` and `reflectMapI` preserve `FacesBoundaryIn B`.

## Main declarations

- `TauCeti.RelHomotopyGroup.toProdCube`, `TauCeti.RelHomotopyGroup.toProdCube_apply`,
  `TauCeti.RelHomotopyGroup.mapsTo_toProdCube`: splitting singular `(m + 1)`-cubes into
  `I × I^m` maps of pairs.
- `TauCeti.RelHomotopyGroup.relCubeClass`, `TauCeti.RelHomotopyGroup.relCubeClass_of_mapsTo`,
  `TauCeti.RelHomotopyGroup.relCubeClass_of_range_subset`,
  `TauCeti.RelHomotopyGroup.relCubeClass_of_isDegenerate`: relative homotopy class of a singular
  cube and vanishing on `B`-valued and degenerate cubes.
- `TauCeti.RelHomotopyGroup.FacesBoundaryIn`, `TauCeti.RelHomotopyGroup.FacesBoundaryIn.apply_mem`,
  `TauCeti.RelHomotopyGroup.FacesBoundaryIn.comp_capMapI`,
  `TauCeti.RelHomotopyGroup.FacesBoundaryIn.comp_reflectMapI`: codimension-`2` boundary condition
  and stability under capping and reflection.
- `TauCeti.RelHomotopyGroup.capMapI`, `TauCeti.RelHomotopyGroup.capMapI_apply`,
  `TauCeti.RelHomotopyGroup.capMapI_apply_of_ne`, `TauCeti.RelHomotopyGroup.reflectMapI`,
  `TauCeti.RelHomotopyGroup.reflectMapI_apply`, `TauCeti.RelHomotopyGroup.reflectMapI_apply_of_ne`:
  cubical cap and reflection self-maps of `I^{m+1}`.
- `TauCeti.RelHomotopyGroup.face_succ_zero_comp_capMapI`,
  `TauCeti.RelHomotopyGroup.range_face_succ_one_comp_capMapI_subset`,
  `TauCeti.RelHomotopyGroup.toProdCube_face_castSucc_zero_comp_capMapI`,
  `TauCeti.RelHomotopyGroup.toProdCube_face_castSucc_one_comp_capMapI`,
  `TauCeti.RelHomotopyGroup.toProdCube_face_of_ne_comp_capMapI`,
  `TauCeti.RelHomotopyGroup.face_comp_reflectMapI_self`,
  `TauCeti.RelHomotopyGroup.toProdCube_face_comp_reflectMapI_of_ne`: face-composition identities
  for `capMapI` and `reflectMapI`.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology TauCeti
open scoped unitInterval Topology.Homotopy

namespace TauCeti.RelHomotopyGroup

/-- Views an `(m + 1)`-dimensional singular cube `c : I^{m+1} → Y` as a continuous map on
`I × I^m` by splitting off the `0`-th coordinate via `(cubeSplitHomeomorph m).symm`. -/
@[expose] def toProdCube {Y : Type*} [TopologicalSpace Y] {m : ℕ} (c : SingularCube Y (m + 1)) :
    C(I × (I^(Fin m)), Y) :=
  c.comp (cubeSplitHomeomorph m).symm.toContinuousMap

/-- Pointwise evaluation of `toProdCube` on `(s, t) : I × I^m`. -/
@[simp]
theorem toProdCube_apply {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (c : SingularCube Y (m + 1)) (s : I) (t : I^(Fin m)) :
    toProdCube c (s, t) = c (Fin.cons s t) := by simp [toProdCube]

/-- If `c` maps `Cube.boundary (Fin (m + 1))` into `B`, then `toProdCube c` maps
`Cube.prodBoundary (Fin m)` into `B`. -/
theorem mapsTo_toProdCube {Y : Type*} [TopologicalSpace Y] {B : Set Y} {m : ℕ}
    {c : SingularCube Y (m + 1)} (hc : MapsTo c (Cube.boundary (Fin (m + 1))) B) :
    MapsTo (toProdCube c) (Cube.prodBoundary (Fin m)) B :=
  fun _ hx ↦ hc (cubeSplitHomeomorph_symm_mem_boundary hx)

private lemma range_toProdCube {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (c : SingularCube Y (m + 1)) : range (toProdCube c) = range c := by
  ext y
  refine ⟨by rintro ⟨⟨s, t⟩, rfl⟩; exact ⟨Fin.cons s t, (toProdCube_apply c s t).symm⟩, ?_⟩
  rintro ⟨z, rfl⟩
  refine ⟨(z 0, Fin.tail z), ?_⟩
  simp

/-- Relative homotopy class in `π_{m+1}(Y, B, b)` assigned to a singular `(m + 1)`-cube `c`:
equals `pairClass b (toProdCube c) _` when `c` sends `∂I^{m+1}` into `B`, and `default`
otherwise. -/
def relCubeClass {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B] (b : B) {m : ℕ}
    (c : SingularCube Y (m + 1)) : RelHomotopyGroup (Fin m) ⟨TopPair.ofSubset B, b⟩ := by
  classical
  exact if hc : MapsTo c (Cube.boundary (Fin (m + 1))) B then
    pairClass b (toProdCube c) (mapsTo_toProdCube hc)
  else
    default

/-- Evaluation of `relCubeClass` on a singular cube whose boundary maps into `B`. -/
theorem relCubeClass_of_mapsTo {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {m : ℕ} {c : SingularCube Y (m + 1)} (hc : MapsTo c (Cube.boundary (Fin (m + 1))) B) :
    relCubeClass b c = pairClass b (toProdCube c) (mapsTo_toProdCube hc) := by
  rw [relCubeClass]
  exact dite_eq_left_of_eq_true (eq_true hc)

/-- Any singular cube whose entire image lies in `B` has trivial `relCubeClass`. -/
theorem relCubeClass_of_range_subset {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {m : ℕ} {c : SingularCube Y (m + 1)} (hc : range c ⊆ B) :
    relCubeClass b c = default := by
  have hbd : MapsTo c (Cube.boundary (Fin (m + 1))) B := fun z _ ↦ hc ⟨z, rfl⟩
  rw [relCubeClass_of_mapsTo b hbd]
  exact pairClass_eq_default_of_range_subset ((range_toProdCube c).trans_subset hc)

/-- Any degenerate singular cube has trivial `relCubeClass`. -/
theorem relCubeClass_of_isDegenerate {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {m : ℕ} {c : SingularCube Y (m + 1)} (hd : c.IsDegenerate) :
    relCubeClass b c = default := by
  by_cases hc : MapsTo c (Cube.boundary (Fin (m + 1))) B
  · refine relCubeClass_of_range_subset b ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, hi⟩ := SingularCube.isDegenerate_iff.1 hd
    rw [← hi.apply_update z 0]
    exact hc ⟨i, .inl (Function.update_self ..)⟩
  · rw [relCubeClass]
    exact dite_eq_right_of_eq_false (eq_false hc)

private lemma projIcc_two_mul_of_ge_half {t : I} (h : 1 / 2 ≤ (t : ℝ)) :
    Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) = 1 := by
  ext
  rw [Set.coe_projIcc, Set.Icc.coe_one, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma projIcc_two_mul_sub_one_of_le_half {t : I} (h : (t : ℝ) ≤ 1 / 2) :
    Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) = 0 := by
  ext
  rw [Set.coe_projIcc, Set.Icc.coe_zero, min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma coe_projIcc_two_mul_sub_one_of_ge_half {t : I} (h : 1 / 2 ≤ (t : ℝ)) :
    (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) : ℝ) = 2 * (t : ℝ) - 1 := by
  rw [Set.coe_projIcc, min_eq_right (by linarith [t.property.2]), max_eq_right (by linarith)]

@[simp] private lemma projIcc_two_mul_zero :
    Set.projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by
  ext; simp

@[simp] private lemma projIcc_two_mul_one :
    Set.projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ)) = 1 :=
  projIcc_two_mul_of_ge_half (by norm_num)

@[simp] private lemma projIcc_two_mul_sub_one_zero :
    Set.projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ) - 1) = 0 :=
  projIcc_two_mul_sub_one_of_le_half (by norm_num)

@[simp] private lemma projIcc_two_mul_sub_one_one :
    Set.projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 := by
  ext
  rw [coe_projIcc_two_mul_sub_one_of_ge_half (by norm_num), Set.Icc.coe_one]
  norm_num

@[simp] private lemma projIcc_neg_one :
    Set.projIcc 0 1 zero_le_one (-1 : ℝ) = 0 := by
  ext; simp

@[simp] private lemma projIcc_two_sub_one :
    Set.projIcc 0 1 zero_le_one ((2 : ℝ) - 1) = 1 := by
  ext; rw [Set.coe_projIcc]; norm_num

private def halfAddI (t : I) : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / 2 + 1 / 2)

@[fun_prop] private lemma continuous_halfAddI : Continuous halfAddI :=
  continuous_projIcc.comp ((continuous_subtypeVal.div_const 2).add continuous_const)

private lemma firstHalf_halfAddI (t : I) :
    Set.projIcc 0 1 zero_le_one (2 * (halfAddI t : ℝ)) = 1 :=
  projIcc_two_mul_of_ge_half <| by
    rw [halfAddI, Set.coe_projIcc, min_eq_right (by linarith [t.property.2]),
      max_eq_right (by linarith [t.property.1])]
    linarith [t.property.1]

private lemma secondHalf_halfAddI_zero :
    Set.projIcc 0 1 zero_le_one (2 * (halfAddI 0 : ℝ) - 1) = 0 := by
  have hcoe : ((halfAddI 0 : I) : ℝ) = 1 / 2 := by
    rw [halfAddI, Set.Icc.coe_zero, zero_div, zero_add]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩)
  exact projIcc_two_mul_sub_one_of_le_half hcoe.le

private lemma halfAddI_secondHalf_of_lt {t : I} (h : 1 / 2 < (t : ℝ)) :
    halfAddI (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) = t := by
  ext
  rw [halfAddI, Set.coe_projIcc, coe_projIcc_two_mul_sub_one_of_ge_half h.le]
  have hp : (2 * (t : ℝ) - 1) / 2 + 1 / 2 = (t : ℝ) := by ring
  rw [hp, min_eq_right t.property.2, max_eq_right t.property.1]

/-- Predicate asserting that every codimension-`1` face (`t = 0` or `t = 1`) of a singular
`(m + 1)`-cube `c` maps its boundary `∂I^m` into `B` (equivalently, all codimension-`2` subfaces
of `c` lie in `B`). -/
@[expose] def FacesBoundaryIn {Y : Type*} [TopologicalSpace Y] (B : Set Y) {m : ℕ}
    (c : SingularCube Y (m + 1)) : Prop :=
  ∀ (j : Fin (m + 1)) (t : I), (t = 0 ∨ t = 1) →
    MapsTo (SingularCube.face j t c) (Cube.boundary (Fin m)) B

/-- If `FacesBoundaryIn B c`, then `c z ∈ B` whenever at least two distinct coordinates of `z` lie
in `{0, 1}`. -/
theorem FacesBoundaryIn.apply_mem {Y : Type*} [TopologicalSpace Y] {B : Set Y} {m : ℕ}
    {c : SingularCube Y (m + 1)} (hc : FacesBoundaryIn B c)
    {z : Fin (m + 1) → I} {i j : Fin (m + 1)} (hij : i ≠ j) (hi : z i = 0 ∨ z i = 1)
    (hj : z j = 0 ∨ z j = 1) : c z ∈ B := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hmem : i.removeNth z ∈ Cube.boundary (Fin m) :=
    ⟨l, by simpa [Fin.removeNth_apply] using hj⟩
  have := hc i (z i) hi hmem
  rwa [SingularCube.face_apply, Fin.insertNth_self_removeNth] at this

/-- Continuous cubical capping map `I^{m+1} → I^{m+1}` on adjacent coordinates
`(k.castSucc, k.succ)` that folds the `(k.succ, 1)`-face into the corner
`z k.castSucc = z k.succ = 1` while concatenating it onto the `(k.castSucc, 0)`-face. -/
def capMapI {m : ℕ} (k : Fin m) : C(Fin (m + 1) → I, Fin (m + 1) → I) where
  toFun z := Function.update
    (Function.update z k.castSucc
      (max (z k.castSucc) (Set.projIcc 0 1 zero_le_one (2 * (z k.succ : ℝ) - 1)))) k.succ
    (Set.projIcc 0 1 zero_le_one (2 * (z k.succ : ℝ)))
  continuous_toFun :=
    (continuous_id.update _ ((continuous_apply k.castSucc).max
      (continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtypeVal.comp (continuous_apply k.succ))).sub
          continuous_const)))).update _
      (continuous_projIcc.comp
        (continuous_const.mul (continuous_subtypeVal.comp (continuous_apply k.succ))))

/-- Pointwise formula for `capMapI`. -/
theorem capMapI_apply {m : ℕ} (k : Fin m) (z : Fin (m + 1) → I) :
    capMapI k z = Function.update
      (Function.update z k.castSucc
        (max (z k.castSucc) (Set.projIcc 0 1 zero_le_one (2 * (z k.succ : ℝ) - 1))))
      k.succ (Set.projIcc 0 1 zero_le_one (2 * (z k.succ : ℝ))) := by
  rw [capMapI]; rfl

/-- `capMapI k` leaves every coordinate other than `k.castSucc` and `k.succ` unchanged. -/
theorem capMapI_apply_of_ne {m : ℕ} (k : Fin m) {z : Fin (m + 1) → I} {j : Fin (m + 1)}
    (hja : j ≠ k.castSucc) (hjb : j ≠ k.succ) : capMapI k z j = z j := by
  rw [capMapI_apply, Function.update_of_ne hjb, Function.update_of_ne hja]

/-- Continuous coordinate-reflection map `I^m → I^m` reversing coordinate `i` via `σ`. -/
def reflectMapI {m : ℕ} (i : Fin m) : C(Fin m → I, Fin m → I) where
  toFun z := Function.update z i (σ (z i))
  continuous_toFun :=
    continuous_id.update _ (unitInterval.continuous_symm.comp (continuous_apply i))

/-- Pointwise formula for `reflectMapI`. -/
theorem reflectMapI_apply {m : ℕ} (i : Fin m) (z : Fin m → I) :
    reflectMapI i z = Function.update z i (σ (z i)) := by
  rw [reflectMapI]; rfl

/-- `reflectMapI i` leaves every coordinate `j ≠ i` unchanged. -/
theorem reflectMapI_apply_of_ne {m : ℕ} {i j : Fin m} {z : Fin m → I} (hji : j ≠ i) :
    reflectMapI i z j = z j := by
  rw [reflectMapI_apply, Function.update_of_ne hji]

/-- Precomposing with `capMapI k` fixes the `(k.succ, 0)`-face. -/
theorem face_succ_zero_comp_capMapI {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (c : SingularCube Y (m + 1)) (k : Fin m) :
    SingularCube.face k.succ 0 (c.comp (capMapI k)) = SingularCube.face k.succ 0 c := by
  ext y; simp [capMapI_apply, -Fin.insertNth_succ_apply_castSucc]

/-- Precomposing with `capMapI k` pushes the entire `(k.succ, 1)`-face into `B` whenever
`FacesBoundaryIn B c`. -/
theorem range_face_succ_one_comp_capMapI_subset {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    {m : ℕ} {c : SingularCube Y (m + 1)} (hc : FacesBoundaryIn B c) (k : Fin m) :
    range (SingularCube.face k.succ 1 (c.comp (capMapI k))) ⊆ B := by
  rintro _ ⟨y, rfl⟩
  simp only [SingularCube.face_apply, ContinuousMap.comp_apply, capMapI_apply,
    Fin.insertNth_apply_same, projIcc_two_mul_one, projIcc_two_mul_sub_one_one,
    max_eq_right unitInterval.le_one']
  have hk : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  exact hc.apply_mem hk (.inr (by rw [Function.update_of_ne hk, Function.update_self]))
    (.inr (Function.update_self ..))

/-- The `(k.succ.castSucc, 0)`-face of `c ∘ capMapI k.succ` equals the concatenation along
coordinate `k` of the `(k.succ.castSucc, 0)`-face and `(k.succ.succ, 1)`-face of `c`. -/
theorem toProdCube_face_castSucc_zero_comp_capMapI {Y : Type*} [TopologicalSpace Y]
    {m : ℕ} (c : SingularCube Y (m + 2)) (k : Fin m) :
    ∃ hglue : ∀ s (t : I^(Fin m)),
        toProdCube (SingularCube.face k.succ.castSucc 0 c) (s, Function.update t k 1) =
          toProdCube (SingularCube.face k.succ.succ 1 c) (s, Function.update t k 0),
      toProdCube (SingularCube.face k.succ.castSucc 0 (c.comp (capMapI k.succ))) =
        cubeTransAt k (toProdCube (SingularCube.face k.succ.castSucc 0 c))
          (toProdCube (SingularCube.face k.succ.succ 1 c)) hglue := by
  have hkcs : k.succ.castSucc = k.castSucc.succ := by ext; rfl
  have h1 : ∀ t : I^(Fin m), ∀ u : I,
      k.castSucc.insertNth (α := fun _ ↦ I) 0 (Function.update t k u) =
        Function.update (k.castSucc.insertNth (α := fun _ ↦ I) 0 t) k.succ u := by
    intro t u; simp [Fin.succAbove_castSucc_self]
  have h2 : ∀ t : I^(Fin m), ∀ u : I,
      k.succ.insertNth (α := fun _ ↦ I) 1 (Function.update t k u) =
        Function.update (k.succ.insertNth (α := fun _ ↦ I) 1 t) k.castSucc u := by
    intro t u; simp [Fin.succAbove_succ_self]
  refine ⟨fun s t ↦ ?_, ?_⟩
  · simp only [toProdCube_apply, SingularCube.face_apply]
    rw [hkcs, Fin.insertNth_succ_cons, Fin.insertNth_succ_cons, h1, h2,
      Fin.update_insertNth_castSucc]
  · ext ⟨s, t⟩
    rw [cubeTransAt_apply]
    split_ifs with h
    · simp only [toProdCube_apply, SingularCube.face_apply, ContinuousMap.comp_apply,
        capMapI_apply]
      congr 1
      rw [hkcs, Fin.insertNth_succ_cons, Fin.insertNth_succ_cons, h1]
      simp only [Fin.cons_succ, Fin.insertNth_apply_same, Fin.insertNth_castSucc_apply_succ,
        projIcc_two_mul_sub_one_of_le_half h, max_eq_left unitInterval.nonneg',
        ← Fin.cons_update]
      congr 1
      have hself : Function.update (k.castSucc.insertNth (α := fun _ ↦ I) 0 t) k.castSucc 0 =
          k.castSucc.insertNth (α := fun _ ↦ I) 0 t := by simp
      rw [hself]
    · have hlt : 1 / 2 < (t k : ℝ) := not_le.1 h
      simp only [toProdCube_apply, SingularCube.face_apply, ContinuousMap.comp_apply,
        capMapI_apply]
      congr 1
      rw [hkcs, Fin.insertNth_succ_cons, Fin.insertNth_succ_cons, h2]
      simp only [Fin.cons_succ, Fin.insertNth_apply_same, Fin.insertNth_castSucc_apply_succ,
        max_eq_right unitInterval.nonneg', projIcc_two_mul_of_ge_half hlt.le,
        ← Fin.cons_update]
      congr 1
      have hupd : Function.update (k.castSucc.insertNth (α := fun _ ↦ I) 0 t) k.castSucc
          (Set.projIcc 0 1 zero_le_one (2 * (t k : ℝ) - 1)) =
          k.castSucc.insertNth (α := fun _ ↦ I)
            (Set.projIcc 0 1 zero_le_one (2 * (t k : ℝ) - 1)) t := by simp
      rw [hupd, Fin.update_insertNth_castSucc]

/-- The `(k.succ.castSucc, 1)`-face of `c ∘ capMapI k.succ` splits along coordinate `k` as the
concatenation of the original face with a right-hand cap whose range lies in `B` whenever
`FacesBoundaryIn B c`. -/
theorem toProdCube_face_castSucc_one_comp_capMapI {Y : Type*} [TopologicalSpace Y]
    {m : ℕ} (c : SingularCube Y (m + 2)) (k : Fin m) :
    ∃ (g_right : C(I × (I^(Fin m)), Y))
      (hglue : ∀ s (t : I^(Fin m)),
        toProdCube (SingularCube.face k.succ.castSucc 1 c) (s, Function.update t k 1) =
          g_right (s, Function.update t k 0)),
      toProdCube (SingularCube.face k.succ.castSucc 1 (c.comp (capMapI k.succ))) =
        cubeTransAt k (toProdCube (SingularCube.face k.succ.castSucc 1 c)) g_right hglue ∧
      (∀ {B : Set Y}, FacesBoundaryIn B c → range g_right ⊆ B) := by
  let g_right : C(I × (I^(Fin m)), Y) :=
    ⟨fun st ↦ c (Fin.cons st.1 (Function.update (k.succ.insertNth 1 st.2) k.castSucc 1)),
      by fun_prop⟩
  have hkcs : k.succ.castSucc = k.castSucc.succ := by ext; rfl
  have h1 : ∀ t : I^(Fin m), ∀ u : I,
      k.castSucc.insertNth (α := fun _ ↦ I) 1 (Function.update t k u) =
        Function.update (k.castSucc.insertNth (α := fun _ ↦ I) 1 t) k.succ u := by
    intro t u; simp [Fin.succAbove_castSucc_self]
  refine ⟨g_right, fun s t ↦ ?_, ?_, fun {B} hc ↦ ?_⟩
  · simp only [toProdCube_apply, SingularCube.face_apply, g_right, ContinuousMap.coe_mk]
    rw [hkcs, Fin.insertNth_succ_cons, h1, Fin.update_insertNth_castSucc]
    congr 2
    have h2 : k.succ.insertNth (α := fun _ ↦ I) 1 (Function.update t k 0) =
        Function.update (k.succ.insertNth (α := fun _ ↦ I) 1 t) k.castSucc 0 := by
      simp [Fin.succAbove_succ_self]
    rw [h2, Function.update_idem]
  · ext ⟨s, t⟩
    rw [cubeTransAt_apply]
    split_ifs with h
    · simp only [toProdCube_apply, SingularCube.face_apply, ContinuousMap.comp_apply,
        capMapI_apply]
      congr 1
      rw [hkcs, Fin.insertNth_succ_cons, Fin.insertNth_succ_cons, h1]
      simp only [Fin.cons_succ, Fin.insertNth_apply_same, Fin.insertNth_castSucc_apply_succ,
        max_eq_left unitInterval.le_one', ← Fin.cons_update]
      congr 1
      have hself : Function.update (k.castSucc.insertNth (α := fun _ ↦ I) 1 t) k.castSucc 1 =
          k.castSucc.insertNth (α := fun _ ↦ I) 1 t := by simp
      rw [hself]
    · have hlt : 1 / 2 < (t k : ℝ) := not_le.1 h
      simp only [toProdCube_apply, SingularCube.face_apply, ContinuousMap.comp_apply,
        capMapI_apply, g_right, ContinuousMap.coe_mk]
      congr 1
      rw [hkcs, Fin.insertNth_succ_cons]
      simp only [Fin.cons_succ, Fin.insertNth_apply_same, Fin.insertNth_castSucc_apply_succ,
        max_eq_left unitInterval.le_one', projIcc_two_mul_of_ge_half hlt.le,
        ← Fin.cons_update]
      congr 1
      have hself : Function.update (k.castSucc.insertNth (α := fun _ ↦ I) 1 t) k.castSucc 1 =
          k.castSucc.insertNth (α := fun _ ↦ I) 1 t := by simp
      have h2 : k.succ.insertNth (α := fun _ ↦ I) 1
          (Function.update t k (Set.projIcc 0 1 zero_le_one (2 * (t k : ℝ) - 1))) =
          Function.update (k.succ.insertNth (α := fun _ ↦ I) 1 t) k.castSucc
            (Set.projIcc 0 1 zero_le_one (2 * (t k : ℝ) - 1)) := by
        simp [Fin.succAbove_succ_self]
      rw [hself, h2, Function.update_idem, Fin.update_insertNth_castSucc]
  · rintro _ ⟨⟨s, t⟩, rfl⟩
    simp only [g_right, ContinuousMap.coe_mk]
    have hne : k.castSucc.succ ≠ k.succ.succ := by
      intro heq; exact Fin.castSucc_lt_succ.ne (Fin.succ_inj.1 heq)
    exact hc.apply_mem hne (.inr (by simp))
      (.inr (by simp [Function.update_of_ne Fin.castSucc_lt_succ.ne.symm]))

/-- For any face index `j ≠ k.succ.castSucc` with `j.succAbove l.succ = k.succ.succ`, the
`(j, e)`-face of `c ∘ capMapI k.succ` splits along coordinate `l` as the concatenation of the
original face with a right-hand cap lying in `B` whenever `FacesBoundaryIn B c` and
`e ∈ {0, 1}`. -/
theorem toProdCube_face_of_ne_comp_capMapI {Y : Type*} [TopologicalSpace Y]
    {m : ℕ} (c : SingularCube Y (m + 2)) (k : Fin m) {j : Fin (m + 2)} {l : Fin m}
    (hjl : j.succAbove l.succ = k.succ.succ) (hj : j ≠ k.succ.castSucc) (e : I) :
    ∃ (g_right : C(I × (I^(Fin m)), Y))
      (hglue : ∀ s (t : I^(Fin m)),
        toProdCube (SingularCube.face j e c) (s, Function.update t l 1) =
          g_right (s, Function.update t l 0)),
      toProdCube (SingularCube.face j e (c.comp (capMapI k.succ))) =
        cubeTransAt l (toProdCube (SingularCube.face j e c)) g_right hglue ∧
      (∀ {B : Set Y}, FacesBoundaryIn B c → (e = 0 ∨ e = 1) → range g_right ⊆ B) := by
  let g_right : C(I × (I^(Fin m)), Y) :=
    ⟨fun st ↦ c (capMapI k.succ (j.insertNth e
      (Fin.cons st.1 (Function.update st.2 l (halfAddI (st.2 l)))))),
      by fun_prop⟩
  have hjb : j ≠ k.succ.succ := hjl ▸ (Fin.succAbove_ne j l.succ).symm
  have hb : ∀ (s : I) (y : I^(Fin m)),
      (j.insertNth (α := fun _ ↦ I) e (Fin.cons s y)) k.succ.succ = y l := by
    intro s y
    rw [← hjl, Fin.insertNth_apply_succAbove, Fin.cons_succ]
  refine ⟨g_right, fun s t ↦ ?_, ?_, fun {B} hc he ↦ ?_⟩
  · simp only [toProdCube_apply, SingularCube.face_apply, g_right, ContinuousMap.coe_mk]
    congr 1
    rw [Function.update_self, Function.update_idem]
    set w := j.insertNth (α := fun _ ↦ I) e (Fin.cons s (Function.update t l (halfAddI 0)))
    have hval : w k.succ.succ = halfAddI 0 := by
      dsimp [w]
      rw [hb, Function.update_self]
    rw [capMapI_apply, hval, secondHalf_halfAddI_zero, firstHalf_halfAddI,
      max_eq_left unitInterval.nonneg', Function.update_eq_self]
    ext i
    by_cases hik : i = k.succ.succ
    · subst hik
      rw [Function.update_self, hb, Function.update_self]
    · rw [Function.update_of_ne hik]
      by_cases hij : i = j
      · subst hij; simp [w]
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij
        dsimp [w]
        rw [← hr, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        cases r using Fin.cases with
        | zero => simp
        | succ r =>
          simp only [Fin.cons_succ]
          have hrl : r ≠ l := by
            rintro rfl
            exact hik (hr.symm.trans hjl)
          rw [Function.update_of_ne hrl, Function.update_of_ne hrl]
  · ext ⟨s, t⟩
    rw [cubeTransAt_apply]
    split_ifs with h
    · simp only [toProdCube_apply, SingularCube.face_apply, ContinuousMap.comp_apply]
      congr 1
      have hval := hb s t
      rw [capMapI_apply, hval, projIcc_two_mul_sub_one_of_le_half h,
        max_eq_left unitInterval.nonneg', Function.update_eq_self]
      ext i
      by_cases hik : i = k.succ.succ
      · subst hik
        rw [Function.update_self, hb, Function.update_self]
      · rw [Function.update_of_ne hik]
        by_cases hij : i = j
        · subst hij; simp
        · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij
          rw [← hr, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          cases r using Fin.cases with
          | zero => simp
          | succ r =>
            simp only [Fin.cons_succ]
            have hrl : r ≠ l := by
              rintro rfl
              exact hik (hr.symm.trans hjl)
            rw [Function.update_of_ne hrl]
    · have hlt : 1 / 2 < (t l : ℝ) := not_le.1 h
      simp only [toProdCube_apply, SingularCube.face_apply, ContinuousMap.comp_apply,
        g_right, ContinuousMap.coe_mk]
      congr 3
      rw [Function.update_self, Function.update_idem,
        halfAddI_secondHalf_of_lt hlt, Function.update_eq_self]
  · rintro _ ⟨⟨s, t⟩, rfl⟩
    simp only [g_right, ContinuousMap.coe_mk, capMapI_apply]
    set w := j.insertNth (α := fun _ ↦ I) e
      (Fin.cons s (Function.update t l (halfAddI (t l))))
    have hw : w k.succ.succ = halfAddI (t l) := by
      dsimp [w]
      rw [hb, Function.update_self]
    rw [hw, firstHalf_halfAddI]
    exact hc.apply_mem hjb
      (by rw [Function.update_of_ne hjb, Function.update_of_ne hj]; simp [w, he])
      (.inr (Function.update_self ..))

/-- Reflecting along coordinate `i` swaps the `(i, t)`-face to the `(i, σ t)`-face. -/
theorem face_comp_reflectMapI_self {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (c : SingularCube Y (m + 1)) (i : Fin (m + 1)) (t : I) :
    SingularCube.face i t (c.comp (reflectMapI i)) = SingularCube.face i (σ t) c := by
  ext y; simp [reflectMapI_apply]

/-- For `j.succAbove l.succ = i`, precomposing with `reflectMapI i` applies `cubeSymmAt l` to the
`(j, e)`-face. -/
theorem toProdCube_face_comp_reflectMapI_of_ne {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (c : SingularCube Y (m + 2)) {i j : Fin (m + 2)} {l : Fin m}
    (hjl : j.succAbove l.succ = i) (e : I) :
    toProdCube (SingularCube.face j e (c.comp (reflectMapI i))) =
      cubeSymmAt l (toProdCube (SingularCube.face j e c)) := by
  ext ⟨s, t⟩
  simp only [toProdCube_apply, SingularCube.face_apply, ContinuousMap.comp_apply,
    reflectMapI_apply, cubeSymmAt_apply]
  congr 1
  subst hjl
  ext r
  by_cases hr : r = j.succAbove l.succ
  · subst hr
    rw [Function.update_self, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    simp
  · rw [Function.update_of_ne hr]
    by_cases hrj : r = j
    · subst hrj; simp
    · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hrj
      rw [← hq, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      cases q using Fin.cases with
      | zero => rfl
      | succ q =>
        simp only [Fin.cons_succ]
        have hql : q ≠ l := by
          rintro rfl
          exact hr hq.symm
        simp [hql]

private lemma capMapI_two_ends {m : ℕ} (k : Fin m) {w : Fin (m + 1) → I} {i j : Fin (m + 1)}
    (hij : i ≠ j) (hi : w i = 0 ∨ w i = 1) (hj : w j = 0 ∨ w j = 1) :
    ∃ p q : Fin (m + 1), p ≠ q ∧ (capMapI k w p = 0 ∨ capMapI k w p = 1) ∧
      (capMapI k w q = 0 ∨ capMapI k w q = 1) := by
  have hk : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  by_cases his : i = k.succ
  · subst his
    rcases hi with hi0 | hi1
    · refine ⟨k.succ, j, hij, .inl (by simp [capMapI_apply, hi0]), ?_⟩
      by_cases hja : j = k.castSucc
      · subst hja
        simpa [capMapI_apply, Function.update_of_ne hk, hi0] using hj
      · simpa [capMapI_apply_of_ne k hja hij.symm] using hj
    · exact ⟨k.castSucc, k.succ, hk,
        .inr (by simp [capMapI_apply, Function.update_of_ne hk, hi1,
          max_eq_right unitInterval.le_one']),
        .inr (by simp [capMapI_apply, hi1])⟩
  by_cases hjs : j = k.succ
  · subst hjs
    rcases hj with hj0 | hj1
    · refine ⟨i, k.succ, hij, ?_, .inl (by simp [capMapI_apply, hj0])⟩
      by_cases hia : i = k.castSucc
      · subst hia
        simpa [capMapI_apply, Function.update_of_ne hk, hj0] using hi
      · simpa [capMapI_apply_of_ne k hia hij] using hi
    · exact ⟨k.castSucc, k.succ, hk,
        .inr (by simp [capMapI_apply, Function.update_of_ne hk, hj1,
          max_eq_right unitInterval.le_one']),
        .inr (by simp [capMapI_apply, hj1])⟩
  by_cases hia : i = k.castSucc
  · subst hia
    have hja : j ≠ k.castSucc := hij.symm
    have hj_cap : capMapI k w j = 0 ∨ capMapI k w j = 1 := by
      simpa [capMapI_apply_of_ne k hja hjs] using hj
    rcases hi with hi0 | hi1
    · rcases le_or_gt (w k.succ : ℝ) (1 / 2) with hle | hgt
      · refine ⟨k.castSucc, j, hij, ?_, hj_cap⟩
        left
        simp [capMapI_apply, Function.update_of_ne hk, hi0,
          projIcc_two_mul_sub_one_of_le_half hle]
      · exact ⟨k.succ, j, Ne.symm hjs,
          .inr (by simp [capMapI_apply, projIcc_two_mul_of_ge_half hgt.le]), hj_cap⟩
    · exact ⟨k.castSucc, j, hij,
        .inr (by simp [capMapI_apply, Function.update_of_ne hk, hi1,
          max_eq_left unitInterval.le_one']), hj_cap⟩
  by_cases hja : j = k.castSucc
  · subst hja
    have hi_cap : capMapI k w i = 0 ∨ capMapI k w i = 1 := by
      simpa [capMapI_apply_of_ne k hia his] using hi
    rcases hj with hj0 | hj1
    · rcases le_or_gt (w k.succ : ℝ) (1 / 2) with hle | hgt
      · refine ⟨i, k.castSucc, hij, hi_cap, ?_⟩
        left
        simp [capMapI_apply, Function.update_of_ne hk, hj0,
          projIcc_two_mul_sub_one_of_le_half hle]
      · exact ⟨i, k.succ, his, hi_cap,
          .inr (by simp [capMapI_apply, projIcc_two_mul_of_ge_half hgt.le])⟩
    · exact ⟨i, k.castSucc, hij, hi_cap,
        .inr (by simp [capMapI_apply, Function.update_of_ne hk, hj1,
          max_eq_left unitInterval.le_one'])⟩
  exact ⟨i, j, hij,
    by simpa [capMapI_apply_of_ne k hia his] using hi,
    by simpa [capMapI_apply_of_ne k hja hjs] using hj⟩

/-- `FacesBoundaryIn B` is preserved by precomposition with `capMapI k`. -/
theorem FacesBoundaryIn.comp_capMapI {Y : Type*} [TopologicalSpace Y] {B : Set Y} {m : ℕ}
    {c : SingularCube Y (m + 1)} (hc : FacesBoundaryIn B c) (k : Fin m) :
    FacesBoundaryIn B (c.comp (capMapI k)) := by
  intro j t ht z ⟨r, hr⟩
  simp only [SingularCube.face_apply, ContinuousMap.comp_apply]
  set w := j.insertNth (α := fun _ ↦ I) t z
  obtain ⟨p, q, hpq, hp, hq⟩ := capMapI_two_ends (w := w) k (Fin.succAbove_ne j r).symm
    (by dsimp [w]; rw [Fin.insertNth_apply_same]; exact ht)
    (by dsimp [w]; rw [Fin.insertNth_apply_succAbove]; exact hr)
  exact hc.apply_mem hpq hp hq

/-- `FacesBoundaryIn B` is preserved by precomposition with `reflectMapI i`. -/
theorem FacesBoundaryIn.comp_reflectMapI {Y : Type*} [TopologicalSpace Y] {B : Set Y} {m : ℕ}
    {c : SingularCube Y (m + 1)} (hc : FacesBoundaryIn B c) (i : Fin (m + 1)) :
    FacesBoundaryIn B (c.comp (reflectMapI i)) := by
  intro j t ht z ⟨r, hr⟩
  simp only [SingularCube.face_apply, ContinuousMap.comp_apply, reflectMapI_apply]
  set w := j.insertNth (α := fun _ ↦ I) t z
  have hjr : j ≠ j.succAbove r := (Fin.succAbove_ne j r).symm
  have h1 : Function.update w i (σ (w i)) j = 0 ∨ Function.update w i (σ (w i)) j = 1 := by
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; dsimp [w]; rw [Fin.insertNth_apply_same]
      rcases ht with rfl | rfl <;> simp
    · rw [Function.update_of_ne hji]; dsimp [w]; rw [Fin.insertNth_apply_same]; exact ht
  have h2 : Function.update w i (σ (w i)) (j.succAbove r) = 0 ∨
      Function.update w i (σ (w i)) (j.succAbove r) = 1 := by
    by_cases hri : j.succAbove r = i
    · rw [hri, Function.update_self, ← hri]; dsimp [w]; rw [Fin.insertNth_apply_succAbove]
      rcases hr with hr0 | hr1
      · rw [hr0]; simp
      · rw [hr1]; simp
    · rw [Function.update_of_ne hri]; dsimp [w]; rw [Fin.insertNth_apply_succAbove]; exact hr
  exact hc.apply_mem hjr h1 h2

end TauCeti.RelHomotopyGroup

end
