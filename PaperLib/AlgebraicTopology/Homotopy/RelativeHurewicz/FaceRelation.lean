module

public import PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.CapMap
public import PaperLib.AlgebraicTopology.Homotopy.RelativePairConcat
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Relative

import PaperLib.AlgebraicTopology.Homotopy.Basic

/-!
# Alternating Relative Face-Sum Cancellation and Ring-Level Relative Hurewicz Injectivity

Using the cubical cap and reflection maps from
`PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.CapMap` together with vertical
concatenation multiplicativity from `PaperLib.AlgebraicTopology.Homotopy.RelativePairConcat`,
this module establishes the alternating cubical boundary relation for relative homotopy classes
and constructs a left-inverse homomorphism from relative homology to `π_{n+2}(Y, B, b)` over any
commutative ring `R ≃+* ℤ`:

1. **Alternating relative face relation (`sum_relFaceTerm_eq_zero`)**: on any `(d + 3)`-cube `c`
   whose codimension-`2` subfaces lie in a simply connected subspace `B ⊆ Y`
   (`FacesBoundaryIn B c`), inductively capping and reflecting coordinates `> 1` reduces the
   alternating boundary sum `∑ j, relFaceTerm b c j` to coordinates `0` and `1`, where sweeping
   the diagonal of `I²` equates the two vertical concatenations via `pairClass_cubeVertTrans`;
2. **Cubical homology left-inverse (`exists_relHomologyClassHom_ring`)**: composing `relCubeClass`
   with Eilenberg's subspace cube deformation `D : SubspaceCubeDeformation` kills all cubical
   boundaries and descends to an additive homomorphism
   `H_{n+2}(Y, B; R) →+ Additive (π_{n+2}(Y, B, b))`;
3. **Ring-level injectivity (`injective_hurewicz_ring_aux`)**: evaluating the descended map on the
   fundamental relative cycle of `cubeBoundaryPair.{u}` shows that `hurewiczHom (ModuleCat.of R R)`
   is injective whenever the cubical fundamental class agrees with the singular generator up to a
   sign `ε : ℤˣ`.

## Main declarations

- `TauCeti.RelHomotopyGroup.relFaceTerm`: the `j`-th alternating face-difference term
  `(-1)^j • ([∂_{j,0} c] - [∂_{j,1} c])` in `Additive (RelHomotopyGroup (Fin (d + 1)) ...)`.
- `TauCeti.RelHomotopyGroup.sum_relFaceTerm_eq_zero`: vanishing of the alternating sum
  `∑ j, relFaceTerm b c j` for every `(d + 3)`-cube satisfying `FacesBoundaryIn B c`.
- `TauCeti.RelHomotopyGroup.exists_relHomologyClassHom_ring`: descent of
  `relCubeClass b ∘ D.endCube` to relative cubical homology over any `R ≃+* ℤ`.
- `TauCeti.RelHomotopyGroup.injective_hurewicz_ring_aux`: ring-level injectivity of the relative
  Hurewicz homomorphism for simply connected `B ⊆ Y` in all degrees `n + 2 ≥ 2`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicTopology Metric Set Topology TauCeti
open scoped unitInterval Topology.Homotopy

namespace TauCeti.RelHomotopyGroup

/-- Local exposed `CommGroup` instance on `RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩`
extending the global `Group` instance definitionally when `B` is simply connected. -/
local instance instCommGroupRelHomotopyGroupOfSimplyConnected {Y : TopCat.{u}}
    {B : Set Y} [SimplyConnectedSpace B] (b : B) (d : ℕ) :
    CommGroup (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩) :=
  { (inferInstance : Group (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩)) with
    mul_comm := mul_comm_of_simplyConnected b }

/-- The `j`-th alternating face-difference term `(-1)^j • ([∂_{j,0} c] - [∂_{j,1} c])` in
`Additive (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩)` for a singular `(d + 3)`-cube
`c`. -/
def relFaceTerm {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B] (b : B) {d : ℕ}
    (c : SingularCube Y (d + 3)) (j : Fin (d + 3)) :
    Additive (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩) :=
  (-1 : ℤ) ^ (j : ℕ) •
    (Additive.ofMul (relCubeClass b (SingularCube.face j 0 c)) -
      Additive.ofMul (relCubeClass b (SingularCube.face j 1 c)))

private lemma sum_relFaceTerm_comp_capMapI {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {d : ℕ} {c : SingularCube Y (d + 3)} (hc : FacesBoundaryIn B c) (k : Fin (d + 1)) :
    ∑ j, relFaceTerm b (c.comp (capMapI k.succ)) j = ∑ j, relFaceTerm b c j := by
  have hc' : FacesBoundaryIn B (c.comp (capMapI k.succ)) := hc.comp_capMapI k.succ
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add k.succ.castSucc k.succ.succ Fin.castSucc_lt_succ.ne]
  · have h0_cs := hc k.succ.castSucc 0 (.inl rfl)
    have h1_cs := hc k.succ.castSucc 1 (.inr rfl)
    have h0_ss := hc k.succ.succ 0 (.inl rfl)
    have h1_ss := hc k.succ.succ 1 (.inr rfl)
    have h0_cs' := hc' k.succ.castSucc 0 (.inl rfl)
    have h1_cs' := hc' k.succ.castSucc 1 (.inr rfl)
    obtain ⟨hglue0, htrans0⟩ := toProdCube_face_castSucc_zero_comp_capMapI c k
    have hp0 : relCubeClass b (SingularCube.face k.succ.castSucc 0 (c.comp (capMapI k.succ))) =
        relCubeClass b (SingularCube.face k.succ.succ 1 c) *
          relCubeClass b (SingularCube.face k.succ.castSucc 0 c) := by
      rw [relCubeClass_of_mapsTo b h0_cs', relCubeClass_of_mapsTo b h1_ss,
        relCubeClass_of_mapsTo b h0_cs]
      have hcongr : pairClass b
          (toProdCube (SingularCube.face k.succ.castSucc 0 (c.comp (capMapI k.succ))))
          (mapsTo_toProdCube h0_cs') =
          pairClass b
            (cubeTransAt k (toProdCube (SingularCube.face k.succ.castSucc 0 c))
              (toProdCube (SingularCube.face k.succ.succ 1 c)) hglue0)
            (htrans0 ▸ mapsTo_toProdCube h0_cs') := by
        congr 1
      rw [hcongr, pairClass_cubeTransAt k (mapsTo_toProdCube h0_cs)
        (mapsTo_toProdCube h1_ss) hglue0]
    obtain ⟨g_right1, hglue1, htrans1, hsub1⟩ := toProdCube_face_castSucc_one_comp_capMapI c k
    have hr1 : range g_right1 ⊆ B := hsub1 hc
    have hm_right1 : MapsTo g_right1 (Cube.prodBoundary (Fin (d + 1))) B := fun z _ ↦ hr1 ⟨z, rfl⟩
    have hp1 : relCubeClass b (SingularCube.face k.succ.castSucc 1 (c.comp (capMapI k.succ))) =
        relCubeClass b (SingularCube.face k.succ.castSucc 1 c) := by
      rw [relCubeClass_of_mapsTo b h1_cs', relCubeClass_of_mapsTo b h1_cs]
      have hcongr : pairClass b
          (toProdCube (SingularCube.face k.succ.castSucc 1 (c.comp (capMapI k.succ))))
          (mapsTo_toProdCube h1_cs') =
          pairClass b _ (htrans1 ▸ mapsTo_toProdCube h1_cs') := by
        congr 1
      rw [hcongr, pairClass_cubeTransAt k (mapsTo_toProdCube h1_cs)
        hm_right1 hglue1, pairClass_eq_default_of_range_subset hr1,
        ← one_eq_default, one_mul]
    have hp_ss0 : relCubeClass b (SingularCube.face k.succ.succ 0 (c.comp (capMapI k.succ))) =
        relCubeClass b (SingularCube.face k.succ.succ 0 c) := by
      rw [face_succ_zero_comp_capMapI]
    have hp_ss1 : relCubeClass b (SingularCube.face k.succ.succ 1 (c.comp (capMapI k.succ))) =
        1 := by
      rw [relCubeClass_of_range_subset b (range_face_succ_one_comp_capMapI_subset hc k.succ),
        one_eq_default]
    simp only [relFaceTerm, hp0, hp1, hp_ss0, hp_ss1, ofMul_mul, ofMul_one, Fin.val_succ,
      Fin.val_castSucc, pow_succ]
    module
  · rintro j ⟨hja, hjb⟩
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨l, hl⟩ : ∃ l : Fin (d + 1), (0 : Fin (d + 3)).succAbove l.succ = k.succ.succ :=
        ⟨k, rfl⟩
      have h_face (e : I) (he : e = 0 ∨ e = 1) :
          relCubeClass b (SingularCube.face 0 e (c.comp (capMapI k.succ))) =
            relCubeClass b (SingularCube.face 0 e c) := by
        have hm := hc 0 e he
        have hm' := hc' 0 e he
        obtain ⟨g_right, hglue, htrans, hsub⟩ := toProdCube_face_of_ne_comp_capMapI c k hl hja e
        have hr : range g_right ⊆ B := hsub hc he
        have hmr : MapsTo g_right (Cube.prodBoundary (Fin (d + 1))) B := fun z _ ↦ hr ⟨z, rfl⟩
        rw [relCubeClass_of_mapsTo b hm', relCubeClass_of_mapsTo b hm]
        have hcongr : pairClass b
            (toProdCube (SingularCube.face 0 e (c.comp (capMapI k.succ))))
            (mapsTo_toProdCube hm') =
            pairClass b _ (htrans ▸ mapsTo_toProdCube hm') := by
          congr 1
        rw [hcongr, pairClass_cubeTransAt l (mapsTo_toProdCube hm) hmr hglue,
          pairClass_eq_default_of_range_subset hr, ← one_eq_default, one_mul]
      simp [relFaceTerm, h_face 0 (.inl rfl), h_face 1 (.inr rfl)]
    · obtain ⟨m, hm_eq⟩ := Fin.exists_succAbove_eq hjb.symm
      have hm0 : m ≠ 0 := by
        rintro rfl
        have : j.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt j 0
          (Nat.pos_of_ne_zero (Fin.val_ne_iff.2 hj0))
        exact Fin.succ_ne_zero _ (hm_eq.symm.trans this)
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hm0
      have h_face (e : I) (he : e = 0 ∨ e = 1) :
          relCubeClass b (SingularCube.face j e (c.comp (capMapI k.succ))) =
            relCubeClass b (SingularCube.face j e c) := by
        have hm := hc j e he
        have hm' := hc' j e he
        obtain ⟨g_right, hglue, htrans, hsub⟩ := toProdCube_face_of_ne_comp_capMapI c k hm_eq hja e
        have hr : range g_right ⊆ B := hsub hc he
        have hmr : MapsTo g_right (Cube.prodBoundary (Fin (d + 1))) B := fun z _ ↦ hr ⟨z, rfl⟩
        rw [relCubeClass_of_mapsTo b hm', relCubeClass_of_mapsTo b hm]
        have hcongr : pairClass b
            (toProdCube (SingularCube.face j e (c.comp (capMapI k.succ))))
            (mapsTo_toProdCube hm') =
            pairClass b _ (htrans ▸ mapsTo_toProdCube hm') := by
          congr 1
        rw [hcongr, pairClass_cubeTransAt l (mapsTo_toProdCube hm) hmr hglue,
          pairClass_eq_default_of_range_subset hr, ← one_eq_default, one_mul]
      simp [relFaceTerm, h_face 0 (.inl rfl), h_face 1 (.inr rfl)]

private lemma sum_relFaceTerm_comp_reflectMapI {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {d : ℕ} {c : SingularCube Y (d + 3)} (hc : FacesBoundaryIn B c) (i : Fin (d + 1)) :
    ∑ j, relFaceTerm b (c.comp (reflectMapI i.succ.succ)) j = -∑ j, relFaceTerm b c j := by
  have hc' : FacesBoundaryIn B (c.comp (reflectMapI i.succ.succ)) :=
    hc.comp_reflectMapI i.succ.succ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i.succ.succ
  · subst hji
    simp only [relFaceTerm, face_comp_reflectMapI_self, unitInterval.symm_zero,
      unitInterval.symm_one]
    module
  · obtain ⟨m, hm_eq⟩ := Fin.exists_succAbove_eq (Ne.symm hji)
    have hm0 : m ≠ 0 := by
      rintro rfl
      by_cases hj0 : j = 0
      · subst hj0
        exact Fin.succ_ne_zero i (Fin.succ_inj.1 hm_eq.symm)
      · have : j.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt j 0
          (Nat.pos_of_ne_zero (Fin.val_ne_iff.2 hj0))
        exact Fin.succ_ne_zero _ (hm_eq.symm.trans this)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hm0
    have h_face (e : I) (he : e = 0 ∨ e = 1) :
        relCubeClass b (SingularCube.face j e (c.comp (reflectMapI i.succ.succ))) =
          (relCubeClass b (SingularCube.face j e c))⁻¹ := by
      have hm := hc j e he
      have hm' := hc' j e he
      have hsymm := toProdCube_face_comp_reflectMapI_of_ne c hm_eq e
      rw [relCubeClass_of_mapsTo b hm', relCubeClass_of_mapsTo b hm]
      have hcongr : pairClass b
          (toProdCube (SingularCube.face j e (c.comp (reflectMapI i.succ.succ))))
          (mapsTo_toProdCube hm') =
          pairClass b _ (hsymm ▸ mapsTo_toProdCube hm') := by
        congr 1
      exact hcongr.trans (pairClass_cubeSymmAt l (mapsTo_toProdCube hm) _)
    simp only [relFaceTerm, h_face 0 (.inl rfl), h_face 1 (.inr rfl), ofMul_inv]
    module

private lemma sum_relFaceTerm_eq_sum_zero_one {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {d : ℕ} {c : SingularCube Y (d + 3)}
    (h : ∀ j : Fin (d + 3), 1 < (j : ℕ) → ∀ t : I, (t = 0 ∨ t = 1) →
      range (SingularCube.face j t c) ⊆ B) :
    ∑ j, relFaceTerm b c j = relFaceTerm b c 0 + relFaceTerm b c 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ ?_, add_zero]
  · rfl
  · have hj : 1 < ((j.succ.succ : Fin (d + 3)) : ℕ) := by simp
    simp only [relFaceTerm,
      relCubeClass_of_range_subset b (h j.succ.succ hj 0 (.inl rfl)),
      relCubeClass_of_range_subset b (h j.succ.succ hj 1 (.inr rfl)),
      sub_self, smul_zero]

private def squareTopLeft : C(I, I × I) where
  toFun s :=
    if (s : ℝ) ≤ 1 / 2 then (0, unitInterval.firstHalf s) else (unitInterval.secondHalf s, 1)
  continuous_toFun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    intro s hs
    rw [unitInterval.firstHalf_of_ge_half hs.ge, unitInterval.secondHalf_of_le_half hs.le]

private def squareBotRight : C(I, I × I) where
  toFun s :=
    if (s : ℝ) ≤ 1 / 2 then (unitInterval.firstHalf s, 0) else (1, unitInterval.secondHalf s)
  continuous_toFun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    intro s hs
    rw [unitInterval.firstHalf_of_ge_half hs.ge, unitInterval.secondHalf_of_le_half hs.le]

private lemma squareTopLeft_zero : squareTopLeft 0 = (0, 0) := by simp [squareTopLeft]

private lemma squareTopLeft_one : squareTopLeft 1 = (1, 1) := by norm_num [squareTopLeft]

private lemma squareBotRight_zero : squareBotRight 0 = (0, 0) := by simp [squareBotRight]

private lemma squareBotRight_one : squareBotRight 1 = (1, 1) := by norm_num [squareBotRight]

private lemma squareTopLeft_homotopicRel_squareBotRight :
    squareTopLeft.HomotopicRel squareBotRight ({0, 1} : Set I) := by
  refine ⟨{
    toFun := fun τs ↦
      (⟨(1 - (τs.1 : ℝ)) * ((squareTopLeft τs.2).1 : ℝ) +
          (τs.1 : ℝ) * ((squareBotRight τs.2).1 : ℝ),
        convex_Icc 0 1 (squareTopLeft τs.2).1.property (squareBotRight τs.2).1.property
          (by unit_interval) τs.1.property.1 (sub_add_cancel 1 (τs.1 : ℝ))⟩,
       ⟨(1 - (τs.1 : ℝ)) * ((squareTopLeft τs.2).2 : ℝ) +
          (τs.1 : ℝ) * ((squareBotRight τs.2).2 : ℝ),
        convex_Icc 0 1 (squareTopLeft τs.2).2.property (squareBotRight τs.2).2.property
          (by unit_interval) τs.1.property.1 (sub_add_cancel 1 (τs.1 : ℝ))⟩)
    continuous_toFun := by fun_prop
    map_zero_left := fun s ↦ by ext <;> simp
    map_one_left := fun s ↦ by ext <;> simp
    prop' := fun τ s hs ↦ by
      rcases hs with rfl | rfl
      · simp [squareTopLeft_zero, squareBotRight_zero]
      · ext <;> simp [squareTopLeft_one, squareBotRight_one] }⟩

private lemma sum_relFaceTerm_eq_zero_of_gt_one {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {d : ℕ} {c : SingularCube Y (d + 3)}
    (hc : FacesBoundaryIn B c)
    (h : ∀ j : Fin (d + 3), 1 < (j : ℕ) → ∀ t : I, (t = 0 ∨ t = 1) →
      range (SingularCube.face j t c) ⊆ B) :
    ∑ j, relFaceTerm b c j = 0 := by
  let N := Fin (d + 1)
  rw [sum_relFaceTerm_eq_sum_zero_one b h]
  have h00 := hc 0 0 (.inl rfl)
  have h01 := hc 0 1 (.inr rfl)
  have h10 := hc 1 0 (.inl rfl)
  have h11 := hc 1 1 (.inr rfl)
  let F00 := toProdCube (SingularCube.face 0 0 c)
  let F01 := toProdCube (SingularCube.face 0 1 c)
  let F10 := toProdCube (SingularCube.face 1 0 c)
  let F11 := toProdCube (SingularCube.face 1 1 c)
  have hm00 : MapsTo F00 (Cube.prodBoundary N) B := mapsTo_toProdCube h00
  have hm01 : MapsTo F01 (Cube.prodBoundary N) B := mapsTo_toProdCube h01
  have hm10 : MapsTo F10 (Cube.prodBoundary N) B := mapsTo_toProdCube h10
  have hm11 : MapsTo F11 (Cube.prodBoundary N) B := mapsTo_toProdCube h11
  have hglue_tl : ∀ w : I^N, F00 (1, w) = F11 (0, w) := by
    intro w
    simp only [F00, F11, toProdCube_apply, SingularCube.face_apply, Fin.insertNth_zero']
    rw [show (1 : Fin (d + 3)) = Fin.succ 0 from rfl, Fin.insertNth_succ_cons, Fin.insertNth_zero']
  have hglue_br : ∀ w : I^N, F10 (1, w) = F01 (0, w) := by
    intro w
    simp only [F10, F01, toProdCube_apply, SingularCube.face_apply, Fin.insertNth_zero']
    rw [show (1 : Fin (d + 3)) = Fin.succ 0 from rfl, Fin.insertNth_succ_cons, Fin.insertNth_zero']
  obtain ⟨Sq⟩ := squareTopLeft_homotopicRel_squareBotRight
  have hcSq_w {u s : I} {w : I^N} (hw : w ∈ Cube.boundary N) :
      c (Fin.cons u (Fin.cons s w)) ∈ B := by
    obtain ⟨r, hr⟩ := hw
    have hj : 1 < ((r.succ.succ : Fin (d + 3)) : ℕ) := by simp
    refine h r.succ.succ hj (w r) hr ?_
    refine ⟨Fin.cons u (Fin.cons s (r.removeNth w)), ?_⟩
    rw [SingularCube.face_apply, Fin.insertNth_succ_cons, Fin.insertNth_succ_cons,
      Fin.insertNth_self_removeNth]
  have h01_ne : (0 : Fin (d + 3)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hhom_sq : (cubeVertTrans F00 F11 hglue_tl).HomotopicWith (cubeVertTrans F10 F01 hglue_br)
      (fun f ↦ MapsTo f (Cube.prodBoundary N) B) := by
    refine ⟨{
      toFun := fun q ↦
        let p := Sq (q.1, q.2.1)
        c (Fin.cons p.1 (Fin.cons p.2 q.2.2))
      continuous_toFun := c.continuous.comp <|
        Continuous.finCons
          (continuous_fst.comp (Sq.continuous.comp (continuous_fst.prodMk
            (continuous_fst.comp continuous_snd))))
          (Continuous.finCons
            (continuous_snd.comp (Sq.continuous.comp (continuous_fst.prodMk
              (continuous_fst.comp continuous_snd))))
            (continuous_snd.comp continuous_snd))
      map_zero_left := fun ⟨s, w⟩ ↦ by
        rw [ContinuousMap.HomotopyWith.apply_zero, cubeVertTrans_def]
        dsimp [squareTopLeft, F00, F11]
        split_ifs with hs
        · simp [unitInterval.firstHalf_def, SingularCube.face_apply]
        · rw [toProdCube_apply, SingularCube.face_apply,
            show (1 : Fin (d + 3)) = Fin.succ 0 from rfl, Fin.insertNth_succ_cons,
            Fin.insertNth_zero', unitInterval.secondHalf_def]
      map_one_left := fun ⟨s, w⟩ ↦ by
        rw [ContinuousMap.HomotopyWith.apply_one, cubeVertTrans_def]
        dsimp [squareBotRight, F10, F01]
        split_ifs with hs
        · rw [toProdCube_apply, SingularCube.face_apply,
            show (1 : Fin (d + 3)) = Fin.succ 0 from rfl, Fin.insertNth_succ_cons,
            Fin.insertNth_zero', unitInterval.firstHalf_def]
        · simp [unitInterval.secondHalf_def, SingularCube.face_apply]
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change c (Fin.cons (Sq (τ, s)).1 (Fin.cons (Sq (τ, s)).2 w)) ∈ B
        rcases Cube.mem_prodBoundary_iff.1 hsw with (rfl | rfl) | hw
        · rw [Sq.eq_fst τ (.inl rfl), squareTopLeft_zero]
          exact hc.apply_mem h01_ne (.inl rfl) (.inl rfl)
        · rw [Sq.eq_fst τ (.inr (mem_singleton 1)), squareTopLeft_one]
          exact hc.apply_mem h01_ne (.inr rfl) (.inr rfl)
        · exact hcSq_w hw }⟩
  have hpair_eq : pairClass b F11 hm11 * pairClass b F00 hm00 =
      pairClass b F01 hm01 * pairClass b F10 hm10 := by
    rw [← pairClass_cubeVertTrans b hm00 hm11 hglue_tl,
      ← pairClass_cubeVertTrans b hm10 hm01 hglue_br]
    exact pairClass_eq_of_homotopicWith
      (mapsTo_cubeVertTrans hm10 hm01 hglue_br) hhom_sq
  have hadd_eq := congrArg Additive.ofMul hpair_eq
  simp only [ofMul_mul] at hadd_eq
  dsimp only [relFaceTerm]
  rw [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    relCubeClass_of_mapsTo b h00, relCubeClass_of_mapsTo b h01,
    relCubeClass_of_mapsTo b h10, relCubeClass_of_mapsTo b h11]
  have : (Additive.ofMul (pairClass b F00 hm00) -
      Additive.ofMul (pairClass b F01 hm01)) +
    -(Additive.ofMul (pairClass b F10 hm10) -
      Additive.ofMul (pairClass b F11 hm11)) =
    (Additive.ofMul (pairClass b F11 hm11) +
      Additive.ofMul (pairClass b F00 hm00)) -
    (Additive.ofMul (pairClass b F01 hm01) +
      Additive.ofMul (pairClass b F10 hm10)) := by abel
  rw [this, hadd_eq, sub_self]

private lemma sum_relFaceTerm_eq_zero_aux {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {d : ℕ} (k : ℕ) (c : SingularCube Y (d + 3)) (hc : FacesBoundaryIn B c)
    (h : ∀ j : Fin (d + 3), k + 1 < (j : ℕ) → ∀ t : I, (t = 0 ∨ t = 1) →
      range (SingularCube.face j t c) ⊆ B) :
    ∑ j, relFaceTerm b c j = 0 := by
  induction k generalizing c with
  | zero =>
    exact sum_relFaceTerm_eq_zero_of_gt_one b hc h
  | succ k ih =>
    by_cases hk : k < d + 1
    swap
    · exact ih c hc fun j hj ↦ absurd j.isLt (by omega)
    let K : Fin (d + 1) := ⟨k, hk⟩
    have hc₁ := hc.comp_capMapI K.succ
    have hc₂ := hc₁.comp_reflectMapI K.succ.succ
    have key := ih _ (hc₂.comp_capMapI K.succ) fun j hj t ht ↦ by
      rcases (show (j : ℕ) = k + 2 ∨ k + 2 < (j : ℕ) by omega) with hj' | hj'
      · obtain rfl : j = K.succ.succ := Fin.ext hj'
        rcases ht with rfl | rfl
        · rw [face_succ_zero_comp_capMapI, face_comp_reflectMapI_self, unitInterval.symm_zero]
          exact range_face_succ_one_comp_capMapI_subset hc K.succ
        · exact range_face_succ_one_comp_capMapI_subset hc₂ K.succ
      · have hja : j ≠ K.succ.castSucc := Fin.ne_of_val_ne (by simp [K]; omega)
        have hjb : j ≠ K.succ.succ := Fin.ne_of_val_ne (by simp [K]; omega)
        rintro _ ⟨y, rfl⟩
        simp only [SingularCube.face_apply, ContinuousMap.comp_apply]
        set z := capMapI K.succ (reflectMapI K.succ.succ
          (capMapI K.succ (j.insertNth (α := fun _ ↦ I) t y)))
        have hz1 : z j = t := by
          dsimp [z]
          rw [capMapI_apply_of_ne K.succ hja hjb, reflectMapI_apply_of_ne hjb,
            capMapI_apply_of_ne K.succ hja hjb, Fin.insertNth_apply_same]
        refine h j hj' t ht ⟨j.removeNth z, ?_⟩
        rw [SingularCube.face_apply, ← hz1, Fin.insertNth_self_removeNth]
    rwa [sum_relFaceTerm_comp_capMapI b hc₂ K, sum_relFaceTerm_comp_reflectMapI b hc₁ K,
      sum_relFaceTerm_comp_capMapI b hc K, neg_eq_zero] at key

/-- **Alternating cubical face relation for `relCubeClass`**: on any singular `(d + 3)`-cube `c`
whose codimension-`2` subfaces lie in a simply connected subspace `B ⊆ Y` (`FacesBoundaryIn B c`),
the alternating sum `∑ j, relFaceTerm b c j` vanishes in
`Additive (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩)`. -/
theorem sum_relFaceTerm_eq_zero {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {d : ℕ} {c : SingularCube Y (d + 3)} (hc : FacesBoundaryIn B c) :
    ∑ j, relFaceTerm b c j = 0 :=
  sum_relFaceTerm_eq_zero_aux b (d + 1) c hc fun j hj ↦ absurd j.isLt (by omega)

/-- Descent of `relCubeClass b ∘ D.endCube` to relative cubical homology over any commutative ring
`R` equipped with a ring isomorphism `toInt : R ≃+* ℤ`. -/
theorem exists_relHomologyClassHom_ring {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (R : Type u) [CommRing R] (toInt : R ≃+* ℤ)
    (D : SubspaceCubeDeformation (range (TopPair.ofSubset B).map) (n + 2 : ℕ)) :
    ∃ φ : ((TopPair.ofSubset B).cubicalChainComplex R).homology (n + 2) →+
        Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩),
      ∀ (c : SingularCube (TopPair.ofSubset B).fst (n + 2))
        (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range (TopPair.ofSubset B).map)),
        φ (((TopPair.ofSubset B).cubicalChainComplex R).homologyπ (n + 2)
          (TopPair.cubicalCycleOfCube R c hc)) =
          Additive.ofMul (relCubeClass b (D.endCube c)) := by
  let M_grp := Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩)
  let instModM : Module R M_grp := Module.compHom M_grp toInt.toRingHom
  let g_chain : NormalizedCubicalChain (TopPair.ofSubset B).fst R (n + 2) →ₗ[R] M_grp :=
    NormalizedCubicalChain.desc (fun c ↦ Additive.ofMul (relCubeClass b c)) fun c hc ↦ by
      rw [relCubeClass_of_isDegenerate b hc, ← one_eq_default, ofMul_one]
  have hg_map : g_chain ∘ₗ NormalizedCubicalChain.map R (TopPair.ofSubset B).map.hom (n + 2) = 0 :=
    NormalizedCubicalChain.linearMap_ext fun c ↦ by
      rw [LinearMap.comp_apply, NormalizedCubicalChain.map_ofCube,
        NormalizedCubicalChain.desc_ofCube, LinearMap.zero_apply]
      have hsub : range ((TopPair.ofSubset B).map.hom.comp c) ⊆ B := by
        rintro _ ⟨z, rfl⟩; exact (c z).property
      rw [relCubeClass_of_range_subset b hsub, ← one_eq_default, ofMul_one]
  let relHom : ((TopPair.ofSubset B).cubicalChainComplex R).X (n + 2) →ₗ[R] M_grp :=
    TopPair.cubicalChainComplexXDesc R g_chain hg_map
  have hrelHom_cube (c : SingularCube (TopPair.ofSubset B).fst (n + 2)) :
      relHom (TopPair.cubicalChainOfCube R c) = Additive.ofMul (relCubeClass b c) :=
    (TopPair.cubicalChainComplexXDesc_cubicalChainOfCube R g_chain hg_map c).trans
      (NormalizedCubicalChain.desc_ofCube _ _ c)
  have hend_cube {m : ℕ} (c : SingularCube (TopPair.ofSubset B).fst m) :
      (D.relEndChainMap R).f m (TopPair.cubicalChainOfCube R c) =
        TopPair.cubicalChainOfCube R (D.endCube c) := by
    rw [TopPair.cubicalChainOfCube_def, TopPair.cubicalChainOfCube_def,
      ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, D.π_relEndChainMap,
      HomologicalComplex.comp_f, ModuleCat.comp_apply]
    congr 1
    rw [normalizedCubicalChainComplexXEquiv_symm_apply, D.endChainMap_f_apply,
      D.endChain_ofCube, normalizedCubicalChainComplexXEquiv_symm_apply]
  have hd_zero : relHom ∘ₗ (((TopPair.ofSubset B).cubicalChainComplex R).d (n + 3) (n + 2)).hom ∘ₗ
      ((D.relEndChainMap R).f (n + 3)).hom = 0 := by
    refine TopPair.cubicalChainComplexX_linearMap_ext fun c ↦ ?_
    have hc : FacesBoundaryIn B (D.endCube c) := by
      intro j t ht z hz
      have hface : SingularCube.face j t (D.endCube c) =
          D.endCube (SingularCube.face j t c) := D.face_endCube c j ht
      have hmem := D.mapsTo_endCube_boundary (m := n + 1)
        (by exact_mod_cast Nat.lt_succ_self (n + 1)) (SingularCube.face j t c) hz
      rw [← hface] at hmem
      exact TopPair.range_ofSubset_map.subset hmem
    change relHom (((TopPair.ofSubset B).cubicalChainComplex R).d (n + 3) (n + 2)
      ((D.relEndChainMap R).f (n + 3) (TopPair.cubicalChainOfCube R c))) = 0
    rw [hend_cube c, TopPair.d_cubicalChainOfCube_eq_sum, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_relFaceTerm_eq_zero b hc)
    let u_diff := TopPair.cubicalChainOfCube R (SingularCube.face j 0 (D.endCube c)) -
      TopPair.cubicalChainOfCube R (SingularCube.face j 1 (D.endCube c))
    have hu : relHom u_diff =
        Additive.ofMul (relCubeClass b (SingularCube.face j 0 (D.endCube c))) -
          Additive.ofMul (relCubeClass b (SingularCube.face j 1 (D.endCube c))) := by
      dsimp [u_diff]
      rw [map_sub, hrelHom_cube, hrelHom_cube]
    have hsmul_chain (s : R) (w : ((TopPair.ofSubset B).cubicalChainComplex R).X (n + 2)) :
        relHom (@HSMul.hSMul R _ _
          (@instHSMul R _
            (@SMulZeroClass.toSMul R _ _
              (@DistribSMul.toSMulZeroClass R _ _
                (@DistribMulAction.toDistribSMul R _ _ _
                  (((TopPair.ofSubset B).cubicalChainComplex R).X
                    (n + 2)).isModule.toDistribMulAction))))
          s w) = toInt s • relHom w := by
      exact LinearMap.map_smul relHom s w
    have hpow : toInt ((-1 : R) ^ (j : ℕ)) = (-1 : ℤ) ^ (j : ℕ) := by
      rw [map_pow, map_neg, _root_.map_one]
    exact (hsmul_chain ((-1 : R) ^ (j : ℕ)) u_diff).trans (by rw [hpow, hu]; rfl)
  let K := (TopPair.ofSubset B).cubicalChainComplex R
  let ψ_cyc : K.cycles (n + 2) →+ M_grp :=
    (relHom ∘ₗ ((D.relEndChainMap R).f (n + 2)).hom).toAddMonoidHom.comp
      (K.iCycles (n + 2)).hom.toAddMonoidHom
  have hker : ∀ x : K.X (n + 3), ψ_cyc (K.toCycles (n + 3) (n + 2) x) = 0 := by
    intro x
    change relHom ((D.relEndChainMap R).f (n + 2)
      (K.iCycles (n + 2) (K.toCycles (n + 3) (n + 2) x))) = 0
    have hi : K.iCycles (n + 2) (K.toCycles (n + 3) (n + 2) x) = K.d (n + 3) (n + 2) x :=
      ConcreteCategory.congr_hom (K.toCycles_i (n + 3) (n + 2)) x
    rw [hi, ← ModuleCat.comp_apply, ← (D.relEndChainMap R).comm (n + 3) (n + 2),
      ModuleCat.comp_apply]
    exact LinearMap.congr_fun hd_zero x
  let kerSub := AddMonoidHom.ker (K.homologyπ (n + 2)).hom.toAddMonoidHom
  have hle : kerSub ≤ AddMonoidHom.ker ψ_cyc := by
    intro z hz
    rw [AddMonoidHom.mem_ker] at hz ⊢
    obtain ⟨x, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff (m := n + 3) (by simp) z).1 hz
    exact hker x
  let qEquiv := QuotientAddGroup.quotientKerEquivOfSurjective
    (K.homologyπ (n + 2)).hom.toAddMonoidHom (K.moduleCat_homologyπ_surjective (n + 2))
  let φ : K.homology (n + 2) →+ M_grp :=
    (QuotientAddGroup.lift kerSub ψ_cyc hle).comp qEquiv.symm.toAddMonoidHom
  refine ⟨φ, fun c hc ↦ ?_⟩
  have hφ : φ (K.homologyπ (n + 2) (TopPair.cubicalCycleOfCube R c hc)) =
      relHom ((D.relEndChainMap R).f (n + 2)
        (K.iCycles (n + 2) (TopPair.cubicalCycleOfCube R c hc))) := by
    change QuotientAddGroup.lift kerSub ψ_cyc hle
      (qEquiv.symm (K.homologyπ (n + 2) (TopPair.cubicalCycleOfCube R c hc))) =
      ψ_cyc (TopPair.cubicalCycleOfCube R c hc)
    have hq : qEquiv.symm (K.homologyπ (n + 2) (TopPair.cubicalCycleOfCube R c hc)) =
        QuotientAddGroup.mk (TopPair.cubicalCycleOfCube R c hc) :=
      qEquiv.symm_apply_eq.2 rfl
    rw [hq]; rfl
  rw [hφ, TopPair.iCycles_cubicalCycleOfCube, hend_cube, hrelHom_cube]

/-- Ring-level injectivity of the relative Hurewicz homomorphism for a simply connected subspace
`B ⊆ Y` in degree `n + 2 ≥ 2` over any commutative ring `R ≃+* ℤ` whose cubical fundamental class on
`cubeBoundaryPair.{u} (n + 2)` matches the singular generator up to a unit `ε : ℤˣ`. -/
theorem injective_hurewicz_ring_aux {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (R : Type u) [CommRing R] (toInt : R ≃+* ℤ)
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩))
    (hcycle : ∃ ε : ℤˣ,
      (TopPair.singularCubicalHomologyIso R (cubeBoundaryPair.{u} (n + 2)) (n + 2)).inv
        (((cubeBoundaryPair.{u} (n + 2)).cubicalChainComplex R).homologyπ (n + 2)
          (cubeBoundaryPairCycle R (n + 1))) =
      (ε : ℤ) • (singularHomologyCubeBoundaryPairIso (ModuleCat.of R R) (n + 2)).inv 1) :
    Function.Injective (fun a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) ↦
      (hurewiczHom (ModuleCat.of R R) n a).hom 1) := by
  let M_grp := Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩)
  have hB : IsPathConnected B := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  obtain ⟨D⟩ := nonempty_subspaceCubeDeformation_of_relHomotopyGroup (n := (n + 2 : ℕ)) h₀
    fun k hk a ↦ (subsingleton_iff_of_joined (N := Fin k)
      (X := ⟨TopPair.ofSubset B, b⟩) (hB.joinedIn _ b.property _ a.property).joined_subtype).1
        (h k (by
          have hk' : k + 1 < n + 2 := by exact_mod_cast hk
          omega))
  have hD_range : SubspaceCubeDeformation (range (TopPair.ofSubset B).map) (n + 2 : ℕ) := by
    rwa [TopPair.range_ofSubset_map]
  obtain ⟨φ, hφ⟩ := exists_relHomologyClassHom_ring b R toInt hD_range
  let K := (TopPair.ofSubset B).cubicalChainComplex R
  obtain ⟨ε, hε⟩ := hcycle
  let MR := ModuleCat.of R R
  have hε_inv : (singularHomologyCubeBoundaryPairIso MR (n + 2)).inv 1 =
      ((ε⁻¹ : ℤˣ) : ℤ) •
        (TopPair.singularCubicalHomologyIso R (cubeBoundaryPair.{u} (n + 2)) (n + 2)).inv
          (((cubeBoundaryPair.{u} (n + 2)).cubicalChainComplex R).homologyπ (n + 2)
            (cubeBoundaryPairCycle R (n + 1))) := by
    have hsmul := congrArg (((ε⁻¹ : ℤˣ) : ℤ) • ·) hε
    dsimp at hsmul
    rw [smul_smul] at hsmul
    have hunit : ((ε⁻¹ : ℤˣ) : ℤ) * (ε : ℤ) = 1 := by exact_mod_cast Units.inv_mul ε
    rw [hunit, one_smul] at hsmul
    exact hsmul.symm
  let hMap : M_grp →+ ↑((TopPair.ofSubset B).singularHomology MR (n + 2) : ModuleCat R) :=
    { toFun := fun a ↦ (hurewiczHom MR n a).hom 1
      map_zero' := by simp
      map_add' := fun a₁ a₂ ↦ by simp }
  let lhsHom := φ.comp
    ((TopPair.singularCubicalHomologyIso R (TopPair.ofSubset B) (n + 2)).hom.hom.toAddMonoidHom.comp
      hMap)
  have hlhs_apply (a : M_grp) : lhsHom a = ((ε⁻¹ : ℤˣ) : ℤ) • a := by
    induction a using Additive.rec with
    | ofMul q =>
      obtain ⟨p, rfl⟩ := mk_surjective q
      let c_p : SingularCube (TopPair.ofSubset B).fst (n + 2) :=
        (p : C(I × (I^(Fin (n + 1))), (TopPair.ofSubset B).fst)).comp
          (cubeSplitHomeomorph (n + 1)).toContinuousMap
      have hc_p : MapsTo c_p (Cube.boundary (Fin (n + 2))) (range (TopPair.ofSubset B).map) :=
        RelGenLoop.mapsTo_comp_cubeSplitHomeomorph p
      have hc_pB : MapsTo c_p (Cube.boundary (Fin (n + 2))) B :=
        fun z hz ↦ TopPair.range_ofSubset_map.subset (hc_p hz)
      have hhur :
          (TopPair.singularCubicalHomologyIso R (TopPair.ofSubset B) (n + 2)).hom
            (hMap (Additive.ofMul (mk p))) =
            ((ε⁻¹ : ℤˣ) : ℤ) •
              K.homologyπ (n + 2) (TopPair.cubicalCycleOfCube R c_p hc_p) := by
        change (TopPair.singularCubicalHomologyIso R (TopPair.ofSubset B) (n + 2)).hom
          ((hurewiczHom MR n (Additive.ofMul (mk p))).hom 1) = _
        rw [hurewiczHom_apply, toMul_ofMul, hurewicz_mk, RelGenLoop.hurewicz_def,
          ModuleCat.comp_apply, hε_inv, map_zsmul, map_zsmul]
        congr 1
        rw [RelGenLoop.toCubeBoundaryPairHom_def]
        have hnat := ConcreteCategory.congr_hom
          (TopPair.singularCubicalHomologyIso_inv_naturality R
            (cubeBoundaryPairHom c_p hc_p) (n + 2))
          (((cubeBoundaryPair.{u} (n + 2)).cubicalChainComplex R).homologyπ (n + 2)
            (cubeBoundaryPairCycle R (n + 1)))
        simp only [ConcreteCategory.comp_apply] at hnat
        rw [← hnat, Iso.inv_hom_id_apply]
        exact homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle R c_p hc_p
      have hφ_cp : φ (K.homologyπ (n + 2) (TopPair.cubicalCycleOfCube R c_p hc_p)) =
          Additive.ofMul (mk p) := by
        rw [hφ c_p hc_p]
        congr 1
        obtain ⟨H⟩ := hD_range.homotopicRel hc_p
        have h_end_apply : ∀ z, hD_range.endCube c_p z = H (1, z) :=
          fun z ↦ (hD_range.endCube_apply c_p z).trans (H.apply_one z).symm
        have h_end_B : MapsTo (hD_range.endCube c_p) (Cube.boundary (Fin (n + 2))) B := by
          intro z hz; rw [h_end_apply z, H.eq_fst 1 hz]; exact hc_pB hz
        rw [relCubeClass_of_mapsTo b h_end_B]
        have hprod_eq : toProdCube c_p = p.val := by
          ext ⟨s, t⟩
          change p.val ((cubeSplitHomeomorph (n + 1))
            ((cubeSplitHomeomorph (n + 1)).symm (s, t))) = p.val (s, t)
          rw [Homeomorph.apply_symm_apply]
        have hhom_prod : (toProdCube (hD_range.endCube c_p)).HomotopicWith p.val
            (fun f ↦ MapsTo f (Cube.prodBoundary (Fin (n + 1))) B) := by
          refine ⟨{
            toFun := fun τst ↦
              H (unitInterval.symm τst.1, (cubeSplitHomeomorph (n + 1)).symm τst.2)
            continuous_toFun := H.continuous.comp
              ((unitInterval.continuous_symm.comp continuous_fst).prodMk
                ((cubeSplitHomeomorph (n + 1)).symm.continuous.comp continuous_snd))
            map_zero_left := fun st ↦ by
              simp only [unitInterval.symm_zero]
              exact (h_end_apply ((cubeSplitHomeomorph (n + 1)).symm st)).symm
            map_one_left := fun st ↦ by
              simp only [unitInterval.symm_one, H.apply_zero]
              exact DFunLike.congr_fun hprod_eq st
            prop' := fun τ st hst ↦ by
              have hbd := cubeSplitHomeomorph_symm_mem_boundary hst
              change H (unitInterval.symm τ, (cubeSplitHomeomorph (n + 1)).symm st) ∈ B
              rw [H.eq_fst _ hbd]
              exact hc_pB hbd }⟩
        exact pairClass_eq_mk_iff.2 hhom_prod
      change φ ((TopPair.singularCubicalHomologyIso R (TopPair.ofSubset B) (n + 2)).hom
        (hMap (Additive.ofMul (mk p)))) = _
      rw [hhur, map_zsmul, hφ_cp]
  intro x y hxy
  have hmap_eq : hMap x = hMap y := hxy
  have h1 : lhsHom x = lhsHom y := by
    change φ ((TopPair.singularCubicalHomologyIso R (TopPair.ofSubset B) (n + 2)).hom (hMap x)) =
      φ ((TopPair.singularCubicalHomologyIso R (TopPair.ofSubset B) (n + 2)).hom (hMap y))
    rw [hmap_eq]
  rw [hlhs_apply, hlhs_apply] at h1
  have h2 : (ε : ℤ) • (((ε⁻¹ : ℤˣ) : ℤ) • x) = (ε : ℤ) • (((ε⁻¹ : ℤˣ) : ℤ) • y) :=
    congrArg ((ε : ℤ) • ·) h1
  have hunit : (ε : ℤ) * ((ε⁻¹ : ℤˣ) : ℤ) = 1 := by exact_mod_cast Units.mul_inv ε
  rwa [← mul_smul, ← mul_smul, hunit, one_smul, one_smul] at h2

end TauCeti.RelHomotopyGroup

end
