module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenHierarchy

/-!
# Jensen's Rudimentary Basis and the $S_\nu$-Hierarchy

Develops a finite binary rudimentary basis $B_0, \dots, B_{16}$ over `ZFSet.{u}`, proves the
Rudimentary Basis Theorem (every transitive set containing $\emptyset$ and closed under
$B_0, \dots, B_{16}$ is `ZFSet.IsRudClosedSet`), and builds the simultaneous transfinite
hierarchy $(S_\nu, <_\nu)_{\nu \in \mathrm{On}}$ with $S_{\omega \cdot \alpha} = J_\alpha$ and
canonical well-order $<_\nu$ on $S_\nu$ in which every earlier stage is an initial segment.

## Main declarations
* `ZFSet.zfDom`, `ZFSet.zfRan`, `ZFSet.zfSwap`, `ZFSet.zfFstRel`, `ZFSet.zfSndRel`,
  `ZFSet.zfRelComp`, `ZFSet.zfFlat`, `ZFSet.zfImg`, `ZFSet.zfFiberGraph`, `ZFSet.basisOp`,
  `ZFSet.basisStep`, `ZFSet.sNextOrder`.
* `ZFSet.isTransitive_basisStep`, `ZFSet.isRudimentary_basisStep`,
  `ZFSet.isRudClosedSet_of_closed_basisOp`.
* `ZFSet.sStage`, `ZFSet.sOrder`, `ZFSet.sOrdSeq`, `ZFSet.sStage_omega0_mul`,
  `ZFSet.isTransitive_sStage`, `ZFSet.sStage_mem_of_lt`, `ZFSet.sStage_subset_of_le`,
  `ZFSet.isWellOrder_sOrder`, `ZFSet.sStage_initSeg_sOrder`, `ZFSet.sStage_nat_mem_jensen_one`.
-/

@[expose] public section

universe u

open Cardinal Order Ordinal

namespace ZFSet

/-! ### 1. Rudimentary Relation Operations and Binary Basis -/

/-- Domain of a set of Kuratowski pairs: `{x | ∃ y, pair x y ∈ a}`. -/
noncomputable def zfDom (a : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ p : a, ⋃ x : ⋃₀ p.val, ⋃ y : ⋃₀ p.val, rudGuard (rudEqInd p.val (pair x.val y.val)) x.val

/-- Range of a set of Kuratowski pairs: `{y | ∃ x, pair x y ∈ a}`. -/
noncomputable def zfRan (a : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ p : a, ⋃ x : ⋃₀ p.val, ⋃ y : ⋃₀ p.val, rudGuard (rudEqInd p.val (pair x.val y.val)) y.val

/-- Converse of a set of Kuratowski pairs: `{pair y x | pair x y ∈ a}`. -/
noncomputable def zfSwap (a : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ p : a, ⋃ x : ⋃₀ p.val, ⋃ y : ⋃₀ p.val, rudGuard (rudEqInd p.val (pair x.val y.val))
      (pair y.val x.val)

/-- First-projection graph on pairs in `a`: `{pair (pair x y) x | pair x y ∈ a}`. -/
noncomputable def zfFstRel (a : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ p : a, ⋃ x : ⋃₀ p.val, ⋃ y : ⋃₀ p.val, rudGuard (rudEqInd p.val (pair x.val y.val))
      (pair p.val x.val)

/-- Second-projection graph on pairs in `a`: `{pair (pair x y) y | pair x y ∈ a}`. -/
noncomputable def zfSndRel (a : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ p : a, ⋃ x : ⋃₀ p.val, ⋃ y : ⋃₀ p.val, rudGuard (rudEqInd p.val (pair x.val y.val))
      (pair p.val y.val)

/-- Relational composition: `{pair x z | ∃ y, pair x y ∈ a ∧ pair y z ∈ b}`. -/
noncomputable def zfRelComp (a b : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ p : a, ⋃ q : b, ⋃ x : ⋃₀ p.val, ⋃ y : ⋃₀ p.val, ⋃ z : ⋃₀ q.val,
    rudGuard (rudEqInd p.val (pair x.val y.val) ∩ rudEqInd q.val (pair y.val z.val))
        (pair x.val z.val)

/-- Membership flattening: `{pair x w | ∃ y, pair x y ∈ a ∧ w ∈ y}`. -/
noncomputable def zfFlat (a : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ p : a, ⋃ x : ⋃₀ p.val, ⋃ y : ⋃₀ p.val, ⋃ w : y.val,
    rudGuard (rudEqInd p.val (pair x.val y.val)) (pair x.val w.val)

/-- Single-point image fiber `a '' {b}`: `{y | pair b y ∈ a}`. -/
noncomputable def zfImg (a b : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ p : a, ⋃ y : ⋃₀ p.val, rudGuard (rudEqInd p.val (pair b y.val)) y.val

/-- Indexed fiber graph: `{pair x (b '' {x}) | x ∈ a}`. -/
noncomputable def zfFiberGraph (a b : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ x : a, ({pair x.val (zfImg b x.val)} : ZFSet.{u})

private lemma left_mem_sUnion_pair (x y : ZFSet.{u}) : x ∈ ⋃₀ pair x y :=
  mem_sUnion.mpr ⟨{x}, by simp [pair], mem_singleton.mpr rfl⟩

private lemma right_mem_sUnion_pair (x y : ZFSet.{u}) : y ∈ ⋃₀ pair x y :=
  mem_sUnion.mpr ⟨{x, y}, by simp [pair], by simp⟩

private lemma mem_rudGuard_eq {a b c w : ZFSet.{u}} :
    w ∈ rudGuard (rudEqInd a b) c ↔ a = b ∧ w = c := by
  by_cases h : a = b
  · subst h; simp
  · simp [h]

private lemma mem_rudGuard_eq_inter {a₁ b₁ a₂ b₂ c w : ZFSet.{u}} :
    w ∈ rudGuard (rudEqInd a₁ b₁ ∩ rudEqInd a₂ b₂) c ↔ a₁ = b₁ ∧ a₂ = b₂ ∧ w = c := by
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
  · subst h1; subst h2; simp
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

@[simp, grind =] theorem mem_zfDom_iff {a x : ZFSet.{u}} :
    x ∈ zfDom a ↔ ∃ y : ZFSet.{u}, pair x y ∈ a := by
  simp only [zfDom, mem_iUnion, mem_rudGuard_eq]
  refine ⟨fun ⟨p, x', y', hp, hxx'⟩ ↦ ⟨y'.val, hxx' ▸ hp ▸ p.property⟩, fun ⟨y, hxy⟩ ↦
    ⟨⟨pair x y, hxy⟩, ⟨x, left_mem_sUnion_pair x y⟩, ⟨y, right_mem_sUnion_pair x y⟩, rfl, rfl⟩⟩

@[simp, grind =] theorem mem_zfRan_iff {a y : ZFSet.{u}} :
    y ∈ zfRan a ↔ ∃ x : ZFSet.{u}, pair x y ∈ a := by
  simp only [zfRan, mem_iUnion, mem_rudGuard_eq]
  refine ⟨fun ⟨p, x', y', hp, hyy'⟩ ↦ ⟨x'.val, hyy' ▸ hp ▸ p.property⟩, fun ⟨x, hxy⟩ ↦
    ⟨⟨pair x y, hxy⟩, ⟨x, left_mem_sUnion_pair x y⟩, ⟨y, right_mem_sUnion_pair x y⟩, rfl, rfl⟩⟩

@[simp, grind =] theorem mem_zfSwap_iff {a z : ZFSet.{u}} :
    z ∈ zfSwap a ↔ ∃ x y : ZFSet.{u}, pair x y ∈ a ∧ z = pair y x := by
  simp only [zfSwap, mem_iUnion, mem_rudGuard_eq]
  refine ⟨fun ⟨p, x, y, hp, hz⟩ ↦ ⟨x.val, y.val, hp ▸ p.property, hz⟩, fun ⟨x, y, hxy, hz⟩ ↦
    ⟨⟨pair x y, hxy⟩, ⟨x, left_mem_sUnion_pair x y⟩, ⟨y, right_mem_sUnion_pair x y⟩, rfl, hz⟩⟩

@[simp, grind =] theorem mem_zfFstRel_iff {a z : ZFSet.{u}} :
    z ∈ zfFstRel a ↔ ∃ x y : ZFSet.{u}, pair x y ∈ a ∧ z = pair (pair x y) x := by
  simp only [zfFstRel, mem_iUnion, mem_rudGuard_eq]
  refine ⟨fun ⟨p, x, y, hp, hz⟩ ↦ ⟨x.val, y.val, hp ▸ p.property, hp ▸ hz⟩, fun ⟨x, y, hxy, hz⟩ ↦
    ⟨⟨pair x y, hxy⟩, ⟨x, left_mem_sUnion_pair x y⟩, ⟨y, right_mem_sUnion_pair x y⟩, rfl, hz⟩⟩

@[simp, grind =] theorem mem_zfSndRel_iff {a z : ZFSet.{u}} :
    z ∈ zfSndRel a ↔ ∃ x y : ZFSet.{u}, pair x y ∈ a ∧ z = pair (pair x y) y := by
  simp only [zfSndRel, mem_iUnion, mem_rudGuard_eq]
  refine ⟨fun ⟨p, x, y, hp, hz⟩ ↦ ⟨x.val, y.val, hp ▸ p.property, hp ▸ hz⟩, fun ⟨x, y, hxy, hz⟩ ↦
    ⟨⟨pair x y, hxy⟩, ⟨x, left_mem_sUnion_pair x y⟩, ⟨y, right_mem_sUnion_pair x y⟩, rfl, hz⟩⟩

@[simp, grind =] theorem mem_zfRelComp_iff {a b w : ZFSet.{u}} :
    w ∈ zfRelComp a b ↔ ∃ x y z : ZFSet.{u}, pair x y ∈ a ∧ pair y z ∈ b ∧ w = pair x z := by
  simp only [zfRelComp, mem_iUnion, mem_rudGuard_eq_inter]
  refine ⟨fun ⟨p, q, x, y, z, hp, hq, hw⟩ ↦ ⟨x.val, y.val, z.val, hp ▸ p.property, hq ▸
      q.property, hw⟩,
    fun ⟨x, y, z, hxy, hyz, hw⟩ ↦
      ⟨⟨pair x y, hxy⟩, ⟨pair y z, hyz⟩, ⟨x, left_mem_sUnion_pair x y⟩,
        ⟨y, right_mem_sUnion_pair x y⟩, ⟨z, right_mem_sUnion_pair y z⟩, rfl, rfl, hw⟩⟩

@[simp, grind =] theorem mem_zfFlat_iff {a z : ZFSet.{u}} :
    z ∈ zfFlat a ↔ ∃ x y w : ZFSet.{u}, pair x y ∈ a ∧ w ∈ y ∧ z = pair x w := by
  simp only [zfFlat, mem_iUnion, mem_rudGuard_eq]
  refine ⟨fun ⟨p, x, y, w, hp, hz⟩ ↦ ⟨x.val, y.val, w.val, hp ▸ p.property, w.property, hz⟩,
    fun ⟨x, y, w, hxy, hwy, hz⟩ ↦
      ⟨⟨pair x y, hxy⟩, ⟨x, left_mem_sUnion_pair x y⟩, ⟨y, right_mem_sUnion_pair x y⟩,
        ⟨w, hwy⟩, rfl, hz⟩⟩

@[simp, grind =] theorem mem_zfImg_iff {a b y : ZFSet.{u}} :
    y ∈ zfImg a b ↔ pair b y ∈ a := by
  simp only [zfImg, mem_iUnion, mem_rudGuard_eq]
  refine ⟨fun ⟨p, y', hp, hy⟩ ↦ hy ▸ hp ▸ p.property, fun hby ↦
    ⟨⟨pair b y, hby⟩, ⟨y, right_mem_sUnion_pair b y⟩, rfl, rfl⟩⟩

@[simp, grind =] theorem mem_zfFiberGraph_iff {a b z : ZFSet.{u}} :
    z ∈ zfFiberGraph a b ↔ ∃ x ∈ a, z = pair x (zfImg b x) := by
  simp only [zfFiberGraph, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, x.property, hx⟩, fun ⟨x, hx, hz⟩ ↦ ⟨⟨x, hx⟩, hz⟩⟩

/-- Jensen's 17 binary rudimentary basis operations (yielding a directly transitive step). -/
noncomputable def basisOp (i : Fin 17) (a b : ZFSet.{u}) : ZFSet.{u} :=
  match i.val with
  | 0 => {a, b}
  | 1 => pair a b
  | 2 => a \ b
  | 3 => a ∪ b
  | 4 => ⋃₀ a
  | 5 => prod a b
  | 6 => zfDom a
  | 7 => zfRan a
  | 8 => zfSwap a
  | 9 => zfFstRel a
  | 10 => zfSndRel a
  | 11 => zfRelComp a b
  | 12 => zfFlat a
  | 13 => zfImg a b
  | 14 => {b, zfImg a b}
  | 15 => pair b (zfImg a b)
  | _ => zfFiberGraph a b

/-- Definitional unfolding of `ZFSet.basisOp`. -/
theorem basisOp_def (i : Fin 17) (a b : ZFSet.{u}) :
    basisOp i a b = match i.val with
      | 0 => {a, b} | 1 => pair a b | 2 => a \ b | 3 => a ∪ b | 4 => ⋃₀ a
      | 5 => prod a b | 6 => zfDom a | 7 => zfRan a | 8 => zfSwap a
      | 9 => zfFstRel a | 10 => zfSndRel a | 11 => zfRelComp a b | 12 => zfFlat a
      | 13 => zfImg a b | 14 => {b, zfImg a b} | 15 => pair b (zfImg a b)
      | _ => zfFiberGraph a b := rfl

/-- Single-step transitive rudimentary closure operator `basisStep u = u ∪ ⋃_{i<17} B_i[u × u]`. -/
noncomputable def basisStep (u : ZFSet.{u}) : ZFSet.{u} :=
  u ∪ ⋃ i : Fin 17, ⋃ a : u, ⋃ b : u, ({basisOp i a.val b.val} : ZFSet.{u})

/-- Definitional unfolding of `ZFSet.basisStep`. -/
theorem basisStep_def (u : ZFSet.{u}) :
    basisStep u = u ∪ ⋃ i : Fin 17, ⋃ a : u, ⋃ b : u, ({basisOp i a.val b.val} : ZFSet.{u}) := rfl

@[simp, grind =] theorem mem_basisStep_iff {u x : ZFSet.{u}} :
    x ∈ basisStep u ↔ x ∈ u ∨ ∃ i : Fin 17, ∃ a ∈ u, ∃ b ∈ u, x = basisOp i a b := by
  simp only [basisStep_def, mem_union, mem_iUnion, mem_singleton]
  exact or_congr_right
    ⟨fun ⟨i, a, b, h⟩ ↦ ⟨i, a.val, a.property, b.val, b.property, h⟩,
      fun ⟨i, a, ha, b, hb, h⟩ ↦ ⟨i, ⟨a, ha⟩, ⟨b, hb⟩, h⟩⟩

theorem subset_basisStep (u : ZFSet.{u}) : u ⊆ basisStep u :=
  fun _ hx ↦ mem_basisStep_iff.mpr (Or.inl hx)

theorem basisOp_mem_basisStep {u a b : ZFSet.{u}} (i : Fin 17) (ha : a ∈ u) (hb : b ∈ u) :
    basisOp i a b ∈ basisStep u :=
  mem_basisStep_iff.mpr (Or.inr ⟨i, a, ha, b, hb, rfl⟩)

private lemma mem_trans_of_pair_mem {u x y : ZFSet.{u}} (hu : u.IsTransitive)
    (hxy : pair x y ∈ u) : x ∈ u ∧ y ∈ u := by
  have hx1 : ({x} : ZFSet.{u}) ∈ u := hu.mem_trans (by simp [pair]) hxy
  have hxy1 : ({x, y} : ZFSet.{u}) ∈ u := hu.mem_trans (by simp [pair]) hxy
  exact ⟨hu.mem_trans (mem_singleton.mpr rfl) hx1, hu.mem_trans (by simp) hxy1⟩

/-- If `u` is transitive, then `basisStep u` is transitive. -/
theorem isTransitive_basisStep {u : ZFSet.{u}} (hu : u.IsTransitive) :
    (basisStep u).IsTransitive := by
  intro z hz w hw
  rcases mem_basisStep_iff.mp hz with hzu | ⟨⟨i, hi⟩, a, ha, b, hb, rfl⟩
  · exact subset_basisStep u (hu.mem_trans hw hzu)
  · match i with
    | 0 =>
      rcases mem_insert_iff.mp hw with rfl | hw
      · exact subset_basisStep u ha
      · exact subset_basisStep u (mem_singleton.mp hw ▸ hb)
    | 1 =>
      simp only [basisOp, pair, mem_insert_iff, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_basisStep_iff.mpr (Or.inr ⟨0, a, ha, a, ha, by simp [basisOp]⟩)
      · exact basisOp_mem_basisStep 0 ha hb
    | 2 => exact subset_basisStep u (hu.mem_trans (mem_sdiff.mp hw).1 ha)
    | 3 =>
      rcases mem_union.mp hw with hwa | hwb
      · exact subset_basisStep u (hu.mem_trans hwa ha)
      · exact subset_basisStep u (hu.mem_trans hwb hb)
    | 4 =>
      obtain ⟨y, hya, hwy⟩ := mem_sUnion.mp hw
      exact subset_basisStep u (hu.mem_trans hwy (hu.mem_trans hya ha))
    | 5 =>
      obtain ⟨x, hxa, y, hyb, rfl⟩ := mem_prod.mp hw
      exact basisOp_mem_basisStep 1 (hu.mem_trans hxa ha) (hu.mem_trans hyb hb)
    | 6 =>
      obtain ⟨y, hxy⟩ := mem_zfDom_iff.mp hw
      exact subset_basisStep u (mem_trans_of_pair_mem hu (hu.mem_trans hxy ha)).1
    | 7 =>
      obtain ⟨x, hxy⟩ := mem_zfRan_iff.mp hw
      exact subset_basisStep u (mem_trans_of_pair_mem hu (hu.mem_trans hxy ha)).2
    | 8 =>
      obtain ⟨x, y, hxy, rfl⟩ := mem_zfSwap_iff.mp hw
      obtain ⟨hx, hy⟩ := mem_trans_of_pair_mem hu (hu.mem_trans hxy ha)
      exact basisOp_mem_basisStep 1 hy hx
    | 9 =>
      obtain ⟨x, y, hxy, rfl⟩ := mem_zfFstRel_iff.mp hw
      have hp := hu.mem_trans hxy ha
      exact basisOp_mem_basisStep 1 hp (mem_trans_of_pair_mem hu hp).1
    | 10 =>
      obtain ⟨x, y, hxy, rfl⟩ := mem_zfSndRel_iff.mp hw
      have hp := hu.mem_trans hxy ha
      exact basisOp_mem_basisStep 1 hp (mem_trans_of_pair_mem hu hp).2
    | 11 =>
      obtain ⟨x, y, z', hxy, hyz, rfl⟩ := mem_zfRelComp_iff.mp hw
      exact basisOp_mem_basisStep 1
        (mem_trans_of_pair_mem hu (hu.mem_trans hxy ha)).1
        (mem_trans_of_pair_mem hu (hu.mem_trans hyz hb)).2
    | 12 =>
      obtain ⟨x, y, w', hxy, hwy, rfl⟩ := mem_zfFlat_iff.mp hw
      obtain ⟨hx, hy⟩ := mem_trans_of_pair_mem hu (hu.mem_trans hxy ha)
      exact basisOp_mem_basisStep 1 hx (hu.mem_trans hwy hy)
    | 13 =>
      exact subset_basisStep u (mem_trans_of_pair_mem hu (hu.mem_trans (mem_zfImg_iff.mp hw) ha)).2
    | 14 =>
      rcases mem_insert_iff.mp hw with rfl | hw
      · exact subset_basisStep u hb
      · exact mem_singleton.mp hw ▸ basisOp_mem_basisStep 13 ha hb
    | 15 =>
      simp only [basisOp, pair, mem_insert_iff, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_basisStep_iff.mpr (Or.inr ⟨0, b, hb, b, hb, by simp [basisOp]⟩)
      · exact basisOp_mem_basisStep 14 ha hb
    | 16 =>
      obtain ⟨x, hxa, rfl⟩ := mem_zfFiberGraph_iff.mp hw
      exact basisOp_mem_basisStep 15 hb (hu.mem_trans hxa ha)
    | _ + 17 => omega

/-! ### 2. Rudimentarity of Basis Operations and `basisStep` -/

private lemma IsRudimentary.comp2 {n : ℕ}
    {G : (Fin 2 → ZFSet.{u}) → ZFSet.{u}}
    {A B : (Fin n → ZFSet.{u}) → ZFSet.{u}}
    (hG : IsRudimentary G) (hA : IsRudimentary A) (hB : IsRudimentary B) :
    IsRudimentary (fun xs ↦ G ![A xs, B xs]) := by
  have h := hG.comp (Hs := ![A, B]) (Fin.forall_fin_two.mpr ⟨hA, hB⟩)
  exact h.congr fun xs ↦ congrArg G (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma IsRudimentary.biUnion_apply {n : ℕ}
    {B : (Fin n → ZFSet.{u}) → ZFSet.{u}}
    {G : (Fin (n + 1) → ZFSet.{u}) → ZFSet.{u}}
    (hB : IsRudimentary B) (hG : IsRudimentary G) :
    IsRudimentary (fun xs ↦ ⋃ z : B xs, G (Fin.cons z.val xs)) := by
  let Hs : Fin (n + 1) → (Fin n → ZFSet.{u}) → ZFSet.{u} :=
    Fin.cons B (fun i xs ↦ xs i)
  have h1 := hG.biUnion.comp (Hs := Hs) (Fin.cases hB fun i ↦ IsRudimentary.proj i)
  refine h1.congr fun xs ↦ ?_
  have hEq : (fun j : Fin (n + 1) ↦ Hs j xs) = Fin.cons (B xs) xs :=
    funext (Fin.cases rfl fun _ ↦ rfl)
  simp only [hEq, Fin.cons_comp_succ]; rfl

private lemma IsRudimentary.rudGuard_apply {n : ℕ}
    {I Z : (Fin n → ZFSet.{u}) → ZFSet.{u}}
    (hI : IsRudimentary I) (hZ : IsRudimentary Z) :
    IsRudimentary (fun xs ↦ rudGuard (I xs) (Z xs)) :=
  (isRudimentary_rudGuard.comp2 hI hZ).congr fun _ ↦ rfl

private lemma IsRudimentary.rudEqInd_apply {n : ℕ}
    {A B : (Fin n → ZFSet.{u}) → ZFSet.{u}}
    (hA : IsRudimentary A) (hB : IsRudimentary B) :
    IsRudimentary (fun xs ↦ rudEqInd (A xs) (B xs)) :=
  (isRudimentary_rudEqInd.comp2 hA hB).congr fun _ ↦ rfl

private lemma isRudimentary_unary_pair_scan
    (F : (Fin 4 → ZFSet.{u}) → ZFSet.{u}) (hF : IsRudimentary F) :
    IsRudimentary (fun xs : Fin 2 → ZFSet.{u} ↦
      ⋃ p : xs 0, ⋃ x : ⋃₀ p.val, ⋃ y : ⋃₀ p.val,
        rudGuard (rudEqInd p.val (pair x.val y.val)) (F ![y.val, x.val, p.val, xs 0])) := by
  have hF' : IsRudimentary (fun us : Fin 5 → ZFSet.{u} ↦ F ![us 0, us 1, us 2, us 3]) :=
    (hF.reindex ![0, 1, 2, 3]).congr fun us ↦ congrArg F <|
      funext fun ⟨j, hj⟩ ↦ by match j with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
  have hinner : IsRudimentary (fun us : Fin 5 → ZFSet.{u} ↦
      rudGuard (rudEqInd (us 2) (pair (us 1) (us 0))) (F ![us 0, us 1, us 2, us 3])) :=
    ((IsRudimentary.proj 2).rudEqInd_apply
        ((IsRudimentary.proj 1).pair (IsRudimentary.proj 0))).rudGuard_apply hF'
  have hy : IsRudimentary (fun us : Fin 4 → ZFSet.{u} ↦
      ⋃ y : ⋃₀ (us 1), rudGuard (rudEqInd (us 1) (pair (us 0) y.val))
        (F ![y.val, us 0, us 1, us 2])) :=
    ((IsRudimentary.proj 1).sUnion).biUnion_apply hinner
  have hx : IsRudimentary (fun us : Fin 3 → ZFSet.{u} ↦
      ⋃ x : ⋃₀ (us 0), ⋃ y : ⋃₀ (us 0), rudGuard (rudEqInd (us 0) (pair x.val y.val))
        (F ![y.val, x.val, us 0, us 1])) :=
    ((IsRudimentary.proj 0).sUnion).biUnion_apply hy
  exact (IsRudimentary.proj 0).biUnion_apply hx

private lemma isRudimentary_zfImg_bin :
    IsRudimentary (fun xs : Fin 2 → ZFSet.{u} ↦ zfImg (xs 0) (xs 1)) := by
  have h1 : IsRudimentary (fun us : Fin 4 → ZFSet.{u} ↦
      rudGuard (rudEqInd (us 1) (pair (us 3) (us 0))) (us 0)) :=
    ((IsRudimentary.proj 1).rudEqInd_apply
      ((IsRudimentary.proj 3).pair (IsRudimentary.proj 0))).rudGuard_apply (IsRudimentary.proj 0)
  have h2 : IsRudimentary (fun us : Fin 3 → ZFSet.{u} ↦
      ⋃ y : ⋃₀ (us 0), rudGuard (rudEqInd (us 0) (pair (us 2) y.val)) y.val) :=
    ((IsRudimentary.proj 0).sUnion).biUnion_apply h1
  exact ((IsRudimentary.proj 0).biUnion_apply h2).congr fun _ ↦ rfl

private lemma isRudimentary_zfRelComp_bin :
    IsRudimentary (fun xs : Fin 2 → ZFSet.{u} ↦ zfRelComp (xs 0) (xs 1)) := by
  have h0 : IsRudimentary (fun us : Fin 7 → ZFSet.{u} ↦
      rudGuard (rudEqInd (us 4) (pair (us 2) (us 1)) ∩ rudEqInd (us 3) (pair (us 1) (us 0)))
        (pair (us 2) (us 0))) := by
    have he1 := (IsRudimentary.proj (n := 7) 4).rudEqInd_apply
      ((IsRudimentary.proj 2).pair (IsRudimentary.proj 1))
    have he2 := (IsRudimentary.proj (n := 7) 3).rudEqInd_apply
      ((IsRudimentary.proj 1).pair (IsRudimentary.proj 0))
    exact (he1.inter he2).rudGuard_apply ((IsRudimentary.proj 2).pair (IsRudimentary.proj 0))
  have h1 := ((IsRudimentary.proj (n := 6) 2).sUnion).biUnion_apply h0
  have h2 := ((IsRudimentary.proj (n := 5) 2).sUnion).biUnion_apply h1
  have h3 := ((IsRudimentary.proj (n := 4) 1).sUnion).biUnion_apply h2
  have h4 := (IsRudimentary.proj (n := 3) 2).biUnion_apply h3
  exact ((IsRudimentary.proj (n := 2) 0).biUnion_apply h4).congr fun _ ↦ rfl

private lemma isRudimentary_zfFlat_bin :
    IsRudimentary (fun xs : Fin 2 → ZFSet.{u} ↦ zfFlat (xs 0)) := by
  have h0 : IsRudimentary (fun us : Fin 6 → ZFSet.{u} ↦
      rudGuard (rudEqInd (us 3) (pair (us 2) (us 1))) (pair (us 2) (us 0))) :=
    ((IsRudimentary.proj 3).rudEqInd_apply
      ((IsRudimentary.proj 2).pair (IsRudimentary.proj 1))).rudGuard_apply
      ((IsRudimentary.proj 2).pair (IsRudimentary.proj 0))
  have h1 := (IsRudimentary.proj (n := 5) 0).biUnion_apply h0
  have h2 := ((IsRudimentary.proj (n := 4) 1).sUnion).biUnion_apply h1
  have h3 := ((IsRudimentary.proj (n := 3) 0).sUnion).biUnion_apply h2
  exact ((IsRudimentary.proj (n := 2) 0).biUnion_apply h3).congr fun _ ↦ rfl

/-- Each of the 17 binary basis operations is rudimentary. -/
theorem isRudimentary_basisOp (i : Fin 17) :
    IsRudimentary (fun xs : Fin 2 → ZFSet.{u} ↦ basisOp i (xs 0) (xs 1)) := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact (IsRudimentary.proj 0).upair (IsRudimentary.proj 1)
  | 1 => exact isRudimentary_pair
  | 2 => exact (IsRudimentary.proj 0).sdiff (IsRudimentary.proj 1)
  | 3 => exact isRudimentary_union
  | 4 => exact (IsRudimentary.proj 0).sUnion
  | 5 => exact isRudimentary_prod
  | 6 =>
    exact (isRudimentary_unary_pair_scan (fun us ↦ us 1) (IsRudimentary.proj 1)).congr fun _ ↦ rfl
  | 7 =>
    exact (isRudimentary_unary_pair_scan (fun us ↦ us 0) (IsRudimentary.proj 0)).congr fun _ ↦ rfl
  | 8 =>
    exact (isRudimentary_unary_pair_scan (fun us ↦ pair (us 0) (us 1))
      ((IsRudimentary.proj 0).pair (IsRudimentary.proj 1))).congr fun _ ↦ rfl
  | 9 =>
    exact (isRudimentary_unary_pair_scan (fun us ↦ pair (us 2) (us 1))
      ((IsRudimentary.proj 2).pair (IsRudimentary.proj 1))).congr fun _ ↦ rfl
  | 10 =>
    exact (isRudimentary_unary_pair_scan (fun us ↦ pair (us 2) (us 0))
      ((IsRudimentary.proj 2).pair (IsRudimentary.proj 0))).congr fun _ ↦ rfl
  | 11 => exact isRudimentary_zfRelComp_bin
  | 12 => exact isRudimentary_zfFlat_bin
  | 13 => exact isRudimentary_zfImg_bin
  | 14 => exact (IsRudimentary.proj 1).upair isRudimentary_zfImg_bin
  | 15 => exact (IsRudimentary.proj 1).pair isRudimentary_zfImg_bin
  | 16 =>
    have hstep : IsRudimentary (fun us : Fin 3 → ZFSet.{u} ↦
        ({pair (us 0) (zfImg (us 2) (us 0))} : ZFSet.{u})) :=
      ((IsRudimentary.proj 0).pair
        (isRudimentary_zfImg_bin.comp2 (IsRudimentary.proj 2) (IsRudimentary.proj 0))).singleton
    exact ((IsRudimentary.proj 0).biUnion_apply hstep).congr fun _ ↦ rfl
  | _ + 17 => omega

/-- The single-step operator `basisStep` is unary rudimentary. -/
theorem isRudimentary_basisStep :
    IsRudimentary (fun xs : Fin 1 → ZFSet.{u} ↦ basisStep (xs 0)) := by
  have hOp : ∀ i : Fin 17, IsRudimentary (fun xs : Fin 1 → ZFSet.{u} ↦
      ⋃ a : xs 0, ⋃ b : xs 0, ({basisOp i a.val b.val} : ZFSet.{u})) := fun i ↦ by
    have h0 : IsRudimentary (fun us : Fin 3 → ZFSet.{u} ↦
        ({basisOp i (us 1) (us 0)} : ZFSet.{u})) :=
      ((isRudimentary_basisOp i).comp2 (IsRudimentary.proj 1) (IsRudimentary.proj 0)).singleton
    have h1 := (IsRudimentary.proj (n := 2) 1).biUnion_apply h0
    exact (IsRudimentary.proj (n := 1) 0).biUnion_apply h1
  have hFin : ∀ k : ℕ, (hk : k ≤ 17) → IsRudimentary (fun xs : Fin 1 → ZFSet.{u} ↦
      ⋃ i : Fin k, ⋃ a : xs 0, ⋃ b : xs 0,
          ({basisOp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ a.val b.val} :
        ZFSet.{u})) := fun k ↦ by
    induction k with
    | zero =>
      intro _
      refine IsRudimentary.constEmpty.congr fun xs ↦ ?_
      ext z; simp
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hlast := hOp ⟨k, hk⟩
      refine (hprev.union hlast).congr fun xs ↦ ?_
      ext z
      simp only [mem_union, mem_iUnion, mem_singleton]
      constructor
      · rintro (⟨i, a, b, h⟩ | ⟨a, b, h⟩)
        · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, a, b, h⟩
        · exact ⟨⟨k, Nat.lt_succ_self k⟩, a, b, h⟩
      · rintro ⟨i, a, b, h⟩
        by_cases hik : i.val < k
        · exact Or.inl ⟨⟨i.val, hik⟩, a, b, h⟩
        · have heq : i.val = k := by omega
          exact Or.inr ⟨a, b, by simpa [heq] using h⟩
  refine ((IsRudimentary.proj 0).union (hFin 17 le_rfl)).congr fun xs ↦ ?_
  ext z; simp [basisStep_def]

/-! ### 3. Rudimentary Basis Theorem -/

private noncomputable def zfTuple : {n : ℕ} → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | _ + 1, xs => pair (xs 0) (zfTuple (xs ∘ Fin.succ))

private lemma zfTuple_injective {n : ℕ} :
    Function.Injective (zfTuple (n := n) : (Fin n → ZFSet.{u}) → ZFSet.{u}) := by
  induction n with
  | zero => intro x y _; exact funext fun i ↦ Fin.elim0 i
  | succ n ih =>
    intro x y h
    obtain ⟨h0, ht⟩ := pair_injective h
    have htail := ih ht
    exact funext (Fin.cases h0 fun j ↦ congrFun htail j)

private def IsTupleSet (n : ℕ) (D : ZFSet.{u}) : Prop :=
  ∀ t ∈ D, ∃ xs : Fin n → ZFSet.{u}, t = zfTuple xs

private noncomputable def rudTrace {n : ℕ} (c : RudCode n) (D : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ t : D, ⋃ _ : ({∅} : ZFSet.{u}), by
    classical
    exact if h : ∃ xs : Fin n → ZFSet.{u}, t.val = zfTuple xs then
      ({pair t.val (c.eval (Classical.choose h))} : ZFSet.{u})
    else ∅

private lemma mem_rudTrace_iff {n : ℕ} {c : RudCode n} {D w : ZFSet.{u}} (hD : IsTupleSet n D) :
    w ∈ rudTrace c D ↔
      ∃ xs : Fin n → ZFSet.{u}, zfTuple xs ∈ D ∧ w = pair (zfTuple xs) (c.eval xs) := by
  classical
  simp only [rudTrace, mem_iUnion]
  constructor
  · rintro ⟨t, _, hw⟩
    have hex := hD t.val t.property
    simp only [hex, ↓reduceDIte, mem_singleton] at hw
    exact ⟨Classical.choose hex, Classical.choose_spec hex ▸ t.property,
      (Classical.choose_spec hex) ▸ hw⟩
  · rintro ⟨xs, hxs, rfl⟩
    refine ⟨⟨zfTuple xs, hxs⟩, ⟨∅, mem_singleton.mpr rfl⟩, ?_⟩
    have hex : ∃ ys : Fin n → ZFSet.{u}, zfTuple xs = zfTuple ys := ⟨xs, rfl⟩
    simp only [hex, ↓reduceDIte, mem_singleton]
    have heq : Classical.choose hex = xs := zfTuple_injective (Classical.choose_spec hex).symm
    rw [heq]

private lemma rudTrace_mem_of_closed_basisOp {m : ZFSet.{u}}
    (hm_empty : (∅ : ZFSet.{u}) ∈ m)
    (hm_op : ∀ (i : Fin 17) (a b : ZFSet.{u}), a ∈ m → b ∈ m → basisOp i a b ∈ m) :
    ∀ {n : ℕ} (c : RudCode n) {D : ZFSet.{u}}, D ∈ m → IsTupleSet n D → rudTrace c D ∈ m := by
  have hupair : ∀ {a b}, a ∈ m → b ∈ m → ({a, b} : ZFSet.{u}) ∈ m := fun ha hb ↦ hm_op 0 _ _ ha hb
  have hsing : ∀ {a}, a ∈ m → ({a} : ZFSet.{u}) ∈ m := fun ha ↦ by
    simpa using hupair ha ha
  have hsdiff : ∀ {a b}, a ∈ m → b ∈ m → a \ b ∈ m := fun ha hb ↦ hm_op 2 _ _ ha hb
  have hunion : ∀ {a b}, a ∈ m → b ∈ m → a ∪ b ∈ m := fun ha hb ↦ hm_op 3 _ _ ha hb
  have hinter : ∀ {a b}, a ∈ m → b ∈ m → a ∩ b ∈ m := fun {a b} ha hb ↦ by
    have heq : a ∩ b = a \ (a \ b) := by ext z; simp; tauto
    rw [heq]; exact hsdiff ha (hsdiff ha hb)
  have hsUnion : ∀ {a}, a ∈ m → ⋃₀ a ∈ m := fun ha ↦ hm_op 4 _ _ ha ha
  have hprod : ∀ {a b}, a ∈ m → b ∈ m → prod a b ∈ m := fun ha hb ↦ hm_op 5 _ _ ha hb
  have hdom : ∀ {a}, a ∈ m → zfDom a ∈ m := fun ha ↦ hm_op 6 _ _ ha ha
  have hran : ∀ {a}, a ∈ m → zfRan a ∈ m := fun ha ↦ hm_op 7 _ _ ha ha
  have hswap : ∀ {a}, a ∈ m → zfSwap a ∈ m := fun ha ↦ hm_op 8 _ _ ha ha
  have hfst : ∀ {a}, a ∈ m → zfFstRel a ∈ m := fun ha ↦ hm_op 9 _ _ ha ha
  have hsnd : ∀ {a}, a ∈ m → zfSndRel a ∈ m := fun ha ↦ hm_op 10 _ _ ha ha
  have hcomp : ∀ {a b}, a ∈ m → b ∈ m → zfRelComp a b ∈ m := fun ha hb ↦ hm_op 11 _ _ ha hb
  have hflat : ∀ {a}, a ∈ m → zfFlat a ∈ m := fun ha ↦ hm_op 12 _ _ ha ha
  have hfib : ∀ {a b}, a ∈ m → b ∈ m → zfFiberGraph a b ∈ m := fun ha hb ↦ hm_op 16 _ _ ha hb
  have hpairFn : ∀ {f g : ZFSet.{u}}, f ∈ m → g ∈ m →
      let P := zfRelComp f (zfSwap (zfFstRel (prod (zfRan f) (zfRan g)))) ∩
        zfRelComp g (zfSwap (zfSndRel (prod (zfRan f) (zfRan g))))
      P ∈ m ∧ ∀ w, w ∈ P ↔ ∃ x y z, pair x y ∈ f ∧ pair x z ∈ g ∧ w = pair x (pair y z) := by
    intro f g hf hg
    let YZ := prod (zfRan f) (zfRan g)
    have hYZ : YZ ∈ m := hprod (hran hf) (hran hg)
    refine ⟨hinter (hcomp hf (hswap (hfst hYZ))) (hcomp hg (hswap (hsnd hYZ))), fun w ↦ ?_⟩
    simp only [mem_inter, mem_zfRelComp_iff, mem_zfSwap_iff, mem_zfFstRel_iff, mem_zfSndRel_iff]
    constructor
    · rintro ⟨⟨x, y, p, hxy, ⟨p₁, y₁, ⟨u₁, v₁, huv₁, hp₁⟩, hp1eq⟩, rfl⟩,
        ⟨x', z, p', hxz, ⟨p₂, z₂, ⟨u₂, v₂, huv₂, hp₂⟩, hp2eq⟩, hweq⟩⟩
      obtain ⟨rfl, rfl⟩ := pair_injective hweq
      obtain ⟨rfl, rfl⟩ := pair_injective hp1eq
      obtain ⟨rfl, rfl⟩ := pair_injective hp₁
      obtain ⟨rfl, rfl⟩ := pair_injective hp2eq
      obtain ⟨hpEq, rfl⟩ := pair_injective hp₂
      obtain ⟨rfl, rfl⟩ := pair_injective hpEq
      exact ⟨_, _, _, hxy, hxz, rfl⟩
    · rintro ⟨x, y, z, hxy, hxz, rfl⟩
      have hyz : pair y z ∈ YZ := pair_mem_prod.mpr ⟨mem_zfRan_iff.mpr ⟨x, hxy⟩,
        mem_zfRan_iff.mpr ⟨x, hxz⟩⟩
      exact ⟨⟨x, y, pair y z, hxy, ⟨pair y z, y, ⟨y, z, hyz, rfl⟩, rfl⟩, rfl⟩,
        ⟨x, z, pair y z, hxz, ⟨pair y z, z, ⟨y, z, hyz, rfl⟩, rfl⟩, rfl⟩⟩
  intro n c
  induction c with
  | @empty n =>
    intro D hDm hD
    have heq : rudTrace (RudCode.empty (n := n)) D = prod D {∅} := by
      ext w; rw [mem_rudTrace_iff hD, mem_prod]
      refine ⟨fun ⟨xs, hxs, hw⟩ ↦ ⟨zfTuple xs, hxs, ∅, mem_singleton.mpr rfl, hw⟩,
        fun ⟨t, htD, y, hy, hw⟩ ↦ ?_⟩
      obtain ⟨xs, rfl⟩ := hD t htD
      exact ⟨xs, htD, by simpa [mem_singleton.mp hy] using hw⟩
    rw [heq]; exact hprod hDm (hsing hm_empty)
  | @proj n i =>
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      intro D hDm hD
      cases i using Fin.cases with
      | zero =>
        have heq : rudTrace (RudCode.proj (0 : Fin (n + 1))) D = zfFstRel D := by
          ext w; rw [mem_rudTrace_iff hD, mem_zfFstRel_iff]
          constructor
          · rintro ⟨xs, hxs, rfl⟩
            exact ⟨xs 0, zfTuple (xs ∘ Fin.succ), hxs, rfl⟩
          · rintro ⟨x, y, hxy, rfl⟩
            obtain ⟨xs, hxs⟩ := hD (pair x y) hxy
            obtain ⟨hx0, hy0⟩ := pair_injective hxs
            exact ⟨xs, hxs ▸ hxy, by simp [zfTuple, hx0, hy0]⟩
        rw [heq]; exact hfst hDm
      | succ j =>
        let D' := zfRan (zfSndRel D)
        have hD'm : D' ∈ m := hran (hsnd hDm)
        have hD't : IsTupleSet n D' := by
          intro t ht
          obtain ⟨p, hp⟩ := mem_zfRan_iff.mp ht
          obtain ⟨x, y, hxy, heq⟩ := mem_zfSndRel_iff.mp hp
          obtain ⟨rfl, rfl⟩ := pair_injective heq
          obtain ⟨xs, hxs⟩ := hD (pair x t) hxy
          exact ⟨xs ∘ Fin.succ, (pair_injective hxs).2⟩
        have hprev := ih j hD'm hD't
        have heq : rudTrace (RudCode.proj j.succ) D =
            zfRelComp (zfSndRel D) (rudTrace (.proj j) D') := by
          ext w; rw [mem_rudTrace_iff hD, mem_zfRelComp_iff]
          constructor
          · rintro ⟨xs, hxs, rfl⟩
            have hsnd_mem : pair (zfTuple xs) (zfTuple (xs ∘ Fin.succ)) ∈ zfSndRel D :=
              mem_zfSndRel_iff.mpr ⟨xs 0, zfTuple (xs ∘ Fin.succ), hxs, rfl⟩
            refine ⟨zfTuple xs, zfTuple (xs ∘ Fin.succ), xs j.succ, hsnd_mem, ?_, rfl⟩
            rw [mem_rudTrace_iff hD't]
            exact ⟨xs ∘ Fin.succ, mem_zfRan_iff.mpr ⟨zfTuple xs, hsnd_mem⟩, rfl⟩
          · rintro ⟨t, u, v, htu, huv, rfl⟩
            obtain ⟨x, y, hxy, hpeq⟩ := mem_zfSndRel_iff.mp htu
            obtain ⟨rfl, rfl⟩ := pair_injective hpeq
            obtain ⟨ys, _, huv'⟩ := (mem_rudTrace_iff hD't).mp huv
            obtain ⟨rfl, rfl⟩ := pair_injective huv'
            obtain ⟨xs, hxs⟩ := hD (pair x (zfTuple ys)) hxy
            have htail : xs ∘ Fin.succ = ys := zfTuple_injective (pair_injective hxs).2.symm
            exact ⟨xs, hxs ▸ hxy, by simp [← hxs, ← htail]⟩
        rw [heq]; exact hcomp (hsnd hDm) hprev
  | sdiff c₁ c₂ ih₁ ih₂ =>
    intro D hDm hD
    have hf₁ := ih₁ hDm hD
    have hf₂ := ih₂ hDm hD
    have heq : rudTrace (.sdiff c₁ c₂) D =
        zfFiberGraph D (zfFlat (rudTrace c₁ D) \ zfFlat (rudTrace c₂ D)) := by
      ext w; rw [mem_rudTrace_iff hD, mem_zfFiberGraph_iff]
      constructor
      · rintro ⟨xs, hxs, rfl⟩
        refine ⟨zfTuple xs, hxs, congrArg (pair (zfTuple xs)) ?_⟩
        ext u; simp only [RudCode.eval_sdiff, mem_sdiff, mem_zfImg_iff, mem_zfFlat_iff]
        have hfl : ∀ (d : RudCode _), (∃ x y z, pair x y ∈ rudTrace d D ∧ z ∈ y ∧
            pair (zfTuple xs) u = pair x z) ↔ u ∈ d.eval xs := fun d ↦ by
          constructor
          · rintro ⟨x, y, z, hxy, hzy, hp⟩
            obtain ⟨rfl, rfl⟩ := pair_injective hp
            obtain ⟨ys, _, hy⟩ := (mem_rudTrace_iff hD).mp hxy
            obtain ⟨ht, rfl⟩ := pair_injective hy
            have hEq := zfTuple_injective ht
            exact hEq ▸ hzy
          · intro hu
            exact ⟨zfTuple xs, d.eval xs, u, (mem_rudTrace_iff hD).mpr ⟨xs, hxs, rfl⟩, hu, rfl⟩
        rw [hfl c₁, hfl c₂]
      · rintro ⟨t, htD, rfl⟩
        obtain ⟨xs, rfl⟩ := hD t htD
        refine ⟨xs, htD, congrArg (pair (zfTuple xs)) ?_⟩
        ext u; simp only [RudCode.eval_sdiff, mem_sdiff, mem_zfImg_iff, mem_zfFlat_iff]
        have hfl : ∀ (d : RudCode _), (∃ x y z, pair x y ∈ rudTrace d D ∧ z ∈ y ∧
            pair (zfTuple xs) u = pair x z) ↔ u ∈ d.eval xs := fun d ↦ by
          constructor
          · rintro ⟨x, y, z, hxy, hzy, hp⟩
            obtain ⟨rfl, rfl⟩ := pair_injective hp
            obtain ⟨ys, _, hy⟩ := (mem_rudTrace_iff hD).mp hxy
            obtain ⟨ht, rfl⟩ := pair_injective hy
            exact (zfTuple_injective ht) ▸ hzy
          · intro hu
            exact ⟨zfTuple xs, d.eval xs, u, (mem_rudTrace_iff hD).mpr ⟨xs, htD, rfl⟩, hu, rfl⟩
        rw [hfl c₁, hfl c₂]
    rw [heq]; exact hfib hDm (hsdiff (hflat hf₁) (hflat hf₂))
  | upair c₁ c₂ ih₁ ih₂ =>
    intro D hDm hD
    have hf₁ := ih₁ hDm hD
    have hf₂ := ih₂ hDm hD
    have heq : rudTrace (.upair c₁ c₂) D = zfFiberGraph D (rudTrace c₁ D ∪ rudTrace c₂ D) := by
      ext w; rw [mem_rudTrace_iff hD, mem_zfFiberGraph_iff]
      have hfibEq : ∀ xs, zfTuple xs ∈ D →
          zfImg (rudTrace c₁ D ∪ rudTrace c₂ D) (zfTuple xs) = {c₁.eval xs, c₂.eval xs} := by
        intro xs hxs; ext u
        simp only [mem_zfImg_iff, mem_union, mem_rudTrace_iff hD, mem_insert_iff, mem_singleton]
        constructor
        · rintro (⟨ys, _, hp⟩ | ⟨ys, _, hp⟩)
          · obtain ⟨ht, rfl⟩ := pair_injective hp; exact Or.inl (by rw [zfTuple_injective ht])
          · obtain ⟨ht, rfl⟩ := pair_injective hp; exact Or.inr (by rw [zfTuple_injective ht])
        · rintro (rfl | rfl)
          · exact Or.inl ⟨xs, hxs, rfl⟩
          · exact Or.inr ⟨xs, hxs, rfl⟩
      constructor
      · rintro ⟨xs, hxs, rfl⟩; exact ⟨zfTuple xs, hxs, by rw [hfibEq xs hxs]; rfl⟩
      · rintro ⟨t, htD, rfl⟩; obtain ⟨xs, rfl⟩ := hD t htD
        exact ⟨xs, htD, by rw [hfibEq xs htD]; rfl⟩
    rw [heq]; exact hfib hDm (hunion hf₁ hf₂)
  | @comp k n g hs ihg ihs =>
    intro D hDm hD
    have htuple : ∀ (r : ℕ) (fs : Fin r → RudCode n),
        (∀ j, rudTrace (fs j) D ∈ m) →
        ∃ H ∈ m, ∀ w, w ∈ H ↔ ∃ xs : Fin n → ZFSet.{u},
          zfTuple xs ∈ D ∧ w = pair (zfTuple xs) (zfTuple (fun j ↦ (fs j).eval xs)) := by
      intro r; induction r with
      | zero =>
        intro fs _
        refine ⟨prod D {∅}, hprod hDm (hsing hm_empty), fun w ↦ ?_⟩
        rw [mem_prod]
        constructor
        · rintro ⟨t, htD, y, hy, rfl⟩
          obtain ⟨xs, rfl⟩ := hD t htD
          exact ⟨xs, htD, by simp [zfTuple, mem_singleton.mp hy]⟩
        · rintro ⟨xs, hxs, rfl⟩
          exact ⟨zfTuple xs, hxs, ∅, mem_singleton.mpr rfl, rfl⟩
      | succ r ihr =>
        intro fs hfs
        obtain ⟨Htail, hHtailM, hHtail⟩ := ihr (fs ∘ Fin.succ) (fun j ↦ hfs j.succ)
        obtain ⟨hPm, hP⟩ := hpairFn (hfs 0) hHtailM
        refine ⟨_, hPm, fun w ↦ (hP w).trans ?_⟩
        constructor
        · rintro ⟨x, y, z, hxy, hxz, rfl⟩
          obtain ⟨xs, hxs, hp1⟩ := (mem_rudTrace_iff hD).mp hxy
          obtain ⟨rfl, rfl⟩ := pair_injective hp1
          obtain ⟨xs', _, hp2⟩ := (hHtail _).mp hxz
          obtain ⟨ht, rfl⟩ := pair_injective hp2
          have hEq := zfTuple_injective ht
          exact ⟨xs, hxs, by rw [← hEq]; rfl⟩
        · rintro ⟨xs, hxs, rfl⟩
          exact ⟨zfTuple xs, (fs 0).eval xs, zfTuple (fun j ↦ (fs j.succ).eval xs),
            (mem_rudTrace_iff hD).mpr ⟨xs, hxs, rfl⟩, (hHtail _).mpr ⟨xs, hxs, rfl⟩, rfl⟩
    obtain ⟨H, hHm, hH⟩ := htuple k hs (fun j ↦ ihs j hDm hD)
    let E := zfRan H
    have hEm : E ∈ m := hran hHm
    have hEt : IsTupleSet k E := by
      intro u hu
      obtain ⟨t, ht⟩ := mem_zfRan_iff.mp hu
      obtain ⟨xs, _, hp⟩ := (hH _).mp ht
      exact ⟨fun j ↦ (hs j).eval xs, (pair_injective hp).2⟩
    have hG := ihg hEm hEt
    have heq : rudTrace (.comp g hs) D = zfRelComp H (rudTrace g E) := by
      ext w; rw [mem_rudTrace_iff hD, mem_zfRelComp_iff]
      constructor
      · rintro ⟨xs, hxs, rfl⟩
        have hHmem : pair (zfTuple xs) (zfTuple (fun j ↦ (hs j).eval xs)) ∈ H :=
          (hH _).mpr ⟨xs, hxs, rfl⟩
        refine ⟨zfTuple xs, zfTuple (fun j ↦ (hs j).eval xs), _, hHmem, ?_, rfl⟩
        exact (mem_rudTrace_iff hEt).mpr ⟨fun j ↦ (hs j).eval xs,
          mem_zfRan_iff.mpr ⟨zfTuple xs, hHmem⟩, rfl⟩
      · rintro ⟨t, u, v, htu, huv, rfl⟩
        obtain ⟨xs, hxs, hp1⟩ := (hH _).mp htu
        obtain ⟨rfl, rfl⟩ := pair_injective hp1
        obtain ⟨ys, _, hp2⟩ := (mem_rudTrace_iff hEt).mp huv
        obtain ⟨hu, rfl⟩ := pair_injective hp2
        have hys : ys = fun j ↦ (hs j).eval xs := zfTuple_injective hu.symm
        exact ⟨xs, hxs, by rw [hys]; rfl⟩
    rw [heq]; exact hcomp hHm hG
  | @biUnion k g ihg =>
    intro D hDm hD
    let ZV := prod (⋃₀ zfDom D) (zfRan D)
    have hZVm : ZV ∈ m := hprod (hsUnion (hdom hDm)) (hran hDm)
    let E := zfRelComp (zfFlat (zfFstRel D)) (zfSwap (zfFstRel ZV)) ∩
      zfRelComp (zfSndRel D) (zfSwap (zfSndRel ZV))
    have hEm : E ∈ m :=
      hinter (hcomp (hflat (hfst hDm)) (hswap (hfst hZVm)))
        (hcomp (hsnd hDm) (hswap (hsnd hZVm)))
    have hE_iff : ∀ w, w ∈ E ↔ ∃ y v z, pair y v ∈ D ∧ z ∈ y ∧
        w = pair (pair y v) (pair z v) := by
      intro w
      simp only [E, mem_inter, mem_zfRelComp_iff, mem_zfFlat_iff, mem_zfFstRel_iff,
        mem_zfSndRel_iff, mem_zfSwap_iff]
      constructor
      · rintro ⟨⟨t, z, t', ⟨a, y, z', ⟨u₁, v₁, huv₁, ha⟩, hzy, htz⟩,
          ⟨p₁, z₁, ⟨a₁, b₁, hab₁, hp₁⟩, hp1eq⟩, rfl⟩,
          ⟨t₂, v, t₂', ⟨u₂, v₂, huv₂, htv⟩, ⟨p₂, v₂', ⟨a₂, b₂, hab₂, hp₂⟩, hp2eq⟩, hweq⟩⟩
        obtain ⟨rfl, rfl⟩ := pair_injective hweq
        obtain ⟨rfl, rfl⟩ := pair_injective ha
        obtain ⟨rfl, rfl⟩ := pair_injective htz
        obtain ⟨rfl, rfl⟩ := pair_injective hp1eq
        obtain ⟨rfl, rfl⟩ := pair_injective hp₁
        obtain ⟨ht2, rfl⟩ := pair_injective htv
        obtain ⟨rfl, rfl⟩ := pair_injective hp2eq
        obtain ⟨hpEq, rfl⟩ := pair_injective hp₂
        obtain ⟨rfl, rfl⟩ := pair_injective hpEq
        obtain ⟨rfl, rfl⟩ := pair_injective ht2
        exact ⟨_, _, _, huv₁, hzy, rfl⟩
      · rintro ⟨y, v, z, hyv, hzy, rfl⟩
        have hzv : pair z v ∈ ZV := pair_mem_prod.mpr
          ⟨mem_sUnion.mpr ⟨y, mem_zfDom_iff.mpr ⟨v, hyv⟩, hzy⟩, mem_zfRan_iff.mpr ⟨y, hyv⟩⟩
        exact ⟨⟨pair y v, z, pair z v, ⟨pair y v, y, z, ⟨y, v, hyv, rfl⟩, hzy, rfl⟩,
            ⟨pair z v, z, ⟨z, v, hzv, rfl⟩, rfl⟩, rfl⟩,
          ⟨pair y v, v, pair z v, ⟨y, v, hyv, rfl⟩,
            ⟨pair z v, v, ⟨z, v, hzv, rfl⟩, rfl⟩, rfl⟩⟩
    let D' := zfRan E
    have hD'm : D' ∈ m := hran hEm
    have hD't : IsTupleSet (k + 1) D' := by
      intro u hu
      obtain ⟨t, ht⟩ := mem_zfRan_iff.mp hu
      obtain ⟨y, v, z, hyv, _, hp⟩ := (hE_iff _).mp ht
      obtain ⟨rfl, rfl⟩ := pair_injective hp
      obtain ⟨xs, hxs⟩ := hD (pair y v) hyv
      have hv : v = zfTuple (xs ∘ Fin.succ) := (pair_injective hxs).2
      refine ⟨Fin.cons z (xs ∘ Fin.succ), ?_⟩
      simp [zfTuple, hv]
    have hG := ihg hD'm hD't
    have hR := hcomp hEm (hflat hG)
    have heq : rudTrace (.biUnion g) D =
        zfFiberGraph D (zfRelComp E (zfFlat (rudTrace g D'))) := by
      ext w; rw [mem_rudTrace_iff hD, mem_zfFiberGraph_iff]
      have hfibEq : ∀ xs : Fin (k + 1) → ZFSet.{u}, zfTuple xs ∈ D →
          zfImg (zfRelComp E (zfFlat (rudTrace g D'))) (zfTuple xs) =
            (RudCode.biUnion g).eval xs := by
        intro xs hxs; ext u
        simp only [mem_zfImg_iff, mem_zfRelComp_iff, mem_zfFlat_iff, RudCode.eval_biUnion,
          mem_iUnion]
        constructor
        · rintro ⟨t, t', u', htt', ⟨a, b, c, hab, hcb, ht'u'⟩, hp⟩
          obtain ⟨rfl, rfl⟩ := pair_injective hp
          obtain ⟨rfl, rfl⟩ := pair_injective ht'u'
          obtain ⟨y, v, z, hyv, hzy, hEeq⟩ := (hE_iff _).mp htt'
          obtain ⟨ht1, rfl⟩ := pair_injective hEeq
          obtain ⟨rfl, rfl⟩ := pair_injective ht1
          obtain ⟨ys, _, hys⟩ := (mem_rudTrace_iff hD't).mp hab
          obtain ⟨hpy, rfl⟩ := pair_injective hys
          have hys_eq : ys = Fin.cons z (xs ∘ Fin.succ) :=
            zfTuple_injective (by simpa [zfTuple] using hpy.symm)
          exact ⟨⟨z, hzy⟩, hys_eq ▸ hcb⟩
        · rintro ⟨⟨z, hz⟩, hu⟩
          have hEmem : pair (zfTuple xs) (pair z (zfTuple (xs ∘ Fin.succ))) ∈ E :=
            (hE_iff _).mpr ⟨xs 0, zfTuple (xs ∘ Fin.succ), z, hxs, hz, rfl⟩
          have hD'mem : zfTuple (Fin.cons z (xs ∘ Fin.succ)) ∈ D' :=
            mem_zfRan_iff.mpr ⟨zfTuple xs, by simpa [zfTuple] using hEmem⟩
          refine ⟨zfTuple xs, pair z (zfTuple (xs ∘ Fin.succ)), u, hEmem,
            ⟨pair z (zfTuple (xs ∘ Fin.succ)), g.eval (Fin.cons z (xs ∘ Fin.succ)), u, ?_, hu, rfl⟩,
            rfl⟩
          exact (mem_rudTrace_iff hD't).mpr ⟨Fin.cons z (xs ∘ Fin.succ), hD'mem, by simp [zfTuple]⟩
      constructor
      · rintro ⟨xs, hxs, rfl⟩; exact ⟨zfTuple xs, hxs, by rw [hfibEq xs hxs]⟩
      · rintro ⟨t, htD, rfl⟩; obtain ⟨xs, rfl⟩ := hD t htD
        exact ⟨xs, htD, by rw [hfibEq xs htD]⟩
    rw [heq]; exact hfib hDm hR

/-- **Rudimentary Basis Theorem**: every transitive set containing `∅` and closed under all 17
binary basis operations `basisOp i` is rudimentarily closed (`IsRudClosedSet`). -/
theorem isRudClosedSet_of_closed_basisOp {m : ZFSet.{u}} (hm_tr : m.IsTransitive)
    (hm_empty : (∅ : ZFSet.{u}) ∈ m)
    (hm_op : ∀ (i : Fin 17) (a b : ZFSet.{u}), a ∈ m → b ∈ m → basisOp i a b ∈ m) :
    m.IsRudClosedSet := by
  rw [isRudClosedSet_iff]
  intro n c xs hxs
  have htuple : ∀ {k : ℕ} (ys : Fin k → ZFSet.{u}), (∀ i, ys i ∈ m) → zfTuple ys ∈ m := by
    intro k; induction k with
    | zero => intro _ _; exact hm_empty
    | succ k ih => intro ys hys; exact hm_op 1 _ _ (hys 0) (ih (ys ∘ Fin.succ) fun j ↦ hys j.succ)
  have ht : zfTuple xs ∈ m := htuple xs hxs
  have hD : ({zfTuple xs} : ZFSet.{u}) ∈ m := by simpa [basisOp] using hm_op 0 _ _ ht ht
  have hDt : IsTupleSet n {zfTuple xs} := fun t ht' ↦ ⟨xs, mem_singleton.mp ht'⟩
  have htr := rudTrace_mem_of_closed_basisOp hm_empty hm_op c hD hDt
  have hpm : pair (zfTuple xs) (c.eval xs) ∈ rudTrace c {zfTuple xs} :=
    (mem_rudTrace_iff hDt).mpr ⟨xs, mem_singleton.mpr rfl, rfl⟩
  exact (mem_trans_of_pair_mem hm_tr (hm_tr.mem_trans hpm htr)).2

/-! ### 4. Canonical Step Well-Order and the $(S_\nu, <_\nu)$ Hierarchy -/

/-- Canonical strict well-order extension `sNextOrder u r` on `basisStep u` keeping `u` as an
initial segment ordered by `r` and ordering `basisStep u \ u` by least basis code `(i, a, b)`. -/
noncomputable def sNextOrder (u r : ZFSet.{u}) : ZFSet.{u} :=
  ((basisStep u).prod (basisStep u)).sep fun p ↦
    ∃ x ∈ basisStep u, ∃ y ∈ basisStep u, p = pair x y ∧
      ((x ∈ u ∧ y ∈ u ∧ pair x y ∈ r) ∨
       (x ∈ u ∧ y ∉ u) ∨
       (x ∉ u ∧ y ∉ u ∧
         ∃ i : Fin 17, ∃ a ∈ u, ∃ b ∈ u, basisOp i a b = x ∧
           ∀ j : Fin 17, ∀ a' ∈ u, ∀ b' ∈ u, basisOp j a' b' = y →
             i.val < j.val ∨ (i.val = j.val ∧ pair a a' ∈ r) ∨ (i.val = j.val ∧ a = a' ∧
                 pair b b' ∈ r)))

/-- Definitional unfolding of `ZFSet.sNextOrder`. -/
theorem sNextOrder_def (u r : ZFSet.{u}) :
    sNextOrder u r = ((basisStep u).prod (basisStep u)).sep fun p ↦
      ∃ x ∈ basisStep u, ∃ y ∈ basisStep u, p = pair x y ∧
        ((x ∈ u ∧ y ∈ u ∧ pair x y ∈ r) ∨
         (x ∈ u ∧ y ∉ u) ∨
         (x ∉ u ∧ y ∉ u ∧
           ∃ i : Fin 17, ∃ a ∈ u, ∃ b ∈ u, basisOp i a b = x ∧
             ∀ j : Fin 17, ∀ a' ∈ u, ∀ b' ∈ u, basisOp j a' b' = y →
               i.val < j.val ∨ (i.val = j.val ∧ pair a a' ∈ r) ∨ (i.val = j.val ∧ a = a' ∧
                   pair b b' ∈ r))) :=
  rfl

@[simp, grind =] theorem pair_mem_sNextOrder_iff {u r x y : ZFSet.{u}} :
    pair x y ∈ sNextOrder u r ↔ x ∈ basisStep u ∧ y ∈ basisStep u ∧
      ((x ∈ u ∧ y ∈ u ∧ pair x y ∈ r) ∨
       (x ∈ u ∧ y ∉ u) ∨
       (x ∉ u ∧ y ∉ u ∧
         ∃ i : Fin 17, ∃ a ∈ u, ∃ b ∈ u, basisOp i a b = x ∧
           ∀ j : Fin 17, ∀ a' ∈ u, ∀ b' ∈ u, basisOp j a' b' = y →
             i.val < j.val ∨ (i.val = j.val ∧ pair a a' ∈ r) ∨ (i.val = j.val ∧ a = a' ∧
                 pair b b' ∈ r))) := by
  simp only [sNextOrder_def, mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨⟨hx, hy⟩, x', _, y', _, hp, h⟩
    obtain ⟨rfl, rfl⟩ := pair_injective hp
    exact ⟨hx, hy, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨hx, hy⟩, x, hx, y, hy, rfl, h⟩

private lemma sNextOrder_subset_prod (u r : ZFSet.{u}) :
    sNextOrder u r ⊆ (basisStep u).prod (basisStep u) := sep_subset

private lemma isWellOrder_sNextOrder {u r : ZFSet.{u}}
    (hr : IsWellOrder u (fun a b : u ↦ pair a.val b.val ∈ r)) :
    IsWellOrder (basisStep u) (fun x y : basisStep u ↦ pair x.val y.val ∈ sNextOrder u r) := by
  classical
  let R : u → u → Prop := fun a b ↦ pair a.val b.val ∈ r
  have hR_tri : ∀ a b : u, R a b ∨ a = b ∨ R b a := fun a b ↦ by
    by_cases h1 : R a b
    · exact Or.inl h1
    · by_cases h2 : R b a
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (hr.trichotomous a b h1 h2))
  have hR_trans : ∀ {a b c : u}, R a b → R b c → R a c := fun {a b c} hab hbc ↦ by
    rcases hR_tri a c with hac | rfl | hca
    · exact hac
    · exact (hr.wf.asymmetric a b hab hbc).elim
    · exact (hr.wf.asymmetric₃ a b c hab hbc hca).elim
  let Lex : (Fin 17 × u × u) → (Fin 17 × u × u) → Prop :=
    fun c₁ c₂ ↦ c₁.1.val < c₂.1.val ∨ (c₁.1.val = c₂.1.val ∧ R c₁.2.1 c₂.2.1) ∨
      (c₁.1.val = c₂.1.val ∧ c₁.2.1 = c₂.2.1 ∧ R c₁.2.2 c₂.2.2)
  have hLex_wf : WellFounded Lex := by
    have h1 : WellFounded (Prod.Lex R R) := (Prod.lex ⟨_, hr.wf⟩ ⟨_, hr.wf⟩).wf
    have h2 : WellFounded (Prod.Lex (InvImage (· < ·) (Fin.val : Fin 17 → ℕ)) (Prod.Lex R R)) :=
      (Prod.lex ⟨_, InvImage.wf (Fin.val : Fin 17 → ℕ) wellFounded_lt⟩ ⟨_, h1⟩).wf
    refine Subrelation.wf
      (r := Prod.Lex (InvImage (· < ·) (Fin.val : Fin 17 → ℕ)) (Prod.Lex R R)) ?_ h2
    rintro ⟨i₁, a₁, b₁⟩ ⟨i₂, a₂, b₂⟩ (hlt | ⟨heq, ha⟩ | ⟨heq, ha, hb⟩)
    · exact Prod.Lex.left _ _ hlt
    · have hi : i₁ = i₂ := Fin.ext heq; subst hi
      exact Prod.Lex.right _ (Prod.Lex.left _ _ ha)
    · have hi : i₁ = i₂ := Fin.ext heq; subst hi; subst ha
      exact Prod.Lex.right _ (Prod.Lex.right _ hb)
  have hLex_tri : ∀ c₁ c₂, Lex c₁ c₂ ∨ c₁ = c₂ ∨ Lex c₂ c₁ := by
    rintro ⟨i₁, a₁, b₁⟩ ⟨i₂, a₂, b₂⟩
    rcases lt_trichotomy i₁.val i₂.val with hi | hi | hi
    · exact Or.inl (Or.inl hi)
    · have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
      rcases hR_tri a₁ a₂ with ha | rfl | ha
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, ha⟩))
      · rcases hR_tri b₁ b₂ with hb | rfl | hb
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, hb⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩)))
    · exact Or.inr (Or.inr (Or.inl hi))
  have hLex_trans : ∀ {c₁ c₂ c₃}, Lex c₁ c₂ → Lex c₂ c₃ → Lex c₁ c₃ := by
    rintro ⟨i₁, a₁, b₁⟩ ⟨i₂, a₂, b₂⟩ ⟨i₃, a₃, b₃⟩ h12 h23
    rcases h12 with h1 | ⟨e1, h1⟩ | ⟨e1, ea1, h1⟩ <;> rcases h23 with h2 | ⟨e2, h2⟩ | ⟨e2, ea2, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr (Or.inl ⟨e1.trans e2, hR_trans h1 h2⟩)
    · exact Or.inr (Or.inl ⟨e1.trans e2, ea2 ▸ h1⟩)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr (Or.inl ⟨e1.trans e2, ea1.symm ▸ h2⟩)
    · exact Or.inr (Or.inr ⟨e1.trans e2, ea1.trans ea2, hR_trans h1 h2⟩)
  let codes : ∀ x : basisStep u, x.val ∉ u → Set (Fin 17 × u × u) := fun x _ ↦
    {c | basisOp c.1 c.2.1.val c.2.2.val = x.val}
  have hcodes_ne : ∀ (x : basisStep u) (hx : x.val ∉ u), (codes x hx).Nonempty := fun x hx ↦ by
    rcases mem_basisStep_iff.mp x.property with h | ⟨i, a, ha, b, hb, heq⟩
    · exact (hx h).elim
    · exact ⟨⟨i, ⟨a, ha⟩, ⟨b, hb⟩⟩, heq.symm⟩
  let minCode : ∀ (x : basisStep u), x.val ∉ u → Fin 17 × u × u := fun x hx ↦
    hLex_wf.min (codes x hx) (hcodes_ne x hx)
  have hminCode_mem : ∀ x hx,
      basisOp (minCode x hx).1 (minCode x hx).2.1.val (minCode x hx).2.2.val = x.val :=
    fun x hx ↦ hLex_wf.min_mem (codes x hx) (hcodes_ne x hx)
  have hminCode_le : ∀ x hx c, basisOp c.1 c.2.1.val c.2.2.val = x.val → ¬ Lex c (minCode x hx) :=
    fun x hx c hc ↦ hLex_wf.not_lt_min (codes x hx) hc
  have hNew_iff : ∀ (x y : basisStep u) (hx : x.val ∉ u) (hy : y.val ∉ u),
      pair x.val y.val ∈ sNextOrder u r ↔ Lex (minCode x hx) (minCode y hy) := by
    intro x y hx hy
    rw [pair_mem_sNextOrder_iff]
    simp only [x.property, y.property, hx, hy, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · rintro ⟨i, a, ha, b, hb, hEq, hall⟩
      let c : Fin 17 × u × u := ⟨i, ⟨a, ha⟩, ⟨b, hb⟩⟩
      have hcy : Lex c (minCode y hy) := by
        have h := hall (minCode y hy).1 (minCode y hy).2.1.val (minCode y hy).2.1.property
          (minCode y hy).2.2.val (minCode y hy).2.2.property (hminCode_mem y hy)
        rcases h with h1 | ⟨e1, h1⟩ | ⟨e1, ea1, h1⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨e1, h1⟩)
        · exact Or.inr (Or.inr ⟨e1, Subtype.ext ea1, h1⟩)
      rcases hLex_tri (minCode x hx) c with hlt | heq | hgt
      · exact hLex_trans hlt hcy
      · exact heq ▸ hcy
      · exact (hminCode_le x hx c hEq hgt).elim
    · intro hlt
      let cx := minCode x hx
      refine ⟨cx.1, cx.2.1.val, cx.2.1.property, cx.2.2.val, cx.2.2.property, hminCode_mem x hx,
        fun j a' ha' b' hb' hEq' ↦ ?_⟩
      let c' : Fin 17 × u × u := ⟨j, ⟨a', ha'⟩, ⟨b', hb'⟩⟩
      have hle : ¬ Lex c' (minCode y hy) := hminCode_le y hy c' hEq'
      have hcx : Lex cx c' := by
        rcases hLex_tri (minCode y hy) c' with h1 | heq | h1
        · exact hLex_trans hlt h1
        · rw [← heq]; exact hlt
        · exact (hle h1).elim
      rcases hcx with h1 | ⟨e1, h1⟩ | ⟨e1, ea1, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨e1, h1⟩)
      · exact Or.inr (Or.inr ⟨e1, congrArg Subtype.val ea1, h1⟩)
  refine @IsWellOrder.mk _ _ ⟨fun x y hxy hyx ↦ ?_⟩ ?_
  · by_cases hx : x.val ∈ u <;> by_cases hy : y.val ∈ u
    · have heq : (⟨x.val, hx⟩ : u) = ⟨y.val, hy⟩ :=
        hr.trichotomous ⟨x.val, hx⟩ ⟨y.val, hy⟩
          (fun h ↦ hxy (pair_mem_sNextOrder_iff.mpr ⟨x.property, y.property, Or.inl ⟨hx, hy, h⟩⟩))
          (fun h ↦ hyx (pair_mem_sNextOrder_iff.mpr ⟨y.property, x.property, Or.inl ⟨hy, hx, h⟩⟩))
      exact Subtype.ext (Subtype.mk.inj heq)
    · exact (hxy (pair_mem_sNextOrder_iff.mpr ⟨x.property, y.property, Or.inr
        (Or.inl ⟨hx, hy⟩)⟩)).elim
    · exact (hyx (pair_mem_sNextOrder_iff.mpr ⟨y.property, x.property, Or.inr
        (Or.inl ⟨hy, hx⟩)⟩)).elim
    · rcases hLex_tri (minCode x hx) (minCode y hy) with h | h | h
      · exact (hxy ((hNew_iff x y hx hy).mpr h)).elim
      · refine Subtype.ext ?_
        rw [← hminCode_mem x hx, ← hminCode_mem y hy, h]
      · exact (hyx ((hNew_iff y x hy hx).mpr h)).elim
  · refine WellFounded.intro fun x ↦ ?_
    have hAccOld : ∀ a : u, Acc (fun z w : basisStep u ↦ pair z.val w.val ∈ sNextOrder u r)
        ⟨a.val, subset_basisStep u a.property⟩ := fun a ↦ by
      induction a using hr.wf.induction with
      | h a ih =>
        refine Acc.intro _ fun y hy ↦ ?_
        obtain ⟨_, _, hcase⟩ := pair_mem_sNextOrder_iff.mp hy
        rcases hcase with ⟨hyu, _, hya⟩ | ⟨_, hna⟩ | ⟨_, hna, _⟩
        · exact ih ⟨y.val, hyu⟩ hya
        · exact (hna a.property).elim
        · exact (hna a.property).elim
    by_cases hx : x.val ∈ u
    · exact hAccOld ⟨x.val, hx⟩
    · have hAccNew : ∀ c : Fin 17 × u × u, ∀ y : basisStep u, ∀ hy : y.val ∉ u,
          minCode y hy = c → Acc (fun z w : basisStep u ↦ pair z.val w.val ∈ sNextOrder u r) y := by
        intro c
        induction c using hLex_wf.induction with
        | h c ih =>
          intro y hy hcy
          refine Acc.intro _ fun z hz ↦ ?_
          by_cases hzu : z.val ∈ u
          · exact hAccOld ⟨z.val, hzu⟩
          · exact ih (minCode z hzu) (hcy ▸ (hNew_iff z y hzu hy).mp hz) z hzu rfl
      exact hAccNew (minCode x hx) x hx rfl

/-- Simultaneous transfinite recursion producing `(sStage ν, sOrder ν)` for every ordinal `ν`. -/
noncomputable def sPair (ν : Ordinal.{u}) : ZFSet.{u} × ZFSet.{u} :=
  Ordinal.limitRecOn ν (∅, ∅)
    (fun _ p ↦
      let u := insert p.1 p.1
      let ru := p.2 ∪ prod p.1 {p.1}
      (basisStep u, sNextOrder u ru))
    (fun o _ IH ↦ (⋃ ξ : Set.Iio o, (IH ξ.val ξ.property).1, ⋃ ξ : Set.Iio o,
        (IH ξ.val ξ.property).2))

/-- Stage `S_ν` of the Jensen $S$-hierarchy. -/
noncomputable def sStage (ν : Ordinal.{u}) : ZFSet.{u} := (sPair ν).1

/-- Canonical strict well-order `<_ν` (graph in `S_ν × S_ν`) on `sStage ν`. -/
noncomputable def sOrder (ν : Ordinal.{u}) : ZFSet.{u} := (sPair ν).2

@[simp] theorem sStage_zero : sStage (0 : Ordinal.{u}) = ∅ := by
  simp [sStage, sPair]

@[simp] theorem sOrder_zero : sOrder (0 : Ordinal.{u}) = ∅ := by
  simp [sOrder, sPair]

@[simp] theorem sStage_add_one (ν : Ordinal.{u}) :
    sStage (ν + 1) = basisStep (insert (sStage ν) (sStage ν)) := by
  simp [sStage, sPair]

@[simp] theorem sOrder_add_one (ν : Ordinal.{u}) :
    sOrder (ν + 1) = sNextOrder (insert (sStage ν) (sStage ν))
      (sOrder ν ∪ prod (sStage ν) {sStage ν}) := by
  simp [sOrder, sStage, sPair]

theorem sStage_of_isSuccLimit {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    sStage o = ⋃ ξ : Set.Iio o, sStage ξ.val := by
  simp [sStage, sPair, Ordinal.limitRecOn_limit _ _ _ _ ho]

theorem sOrder_of_isSuccLimit {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    sOrder o = ⋃ ξ : Set.Iio o, sOrder ξ.val := by
  simp [sOrder, sPair, Ordinal.limitRecOn_limit _ _ _ _ ho]

/-- Every stage `sStage ν` is transitive. -/
theorem isTransitive_sStage (ν : Ordinal.{u}) : (sStage ν).IsTransitive := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [sStage_zero]; exact isTransitive_empty
  | add_one ν ih =>
    rw [sStage_add_one]
    refine isTransitive_basisStep fun z hz w hw ↦ ?_
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact mem_insert_of_mem _ hw
    · exact mem_insert_of_mem _ (ih.mem_trans hw hz)
  | limit o ho ih =>
    rw [sStage_of_isSuccLimit ho]
    intro x hx y hy
    obtain ⟨ξ, hxξ⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨ξ, (ih ξ.val ξ.property).mem_trans hy hxξ⟩

/-- Cumulative monotonicity of `sStage`: `ξ ≤ ν → sStage ξ ⊆ sStage ν`. -/
theorem sStage_subset_of_le {ξ ν : Ordinal.{u}} (h : ξ ≤ ν) : sStage ξ ⊆ sStage ν := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp h]
  | add_one ν ih =>
    rcases h.lt_or_eq with hlt | rfl
    · intro x hx
      rw [sStage_add_one]
      exact subset_basisStep _ (mem_insert_of_mem _ (ih (Order.lt_add_one_iff.mp hlt) hx))
    · exact subset_rfl
  | limit o ho ih =>
    rcases h.eq_or_lt with rfl | hlt
    · exact subset_rfl
    · intro x hx; rw [sStage_of_isSuccLimit ho]
      exact mem_iUnion.mpr ⟨⟨ξ, hlt⟩, hx⟩

/-- Strict stage inclusion: `ξ < ν → sStage ξ ∈ sStage ν`. -/
theorem sStage_mem_of_lt {ξ ν : Ordinal.{u}} (h : ξ < ν) : sStage ξ ∈ sStage ν := by
  have h1 : sStage ξ ∈ sStage (ξ + 1) := by
    rw [sStage_add_one]
    exact subset_basisStep _ (mem_insert _ _)
  exact sStage_subset_of_le (Order.add_one_le_of_lt h) h1

/-- Every canonical stage order `sOrder ν` is a subset of `sStage ν × sStage ν`. -/
theorem sOrder_subset_prod (ν : Ordinal.{u}) : sOrder ν ⊆ (sStage ν).prod (sStage ν) := by
  induction ν using Ordinal.limitRecOn with
  | zero => simp
  | add_one ν _ => rw [sOrder_add_one, sStage_add_one]; exact sNextOrder_subset_prod _ _
  | limit o ho ih =>
    intro p hp
    rw [sOrder_of_isSuccLimit ho] at hp
    obtain ⟨ξ, hpξ⟩ := mem_iUnion.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (ih ξ.val ξ.property hpξ)
    exact pair_mem_prod.mpr
      ⟨sStage_subset_of_le ξ.property.le hx, sStage_subset_of_le ξ.property.le hy⟩

/-- Monotonicity of `sOrder`: `ξ ≤ ν → sOrder ξ ⊆ sOrder ν`. -/
theorem sOrder_subset_of_le {ξ ν : Ordinal.{u}} (h : ξ ≤ ν) : sOrder ξ ⊆ sOrder ν := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp h]
  | add_one ν ih =>
    rcases h.lt_or_eq with hlt | rfl
    · intro p hp
      have hpν : p ∈ sOrder ν := ih (Order.lt_add_one_iff.mp hlt) hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (sOrder_subset_prod ν hpν)
      rw [sOrder_add_one, pair_mem_sNextOrder_iff]
      refine ⟨subset_basisStep _ (mem_insert_of_mem _ hx),
        subset_basisStep _ (mem_insert_of_mem _ hy),
        Or.inl ⟨mem_insert_of_mem _ hx, mem_insert_of_mem _ hy, mem_union.mpr (Or.inl hpν)⟩⟩
    · exact subset_rfl
  | limit o ho ih =>
    rcases h.eq_or_lt with rfl | hlt
    · exact subset_rfl
    · intro p hp; rw [sOrder_of_isSuccLimit ho]
      exact mem_iUnion.mpr ⟨⟨ξ, hlt⟩, hp⟩

/-- Every earlier stage `sStage ξ` (`ξ ≤ ν`) is an initial segment of `(sStage ν, sOrder ν)`. -/
theorem sStage_initSeg_sOrder {ξ ν : Ordinal.{u}} (hξν : ξ ≤ ν) {x y : ZFSet.{u}}
    (hy : y ∈ sStage ξ) (hxy : pair x y ∈ sOrder ν) : x ∈ sStage ξ ∧ pair x y ∈ sOrder ξ := by
  induction ν using Ordinal.limitRecOn with
  | zero =>
    have hξ0 : ξ = 0 := nonpos_iff_eq_zero.mp hξν
    subst hξ0
    exact ⟨(pair_mem_prod.mp (sOrder_subset_prod 0 hxy)).1, hxy⟩
  | add_one ν ih =>
    rcases hξν.lt_or_eq with hlt | rfl
    · have hle : ξ ≤ ν := Order.lt_add_one_iff.mp hlt
      rw [sOrder_add_one, pair_mem_sNextOrder_iff] at hxy
      have hyν : y ∈ sStage ν := sStage_subset_of_le hle hy
      have hyu : y ∈ insert (sStage ν) (sStage ν) := mem_insert_of_mem _ hyν
      rcases hxy.2.2 with ⟨hxu, _, hxyu⟩ | ⟨_, hny⟩ | ⟨_, hny, _⟩
      · rcases mem_union.mp hxyu with hxyν | htop
        · exact ih hle hxyν
        · obtain ⟨_, _, b, hb, hp⟩ := mem_prod.mp htop
          obtain ⟨_, rfl⟩ := pair_injective hp
          rw [mem_singleton.mp hb] at hyν
          exact (mem_irrefl _ hyν).elim
      · exact (hny hyu).elim
      · exact (hny hyu).elim
    · exact ⟨(pair_mem_prod.mp (sOrder_subset_prod _ hxy)).1, hxy⟩
  | limit o ho ih =>
    rcases hξν.eq_or_lt with rfl | hlt
    · exact ⟨(pair_mem_prod.mp (sOrder_subset_prod _ hxy)).1, hxy⟩
    · rw [sOrder_of_isSuccLimit ho] at hxy
      obtain ⟨ζ, hζ⟩ := mem_iUnion.mp hxy
      rcases le_total ξ ζ.val with hξζ | hζξ
      · exact ih ζ.val ζ.property hξζ hζ
      · exact ⟨(pair_mem_prod.mp (sOrder_subset_prod _ (sOrder_subset_of_le hζξ hζ))).1,
          sOrder_subset_of_le hζξ hζ⟩

/-- Coherence of `sOrder`: on elements of `sStage ξ`, `sOrder ν` agrees with `sOrder ξ`. -/
theorem pair_mem_sOrder_iff_of_le {ξ ν : Ordinal.{u}} (hξν : ξ ≤ ν) {x y : ZFSet.{u}}
    (hy : y ∈ sStage ξ) : pair x y ∈ sOrder ν ↔ pair x y ∈ sOrder ξ :=
  ⟨fun h ↦ (sStage_initSeg_sOrder hξν hy h).2, fun h ↦ sOrder_subset_of_le hξν h⟩

/-- Every canonical stage order `sOrder ν` is a strict well-order on `sStage ν`. -/
theorem isWellOrder_sOrder (ν : Ordinal.{u}) :
    IsWellOrder (sStage ν) (fun x y : sStage ν ↦ pair x.val y.val ∈ sOrder ν) := by
  induction ν using Ordinal.limitRecOn with
  | zero =>
    exact @IsWellOrder.mk _ _
      ⟨fun x _ _ _ ↦ (notMem_empty x.val (sStage_zero ▸ x.property)).elim⟩
      (WellFounded.intro fun x ↦ (notMem_empty x.val (sStage_zero ▸ x.property)).elim)
  | add_one ν ih =>
    let u := insert (sStage ν) (sStage ν)
    let ru := sOrder ν ∪ prod (sStage ν) {sStage ν}
    have hru : IsWellOrder u (fun a b : u ↦ pair a.val b.val ∈ ru) := by
      have hself : sStage ν ∉ sStage ν := mem_irrefl _
      refine @IsWellOrder.mk _ _ ⟨fun a b hab hba ↦ ?_⟩ ?_
      · rcases mem_insert_iff.mp a.property with ha | ha <;>
          rcases mem_insert_iff.mp b.property with hb | hb
        · exact Subtype.ext (ha.trans hb.symm)
        · exact (hba (mem_union.mpr (Or.inr (pair_mem_prod.mpr ⟨hb, mem_singleton.mpr ha⟩)))).elim
        · exact (hab (mem_union.mpr (Or.inr (pair_mem_prod.mpr ⟨ha, mem_singleton.mpr hb⟩)))).elim
        · have heq : (⟨a.val, ha⟩ : sStage ν) = ⟨b.val, hb⟩ :=
            ih.trichotomous ⟨a.val, ha⟩ ⟨b.val, hb⟩
              (fun h ↦ hab (mem_union.mpr (Or.inl h)))
              (fun h ↦ hba (mem_union.mpr (Or.inl h)))
          exact Subtype.ext (Subtype.mk.inj heq)
      · have hAccOld : ∀ a : sStage ν, Acc (fun z w : u ↦ pair z.val w.val ∈ ru)
            ⟨a.val, mem_insert_of_mem _ a.property⟩ := fun a ↦ by
          induction a using ih.wf.induction with
          | h a iha =>
            refine Acc.intro _ fun y hy ↦ ?_
            rcases mem_union.mp hy with hyν | htop
            · exact iha ⟨y.val, (pair_mem_prod.mp (sOrder_subset_prod ν hyν)).1⟩ hyν
            · have haEq : a.val = sStage ν := mem_singleton.mp (pair_mem_prod.mp htop).2
              have ha2 : a.val ∈ sStage ν := a.property
              rw [haEq] at ha2
              exact (hself ha2).elim
        refine WellFounded.intro fun x ↦ ?_
        rcases mem_insert_iff.mp x.property with hx | hx
        · refine Acc.intro _ fun y hy ↦ ?_
          rcases mem_union.mp hy with hyν | htop
          · exact hAccOld ⟨y.val, (pair_mem_prod.mp (sOrder_subset_prod ν hyν)).1⟩
          · exact hAccOld ⟨y.val, (pair_mem_prod.mp htop).1⟩
        · exact hAccOld ⟨x.val, hx⟩
    rw [sStage_add_one, sOrder_add_one]
    exact isWellOrder_sNextOrder hru
  | limit o ho ih =>
    refine @IsWellOrder.mk _ _ ⟨fun x y hxy hyx ↦ ?_⟩ ?_
    · have hx2 : x.val ∈ ⋃ ξ : Set.Iio o, sStage ξ.val :=
        Eq.mp (congrArg (x.val ∈ ·) (sStage_of_isSuccLimit ho)) x.property
      have hy2 : y.val ∈ ⋃ ξ : Set.Iio o, sStage ξ.val :=
        Eq.mp (congrArg (y.val ∈ ·) (sStage_of_isSuccLimit ho)) y.property
      obtain ⟨ξ₁, hx₁⟩ := mem_iUnion.mp hx2
      obtain ⟨ξ₂, hy₂⟩ := mem_iUnion.mp hy2
      let ζ := max ξ₁.val ξ₂.val
      have hζo : ζ < o := max_lt ξ₁.property ξ₂.property
      have hxζ : x.val ∈ sStage ζ := sStage_subset_of_le (le_max_left _ _) hx₁
      have hyζ : y.val ∈ sStage ζ := sStage_subset_of_le (le_max_right _ _) hy₂
      have heq : (⟨x.val, hxζ⟩ : sStage ζ) = ⟨y.val, hyζ⟩ :=
        (ih ζ hζo).trichotomous ⟨x.val, hxζ⟩ ⟨y.val, hyζ⟩
          (fun h ↦ hxy (sOrder_subset_of_le hζo.le h))
          (fun h ↦ hyx (sOrder_subset_of_le hζo.le h))
      exact Subtype.ext (Subtype.mk.inj heq)
    · refine WellFounded.intro fun x ↦ ?_
      have hx_mem : x.val ∈ ⋃ ξ : Set.Iio o, sStage ξ.val :=
        Eq.mp (congrArg (x.val ∈ ·) (sStage_of_isSuccLimit ho)) x.property
      obtain ⟨ξ, hxξ⟩ := mem_iUnion.mp hx_mem
      have hAcc : ∀ a : sStage ξ.val, Acc (fun z w : sStage o ↦ pair z.val w.val ∈ sOrder o)
          ⟨a.val, sStage_subset_of_le ξ.property.le a.property⟩ := fun a ↦ by
        induction a using (ih ξ.val ξ.property).wf.induction with
        | h a iha =>
          refine Acc.intro _ fun y hy ↦ ?_
          obtain ⟨hyξ, hya⟩ := sStage_initSeg_sOrder ξ.property.le a.property hy
          exact iha ⟨y.val, hyξ⟩ hya
      exact hAcc ⟨x.val, hxξ⟩

/-- **Fundamental Identity of Jensen's $S$-Hierarchy**: `sStage (ω * α) = jensen α` for every
ordinal `α`. -/
theorem sStage_omega0_mul (α : Ordinal.{u}) : sStage (Ordinal.omega0 * α) = jensen α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih =>
    have hstep : ∀ n : ℕ, sStage (Ordinal.omega0 * α + (n : Ordinal.{u})) ∈ jensen (α + 1) := by
      intro n; induction n with
      | zero =>
        rw [Nat.cast_zero, add_zero, ih, jensen_add_one]
        exact subset_rudClosure _ (mem_insert _ _)
      | succ n ihn =>
        have hEq : Ordinal.omega0 * α + ((n + 1 : ℕ) : Ordinal.{u}) =
            (Ordinal.omega0 * α + (n : Ordinal.{u})) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, add_assoc]
        rw [hEq, sStage_add_one]
        have hpos : (0 : Ordinal.{u}) < α + 1 :=
          (zero_le (a := α)).trans_lt (Order.lt_add_one_iff.mpr le_rfl)
        have hrc : (jensen (α + 1)).IsRudClosedSet := isRudClosedSet_jensen_of_pos hpos
        exact hrc isRudimentary_basisStep ![insert _ _]
          (Fin.forall_fin_one.mpr (hrc.succ_mem ihn))
    have hlim : IsSuccLimit (Ordinal.omega0 * (α + 1)) := by
      rw [mul_add, mul_one]
      exact Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
    have hsub1 : sStage (Ordinal.omega0 * (α + 1)) ⊆ jensen (α + 1) := by
      intro x hx
      rw [sStage_of_isSuccLimit hlim] at hx
      obtain ⟨ξ, hxξ⟩ := mem_iUnion.mp hx
      have hlt : ξ.val < Ordinal.omega0 * α + Ordinal.omega0 := by
        simpa [mul_add, mul_one] using ξ.property
      by_cases hle : ξ.val ≤ Ordinal.omega0 * α
      · exact (isTransitive_jensen (α + 1)).mem_trans (sStage_subset_of_le hle hxξ)
          (by simpa using hstep 0)
      · have hgt : Ordinal.omega0 * α < ξ.val := lt_of_not_ge hle
        have hdiff : ξ.val - Ordinal.omega0 * α < Ordinal.omega0 := by
          rw [← add_lt_add_iff_left (Ordinal.omega0 * α), Ordinal.add_sub_cancel_of_le hgt.le]
          exact hlt
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiff
        have hξEq : ξ.val = Ordinal.omega0 * α + (n : Ordinal.{u}) := by
          rw [← hn, Ordinal.add_sub_cancel_of_le hgt.le]
        exact (isTransitive_jensen (α + 1)).mem_trans (hξEq ▸ hxξ) (hstep n)
    have hsub2 : jensen (α + 1) ⊆ sStage (Ordinal.omega0 * (α + 1)) := by
      rw [jensen_add_one]
      refine rudClosure_subset ?_ ?_
      · refine isRudClosedSet_of_closed_basisOp (isTransitive_sStage _) ?_ ?_
        · have h0 : (0 : Ordinal.{u}) < Ordinal.omega0 * (α + 1) := hlim.pos
          exact sStage_zero ▸ sStage_mem_of_lt h0
        · intro i a b ha hb
          rw [sStage_of_isSuccLimit hlim] at ha hb ⊢
          obtain ⟨ξ₁, ha₁⟩ := mem_iUnion.mp ha
          obtain ⟨ξ₂, hb₂⟩ := mem_iUnion.mp hb
          let ζ := max ξ₁.val ξ₂.val
          have hζ : ζ + 1 < Ordinal.omega0 * (α + 1) :=
              hlim.add_one_lt (max_lt ξ₁.property ξ₂.property)
          refine mem_iUnion.mpr ⟨⟨ζ + 1, hζ⟩, ?_⟩
          rw [sStage_add_one]
          exact basisOp_mem_basisStep i
            (mem_insert_of_mem _ (sStage_subset_of_le (le_max_left _ _) ha₁))
            (mem_insert_of_mem _ (sStage_subset_of_le (le_max_right _ _) hb₂))
      · have hlt1 : Ordinal.omega0 * α + 1 < Ordinal.omega0 * (α + 1) := by
          rw [mul_add, mul_one, add_lt_add_iff_left]
          exact Ordinal.one_lt_omega0
        intro z hz
        rw [← ih] at hz
        exact sStage_subset_of_le hlt1.le (by rw [sStage_add_one]; exact subset_basisStep _ hz)
    exact subset_antisymm hsub1 hsub2
  | limit o ho ih =>
    have hlim : IsSuccLimit (Ordinal.omega0 * o) :=
      Ordinal.isSuccLimit_mul_right Ordinal.omega0_pos ho
    rw [sStage_of_isSuccLimit hlim, jensen_of_isSuccLimit ho]
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨ξ, hξ⟩, hx⟩
      have hdiv : ξ / Ordinal.omega0 < o :=
        (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hξ
      have hβ : ξ / Ordinal.omega0 + 1 < o := ho.add_one_lt hdiv
      have hξle : ξ ≤ Ordinal.omega0 * (ξ / Ordinal.omega0 + 1) := by
        have hlt := Ordinal.lt_mul_succ_div ξ Ordinal.omega0_pos.ne'
        simpa [Order.succ_eq_add_one] using hlt.le
      exact ⟨⟨ξ / Ordinal.omega0 + 1, hβ⟩,
        ih _ hβ ▸ sStage_subset_of_le hξle hx⟩
    · rintro ⟨⟨β, hβ⟩, hx⟩
      exact ⟨⟨Ordinal.omega0 * β, mul_lt_mul_of_pos_left hβ Ordinal.omega0_pos⟩,
        ih β hβ ▸ hx⟩

/-- Every finite stage `sStage n` belongs to `jensen 1 = V_ω` (and is hence hereditarily finite). -/
theorem sStage_nat_mem_jensen_one (n : ℕ) : sStage (n : Ordinal.{u}) ∈ jensen 1 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, sStage_zero]
    exact (isRudClosedSet_jensen_of_pos zero_lt_one).empty_mem
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, sStage_add_one]
    have hrc := isRudClosedSet_jensen_of_pos.{u} zero_lt_one
    exact hrc isRudimentary_basisStep ![insert _ _] (Fin.forall_fin_one.mpr (hrc.succ_mem ih))

/-- Every finite stage `sStage n` has cardinality `< ℵ₀`. -/
theorem card_sStage_nat_lt_aleph0 (n : ℕ) : (sStage (n : Ordinal.{u})).card < ℵ₀ := by
  have hm : sStage (n : Ordinal.{u}) ∈ hereditarilyLT (ℵ₀ : Cardinal.{u}) := by
    have h := sStage_nat_mem_jensen_one.{u} n
    rwa [jensen_one, ← constructible_omega0, constructible_omega0_eq_hereditarilyLT_aleph0] at h
  exact (mem_hereditarilyLT_iff.mp hm).2.card_lt

/-- The cumulative sequence `sOrdSeq ν = {pair ξ.toZFSet (pair (sStage ξ) (sOrder ξ)) | ξ ≤ ν}`. -/
noncomputable def sOrdSeq (ν : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ ξ : Set.Iic ν, ({pair ξ.val.toZFSet (pair (sStage ξ.val) (sOrder ξ.val))} : ZFSet.{u})

/-- Definitional unfolding of `ZFSet.sOrdSeq`. -/
theorem sOrdSeq_def (ν : Ordinal.{u}) :
    sOrdSeq ν =
      ⋃ ξ : Set.Iic ν, ({pair ξ.val.toZFSet (pair (sStage ξ.val)
          (sOrder ξ.val))} : ZFSet.{u}) := rfl

@[simp, grind =] theorem mem_sOrdSeq_iff {ν : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ sOrdSeq ν ↔ ∃ ξ ≤ ν, p = pair ξ.toZFSet (pair (sStage ξ) (sOrder ξ)) := by
  simp only [sOrdSeq_def, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨ξ, h⟩ ↦ ⟨ξ.val, ξ.property, h⟩, fun ⟨ξ, hξ, h⟩ ↦ ⟨⟨ξ, hξ⟩, h⟩⟩

theorem pair_mem_sOrdSeq_iff {ν ξ : Ordinal.{u}} {q : ZFSet.{u}} :
    pair ξ.toZFSet q ∈ sOrdSeq ν ↔ ξ ≤ ν ∧ q = pair (sStage ξ) (sOrder ξ) := by
  rw [mem_sOrdSeq_iff]
  constructor
  · rintro ⟨η, hη, hp⟩
    obtain ⟨h1, h2⟩ := pair_injective hp
    have heq := Ordinal.toZFSet_injective h1
    subst heq
    exact ⟨hη, h2⟩
  · rintro ⟨hξ, rfl⟩
    exact ⟨ξ, hξ, rfl⟩

/-- `sOrdSeq 0 = {pair ∅ (pair ∅ ∅)}`. -/
@[simp] theorem sOrdSeq_zero : sOrdSeq (0 : Ordinal.{u}) = {pair ∅ (pair ∅ ∅)} := by
  ext p; rw [mem_sOrdSeq_iff, mem_singleton]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rw [nonpos_iff_eq_zero.mp hξ]; simp
  · rintro rfl; exact ⟨0, le_rfl, by simp⟩

/-- Successor formula for `sOrdSeq`. -/
theorem sOrdSeq_add_one (ν : Ordinal.{u}) :
    sOrdSeq (ν + 1) =
      insert (pair (ν + 1).toZFSet (pair (sStage (ν + 1)) (sOrder (ν + 1)))) (sOrdSeq ν) := by
  ext p; simp only [mem_sOrdSeq_iff, mem_insert_iff]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rcases hξ.lt_or_eq with hlt | rfl
    · exact Or.inr ⟨ξ, Order.lt_add_one_iff.mp hlt, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨ξ, hξ, rfl⟩)
    · exact ⟨ν + 1, le_rfl, rfl⟩
    · exact ⟨ξ, hξ.trans le_self_add, rfl⟩

/-- Limit formula for `sOrdSeq`. -/
theorem sOrdSeq_of_isSuccLimit {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    sOrdSeq o = insert (pair o.toZFSet (pair (sStage o) (sOrder o)))
      (⋃ ξ : Set.Iio o, sOrdSeq ξ.val) := by
  ext p; simp only [mem_sOrdSeq_iff, mem_insert_iff, mem_iUnion]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rcases hξ.eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨ξ, hlt⟩, ξ, le_rfl, rfl⟩
  · rintro (rfl | ⟨⟨ξ, hξ⟩, η, hηξ, rfl⟩)
    · exact ⟨o, le_rfl, rfl⟩
    · exact ⟨η, (hηξ.trans_lt hξ).le, rfl⟩

end ZFSet

