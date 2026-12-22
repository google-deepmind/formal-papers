module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.DiscretePoly

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import PaperLib.GroupTheory.SubgroupGrowth.Polycyclic

/-!
# Polynomial Normal Forms on Central Cyclic Series

This module establishes universal polynomial normal forms for multiplication, signed discrete
products (`PaperLib.prodZ`), and iterated series-central automorphisms on any group `G` equipped
with a `PaperLib.CentralCyclicSeries G r`. The degree bounds depend **only** on the series length
`r`, completely independently of the orders of the cyclic quotients.

As a consequence (`PaperLib.centralCyclicSeries_wordProd_delta_eq_one`), whenever
`f m = y_1^m ⋯ y_L^m` lands in an abelian member `C.sub t` of a central cyclic series of length `r`
for all `m : ℤ`, the `(D + 1)`-st iterated group difference `groupDelta^[D + 1] f` vanishes
identically for `D = centralPolyDeltaBound r L`.

We also provide `PaperLib.CentralCyclicSeries.extend_step` and
`PaperLib.exists_centralCyclicSeries_of_fg_isNilpotent_through` to refine central series with
finitely generated quotients into central cyclic series passing through a distinguished subgroup.

## References

* P. Hall, *Nilpotent Groups*, Queen Mary College Mathematics Notes, 1957 (reprinted as
  *The Edmonton Notes on Nilpotent Groups*, Queen Mary College, 1969).
* D. Segal, *Polycyclic Groups*, Cambridge Tracts in Mathematics **82**, Cambridge Univ. Press,
  1983. DOI: `10.1017/CBO9780511565953`.
* D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series **361**, Cambridge
  Univ. Press, 2009, Ch. 4.
-/

public section

open scoped commutatorElement BigOperators

namespace PaperLib

/-! ### Section 1: Signed Discrete Products and Central Cyclic Series -/

section CentralCyclicDefs

/-- Signed discrete product `prodZ u : ℤ → G` satisfying `prodZ u 0 = 1` and
`prodZ u (z + 1) = prodZ u z * u z` for all `z : ℤ`. -/
def prodZ {G : Type*} [Group G] (u : ℤ → G) : ℤ → G
  | Int.ofNat n => (List.ofFn fun i : Fin n ↦ u (i : ℤ)).prod
  | Int.negSucc n => ((List.ofFn fun i : Fin (n + 1) ↦ u (-(n + 1 : ℤ) + (i : ℤ))).prod)⁻¹

theorem prodZ_zero {G : Type*} [Group G] (u : ℤ → G) : prodZ u 0 = 1 := by
  simp [prodZ]

theorem prodZ_add_one {G : Type*} [Group G] (u : ℤ → G) (z : ℤ) :
    prodZ u (z + 1) = prodZ u z * u z := by
  cases z with
  | ofNat n =>
    change prodZ u (Int.ofNat (n + 1)) = _
    simp only [prodZ, List.ofFn_succ', List.prod_concat]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change prodZ u (Int.ofNat 0) = _
      simp [prodZ]
    | succ k =>
      have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [h1]
      simp only [prodZ]
      have hlist :
          (List.ofFn fun i : Fin (k + 2) ↦ u (-((k + 1 : ℕ) + 1 : ℤ) + (i : ℤ))) =
            u (Int.negSucc (k + 1)) ::
              (List.ofFn fun i : Fin (k + 1) ↦ u (-((k : ℕ) + 1 : ℤ) + (i : ℤ))) := by
        rw [List.ofFn_succ]
        congr 1
        · congr 1
          funext i
          congr 1
          simp only [Fin.val_succ]
          push_cast
          ring
      rw [hlist, List.prod_cons, mul_inv_rev]
      group

theorem map_prodZ {G H : Type*} [Group G] [Group H] (f : G →* H) (u : ℤ → G) (z : ℤ) :
    f (prodZ u z) = prodZ (fun i ↦ f (u i)) z := by
  cases z with
  | ofNat n =>
    simp only [prodZ, map_list_prod, List.map_ofFn, Function.comp_def]
  | negSucc n =>
    simp only [prodZ, map_inv, map_list_prod, List.map_ofFn, Function.comp_def]

theorem prodZ_const {G : Type*} [Group G] (y : G) (z : ℤ) :
    prodZ (fun _ ↦ y) z = y ^ z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [prodZ_zero]
  · intro i ih
    rw [prodZ_add_one, ih, zpow_add_one]
  · intro i ih
    have h1 := prodZ_add_one (fun _ ↦ y) (-(i : ℤ) - 1)
    have h2 : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
    rw [h2] at h1
    have h3 : y ^ (-(i : ℤ)) = y ^ (-(i : ℤ) - 1) * y := by
      rw [← zpow_add_one, h2]
    rw [ih] at h1
    exact mul_right_cancel (h1.symm.trans h3)

/-- A central cyclic series of length `r` in a group `G`, with generators `gen : Fin r → G`. -/
structure CentralCyclicSeries (G : Type*) [Group G] (r : ℕ) where
  /-- The ascending chain of normal subgroups `⊥ = sub 0 ≤ sub 1 ≤ ... ≤ sub r = ⊤`. -/
  sub : Fin (r + 1) → Subgroup G
  /-- Chosen cyclic step generators `gen j ∈ sub (j + 1)`. -/
  gen : Fin r → G
  bot_eq : sub 0 = ⊥
  top_eq : sub (Fin.last r) = ⊤
  mono : ∀ j : Fin r, sub j.castSucc ≤ sub j.succ
  normal : ∀ j : Fin (r + 1), (sub j).Normal
  central : ∀ j : Fin r, ∀ x ∈ sub j.succ, ∀ g : G, ⁅x, g⁆ ∈ sub j.castSucc
  gen_mem : ∀ j : Fin r, gen j ∈ sub j.succ
  gen_cover : ∀ j : Fin r, ∀ x ∈ sub j.succ, ∃ u ∈ sub j.castSucc, ∃ k : ℤ, x = u * gen j ^ k

theorem CentralCyclicSeries.sub_mono {G : Type*} [Group G] {r : ℕ}
    (C : CentralCyclicSeries G r) {a b : Fin (r + 1)} (hab : a ≤ b) :
    C.sub a ≤ C.sub b := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction n generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    rw [heq]
  | succ n ih =>
    let b' : Fin r := ⟨b.val - 1, by omega⟩
    have hb'_succ : b'.succ = b := Fin.ext (by dsimp [b']; omega)
    have hab' : a ≤ b'.castSucc := by rw [Fin.le_def]; dsimp [b']; omega
    exact (ih hab' (by dsimp [b']; omega)).trans (hb'_succ ▸ C.mono b')

/-- Ascending collected product `e 0 ^ P 0 * e 1 ^ P 1 * ⋯ * e (r - 1) ^ P (r - 1)`. -/
def collectedProd {G : Type*} [Group G] {r : ℕ} (e : Fin r → G) (P : Fin r → ℤ) : G :=
  (List.ofFn fun j : Fin r ↦ e j ^ P j).prod

theorem collectedProd_eq {G : Type*} [Group G] {r : ℕ} (e : Fin r → G) (P : Fin r → ℤ) :
    collectedProd e P = (List.ofFn fun j : Fin r ↦ e j ^ P j).prod := by
  simp only [collectedProd]

/-- A function `u : (Fin m → ℤ) → G` is in polynomial normal form of degree `≤ d` with respect to
generators `e : Fin r → G` if `u a = ∏ j, e j ^ P j a` with each `P j` of degree `≤ d`. -/
def HasPolyNormalForm {G : Type*} [Group G] {r m : ℕ} (e : Fin r → G) (d : ℕ)
    (u : (Fin m → ℤ) → G) : Prop :=
  ∃ P : Fin r → (Fin m → ℤ) → ℤ,
    (∀ j, IsMvRatPolyDeg d (P j)) ∧ ∀ a, u a = collectedProd e (fun j ↦ P j a)

theorem HasPolyNormalForm.mono {G : Type*} [Group G] {r m d₁ d₂ : ℕ} {e : Fin r → G}
    {u : (Fin m → ℤ) → G} (h : HasPolyNormalForm e d₁ u) (hle : d₁ ≤ d₂) :
    HasPolyNormalForm e d₂ u :=
  let ⟨P, hP, hu⟩ := h
  ⟨P, fun j ↦ (hP j).mono hle, hu⟩

theorem HasPolyNormalForm.comp {G : Type*} [Group G] {r m m' d q : ℕ} {e : Fin r → G}
    {u : (Fin m' → ℤ) → G} {Q : Fin m' → (Fin m → ℤ) → ℤ}
    (hu : HasPolyNormalForm e d u) (hQ : ∀ j, IsMvRatPolyDeg q (Q j)) :
    HasPolyNormalForm e (d * q) (fun a ↦ u (fun j ↦ Q j a)) :=
  let ⟨P, hP, hPu⟩ := hu
  ⟨fun k a ↦ P k (fun j ↦ Q j a), fun k ↦ (hP k).comp hQ, fun _ ↦ hPu _⟩

/-- Every element of a group with a central cyclic series admits a collected product
representation. -/
theorem CentralCyclicSeries.exists_collectedProd {G : Type*} [Group G] {r : ℕ}
    (C : CentralCyclicSeries G r) (x : G) :
    ∃ c : Fin r → ℤ, x = collectedProd C.gen c := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ r) (x : G), x ∈ C.sub ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ c : Fin r → ℤ, (∀ j : Fin r, k ≤ j.val → c j = 0) ∧ x = collectedProd C.gen c by
    have hx : x ∈ C.sub (Fin.last r) := by rw [C.top_eq]; trivial
    obtain ⟨c, _, hc⟩ := h r le_rfl x hx
    exact ⟨c, hc⟩
  intro k
  induction k with
  | zero =>
    intro _ x hx
    have hx1 : x = 1 := by
      have : x ∈ (⊥ : Subgroup G) := C.bot_eq ▸ hx
      exact Subgroup.mem_bot.mp this
    refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, ?_⟩
    simp [hx1, collectedProd]
  | succ k ih =>
    intro hk x hx
    let j : Fin r := ⟨k, hk⟩
    have hj_succ : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)) = j.succ := rfl
    rw [hj_succ] at hx
    obtain ⟨u, hu, t, rfl⟩ := C.gen_cover j x hx
    obtain ⟨c, hc0, hcu⟩ := ih (Nat.le_of_succ_le hk) u hu
    refine ⟨Function.update c j t, fun i hi ↦ ?_, ?_⟩
    · have hne : i ≠ j := by
        intro heq; have hval : i.val = j.val := congrArg Fin.val heq; dsimp [j] at hval; omega
      rw [Function.update_of_ne hne]
      exact hc0 i (Nat.le_of_succ_le hi)
    · rw [hcu]
      simp only [collectedProd]
      have hsplit : ∀ (f : Fin r → G),
          (List.ofFn f).prod =
            (List.ofFn fun i : Fin k ↦ f ⟨i.val, lt_trans i.isLt hk⟩).prod * f j *
              (List.ofFn fun i : Fin (r - (k + 1)) ↦ f ⟨k + 1 + i.val, by omega⟩).prod := by
        intro f
        let L1 := List.ofFn fun i : Fin k ↦ f ⟨i.val, lt_trans i.isLt hk⟩
        let L2 := [f j]
        let L3 := List.ofFn fun i : Fin (r - (k + 1)) ↦ f ⟨k + 1 + i.val, by omega⟩
        have heq : List.ofFn f = L1 ++ L2 ++ L3 := by
          refine List.ext_getElem (by simp [L1, L2, L3]; omega) fun n hn1 hn2 ↦ ?_
          simp only [List.getElem_ofFn, List.append_assoc]
          by_cases hnk : n < k
          · rw [List.getElem_append_left (by simp [L1, hnk])]
            simp [L1]
          · rw [List.getElem_append_right (by simp [L1]; omega)]
            simp only [L1, List.length_ofFn]
            by_cases hneq : n = k
            · subst hneq
              simp [L2, j]
            · rw [List.getElem_append_right (by simp [L2]; omega)]
              simp only [L2, List.length_cons, List.length_nil, L3, List.getElem_ofFn]
              congr 1
              apply Fin.ext
              dsimp
              omega
        rw [heq, List.prod_append, List.prod_append]
        simp [L1, L2, L3]
      rw [hsplit (fun i ↦ C.gen i ^ c i), hsplit (fun i ↦ C.gen i ^ Function.update c j t i)]
      have hL1 :
          (List.ofFn fun i : Fin k ↦
            C.gen ⟨i.val, lt_trans i.isLt hk⟩ ^ c ⟨i.val, lt_trans i.isLt hk⟩) =
          (List.ofFn fun i : Fin k ↦
            C.gen ⟨i.val, lt_trans i.isLt hk⟩ ^
              Function.update c j t ⟨i.val, lt_trans i.isLt hk⟩) := by
        refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
        have hne : (⟨i.val, lt_trans i.isLt hk⟩ : Fin r) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
        rw [Function.update_of_ne hne]
      have hL3a :
          (List.ofFn fun i : Fin (r - (k + 1)) ↦
            C.gen ⟨k + 1 + i.val, by omega⟩ ^ c ⟨k + 1 + i.val, by omega⟩).prod = 1 := by
        refine List.prod_eq_one fun g hg ↦ ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
        rw [hc0 _ (by dsimp; omega), zpow_zero]
      have hL3b :
          (List.ofFn fun i : Fin (r - (k + 1)) ↦
            C.gen ⟨k + 1 + i.val, by omega⟩ ^
              Function.update c j t ⟨k + 1 + i.val, by omega⟩).prod = 1 := by
        refine List.prod_eq_one fun g hg ↦ ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
        have hne : (⟨k + 1 + i.val, by omega⟩ : Fin r) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
        rw [Function.update_of_ne hne, hc0 _ (by dsimp; omega), zpow_zero]
      rw [hL1, hL3a, hL3b, hc0 j le_rfl, Function.update_self, zpow_zero, mul_one, mul_one, mul_one]

/-- A series-central automorphism of a group with a central cyclic series preserves every member
of the series and acts trivially on each cyclic quotient. -/
def IsSeriesCentralAut {G : Type*} [Group G] {r : ℕ} (C : CentralCyclicSeries G r)
    (α : G ≃* G) : Prop :=
  (∀ j : Fin (r + 1), ∀ x ∈ C.sub j, α x ∈ C.sub j ∧ α.symm x ∈ C.sub j) ∧
  (∀ j : Fin r, ∀ x ∈ C.sub j.succ, x⁻¹ * α x ∈ C.sub j.castSucc)

/-- Truncate a central cyclic series of length `k + 1` to the normal subgroup
`C.sub (Fin.last k).castSucc`. -/
def CentralCyclicSeries.truncate {G : Type*} [Group G] {k : ℕ}
    (C : CentralCyclicSeries G (k + 1)) :
    CentralCyclicSeries (C.sub (Fin.last k).castSucc) k where
  sub j := (C.sub j.castSucc).subgroupOf (C.sub (Fin.last k).castSucc)
  gen j := ⟨C.gen j.castSucc,
    C.sub_mono (Fin.le_def.mpr (by dsimp; omega)) (C.gen_mem j.castSucc)⟩
  bot_eq := by ext ⟨x, _⟩; simp [C.bot_eq]
  top_eq := by ext ⟨x, hx⟩; simp
  mono j := fun ⟨x, _⟩ hx' ↦ C.mono j.castSucc hx'
  normal j := by
    have : (C.sub j.castSucc).Normal := C.normal j.castSucc
    exact Subgroup.normal_subgroupOf
  central j := fun ⟨x, _⟩ hx' ⟨g, _⟩ ↦ C.central j.castSucc x hx' g
  gen_mem j := C.gen_mem j.castSucc
  gen_cover j := by
    rintro ⟨x, hx⟩ hx'
    obtain ⟨u, hu, t, hxt⟩ := C.gen_cover j.castSucc x hx'
    have hgen_mem : C.gen j.castSucc ∈ C.sub (Fin.last k).castSucc :=
      C.sub_mono (Fin.le_def.mpr (by dsimp; omega)) (C.gen_mem j.castSucc)
    have hu_top : u ∈ C.sub (Fin.last k).castSucc := by
      have h1 : x * (C.gen j.castSucc ^ t)⁻¹ = u := by rw [hxt]; group
      rw [← h1]
      exact (C.sub (Fin.last k).castSucc).mul_mem hx
        ((C.sub (Fin.last k).castSucc).inv_mem ((C.sub (Fin.last k).castSucc).zpow_mem hgen_mem t))
    exact ⟨⟨u, hu_top⟩, hu, t, Subtype.ext hxt⟩

private theorem collectedProd_succ {G : Type*} [Group G] {k : ℕ}
    (C : CentralCyclicSeries G (k + 1)) (P : Fin (k + 1) → ℤ) :
    collectedProd C.gen P =
      ((collectedProd C.truncate.gen (fun j : Fin k ↦ P j.castSucc) :
          C.sub (Fin.last k).castSucc) : G) *
        C.gen (Fin.last k) ^ P (Fin.last k) := by
  simp only [collectedProd, List.ofFn_succ', List.prod_concat]
  congr 1
  change (List.ofFn fun i : Fin k ↦ C.gen i.castSucc ^ P i.castSucc).prod =
    (C.sub (Fin.last k).castSucc).subtype
      (List.ofFn fun j : Fin k ↦ C.truncate.gen j ^ P j.castSucc).prod
  rw [map_list_prod]
  congr 1
  simp [CentralCyclicSeries.truncate, List.map_ofFn, Function.comp_def]

private theorem isSeriesCentralAut_conj {G : Type*} [Group G] {r : ℕ}
    (C : CentralCyclicSeries G r) (g : G) :
    IsSeriesCentralAut C (MulAut.conj g) := by
  refine ⟨fun j x hx ↦ ?_, fun j x hx ↦ ?_⟩
  · have hN : (C.sub j).Normal := C.normal j
    exact ⟨hN.conj_mem x hx g, hN.conj_mem' x hx g⟩
  · have h : x⁻¹ * (MulAut.conj g x) = ⁅x⁻¹, g⁆ := by
      simp [MulAut.conj_apply, commutatorElement_def]
      group
    rw [h]
    exact C.central j x⁻¹ ((C.sub j.succ).inv_mem hx) g

private theorem isSeriesCentralAut_restrict {G : Type*} [Group G] {k : ℕ}
    (C : CentralCyclicSeries G (k + 1)) {α : G ≃* G} (hα : IsSeriesCentralAut C α) :
    ∃ β : C.sub (Fin.last k).castSucc ≃* C.sub (Fin.last k).castSucc,
      (∀ x, (β x : G) = α x) ∧ IsSeriesCentralAut C.truncate β := by
  let H' := C.sub (Fin.last k).castSucc
  let β : H' ≃* H' :=
    { toFun := fun x ↦ ⟨α x, (hα.1 (Fin.last k).castSucc x.val x.property).1⟩
      invFun := fun x ↦ ⟨α.symm x, (hα.1 (Fin.last k).castSucc x.val x.property).2⟩
      left_inv := fun x ↦ Subtype.ext (α.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (α.apply_symm_apply x.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul α x.val y.val) }
  exact ⟨β, fun _ ↦ rfl, fun j x hx ↦ hα.1 j.castSucc x.val hx, fun j x hx ↦ hα.2 j.castSucc x.val
      hx⟩

private theorem aut_zpow_restrict {G : Type*} [Group G] {H : Subgroup G}
    (α : G ≃* G) (β : H ≃* H) (hβ : ∀ x : H, (β x : G) = α x) (z : ℤ) (x : H) :
    ((β ^ z) x : G) = (α ^ z) x := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp
  · intro i ih
    rw [add_comm (i : ℤ) 1, zpow_one_add, zpow_one_add]
    change (β ((β ^ (i : ℤ)) x) : G) = α ((α ^ (i : ℤ)) x)
    rw [hβ, ih]
  · intro i ih
    have hinv : ∀ y : H, (β.symm y : G) = α.symm y := fun y ↦ by
      apply α.injective
      rw [α.apply_symm_apply, ← hβ, β.apply_symm_apply]
    have hstep : -(i : ℤ) - 1 = (-1) + (-(i : ℤ)) := by ring
    rw [hstep, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one]
    change (β.symm ((β ^ (-(i : ℤ))) x) : G) = α.symm ((α ^ (-(i : ℤ))) x)
    rw [hinv, ih]

end CentralCyclicDefs

/-! ### Section 2: Universal Degree Bounds for Polynomial Normal Forms -/

section PolyNormalFormOps

/-- Universal degree bounds for multiplication, signed discrete product, and iterated
series-central automorphism action on a central cyclic series of length `r`. -/
def centralPolyBounds : ℕ → (ℕ → ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℕ)
  | 0 => (fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0)
  | k + 1 =>
    let (M, P, A) := centralPolyBounds k
    let M' (d₁ d₂ : ℕ) : ℕ := max (M d₁ (A d₂ d₁)) (max d₁ d₂)
    let P' (d : ℕ) : ℕ := max (P (A d (d + 1))) (d + 1)
    let wDeg : ℕ := P (A 0 1)
    let vDeg (q : ℕ) : ℕ := A (wDeg * q) 0
    let powDeg (d q : ℕ) : ℕ := P (A (vDeg q) 1) * max d 1
    let A' (d q : ℕ) : ℕ := max (M (A d q) (powDeg d q)) d
    (M', P', A')

/-- Universal polynomial degree bound for multiplication in a central cyclic series of length
`r`. -/
def centralMulDeg (r d₁ d₂ : ℕ) : ℕ := (centralPolyBounds r).1 d₁ d₂

/-- Universal polynomial degree bound for signed discrete products in length `r`. -/
def centralProdDeg (r d : ℕ) : ℕ := (centralPolyBounds r).2.1 d

/-- Universal polynomial degree bound for iterated series-central automorphisms in length `r`. -/
def centralAutDeg (r d q : ℕ) : ℕ := (centralPolyBounds r).2.2 d q

/-- Simultaneous induction proving universal polynomial degree bounds for multiplication,
signed discrete products, and iterated series-central automorphisms on any central cyclic series
of length `r`. -/
theorem centralCyclicSeries_poly_ops.{u} :
    ∀ r : ℕ,
      (∀ {G : Type u} [Group G] (C : CentralCyclicSeries G r) {m d₁ d₂ : ℕ}
        {u v : (Fin m → ℤ) → G},
        HasPolyNormalForm C.gen d₁ u → HasPolyNormalForm C.gen d₂ v →
        HasPolyNormalForm C.gen (centralMulDeg r d₁ d₂) (fun a ↦ u a * v a)) ∧
      (∀ {G : Type u} [Group G] (C : CentralCyclicSeries G r) {m d : ℕ}
        {u : (Fin (m + 1) → ℤ) → G},
        HasPolyNormalForm C.gen d u →
        HasPolyNormalForm C.gen (centralProdDeg r d)
          (fun a ↦ prodZ (fun i ↦ u (Fin.snoc (Fin.init a) i)) (a (Fin.last m)))) ∧
      (∀ {G : Type u} [Group G] (C : CentralCyclicSeries G r) (α : G ≃* G),
        IsSeriesCentralAut C α → ∀ {m d q : ℕ}
        {u : (Fin m → ℤ) → G} {Q : (Fin m → ℤ) → ℤ},
        HasPolyNormalForm C.gen d u → IsMvRatPolyDeg q Q →
        HasPolyNormalForm C.gen (centralAutDeg r d q) (fun a ↦ (α ^ Q a) (u a))) := by
  intro r
  induction r with
  | zero =>
    have htriv : ∀ {G : Type u} [Group G] (C : CentralCyclicSeries G 0) (g : G), g = 1 :=
      fun C g ↦ by
        have hg : g ∈ C.sub (Fin.last 0) := by rw [C.top_eq]; trivial
        exact Subgroup.mem_bot.mp (C.bot_eq ▸ hg)
    refine ⟨?_, ?_, ?_⟩
    · intro G _ C m d₁ d₂ u v _ _
      exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun a ↦ by simp [collectedProd, htriv C]⟩
    · intro G _ C m d u _
      exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun a ↦ by simp [collectedProd, htriv C]⟩
    · intro G _ C α _ m d q u Q _ _
      exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun a ↦ by simp [collectedProd, htriv C]⟩
  | succ k ih =>
    obtain ⟨ihMul, ihProd, ihAut⟩ := ih
    have assemble :
        ∀ {G : Type u} [Group G] (C : CentralCyclicSeries G (k + 1)) {m d₁ d₂ : ℕ}
          {u' : (Fin m → ℤ) → C.sub (Fin.last k).castSucc} {Ptop : (Fin m → ℤ) → ℤ},
          HasPolyNormalForm C.truncate.gen d₁ u' → IsMvRatPolyDeg d₂ Ptop →
          HasPolyNormalForm C.gen (max d₁ d₂)
            (fun a ↦ (u' a : G) * C.gen (Fin.last k) ^ Ptop a) := by
      intro G _ C m d₁ d₂ u' Ptop ⟨P', hP', hu'⟩ hPtop
      refine ⟨Fin.snoc P' Ptop, fun j ↦ ?_, fun a ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using hPtop.mono (le_max_right d₁ d₂)
        · simpa using (hP' i).mono (le_max_left d₁ d₂)
      · rw [collectedProd_succ]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hu' a]
    refine ⟨?_, ?_, ?_⟩
    · -- (1) Multiplication
      intro G _ C m d₁ d₂ u v ⟨Pu, hPu, hu⟩ ⟨Pv, hPv, hv⟩
      let x := C.gen (Fin.last k)
      let u' : (Fin m → ℤ) → C.sub (Fin.last k).castSucc :=
        fun a ↦ collectedProd C.truncate.gen (fun j ↦ Pu j.castSucc a)
      let v' : (Fin m → ℤ) → C.sub (Fin.last k).castSucc :=
        fun a ↦ collectedProd C.truncate.gen (fun j ↦ Pv j.castSucc a)
      have hu' : HasPolyNormalForm C.truncate.gen d₁ u' :=
        ⟨fun j ↦ Pu j.castSucc, fun j ↦ hPu j.castSucc, fun _ ↦ rfl⟩
      have hv' : HasPolyNormalForm C.truncate.gen d₂ v' :=
        ⟨fun j ↦ Pv j.castSucc, fun j ↦ hPv j.castSucc, fun _ ↦ rfl⟩
      obtain ⟨βx, hβx, hβx_cent⟩ := isSeriesCentralAut_restrict C (isSeriesCentralAut_conj C x)
      have hw' := ihAut C.truncate βx hβx_cent hv' (hPu (Fin.last k))
      have huv' := ihMul C.truncate hu' hw'
      have htop := (hPu (Fin.last k)).add (hPv (Fin.last k))
      have hres := assemble C huv' htop
      have heq :
          (fun a ↦ ((u' a * (βx ^ Pu (Fin.last k) a) (v' a) : C.sub (Fin.last k).castSucc) : G) *
            x ^ (Pu (Fin.last k) a + Pv (Fin.last k) a)) = fun a ↦ u a * v a := by
        funext a
        rw [hu a, hv a, collectedProd_succ, collectedProd_succ]
        change (u' a : G) * ((βx ^ Pu (Fin.last k) a) (v' a) : G) *
            x ^ (Pu (Fin.last k) a + Pv (Fin.last k) a) =
          (u' a : G) * x ^ Pu (Fin.last k) a * ((v' a : G) * x ^ Pv (Fin.last k) a)
        rw [aut_zpow_restrict (MulAut.conj x) βx hβx]
        have hconj : ((MulAut.conj x) ^ Pu (Fin.last k) a) (v' a : G) =
            x ^ Pu (Fin.last k) a * (v' a : G) * (x ^ Pu (Fin.last k) a)⁻¹ := by
          rw [← map_zpow (MulAut.conj : G →* MulAut G), MulAut.conj_apply]
        rw [hconj, zpow_add]
        group
      rw [← heq]
      exact hres
    · -- (2) Signed discrete product prodZ
      intro G _ C m d u ⟨Pu, hPu, hu⟩
      let x := C.gen (Fin.last k)
      let u' : (Fin (m + 1) → ℤ) → C.sub (Fin.last k).castSucc :=
        fun a ↦ collectedProd C.truncate.gen (fun j ↦ Pu j.castSucc a)
      have hu' : HasPolyNormalForm C.truncate.gen d u' :=
        ⟨fun j ↦ Pu j.castSucc, fun j ↦ hPu j.castSucc, fun _ ↦ rfl⟩
      let S : (Fin (m + 1) → ℤ) → ℤ := PaperLib.sumLast (Pu (Fin.last k))
      have hS : IsMvRatPolyDeg (d + 1) S := (hPu (Fin.last k)).sumLast
      obtain ⟨βx, hβx, hβx_cent⟩ := isSeriesCentralAut_restrict C (isSeriesCentralAut_conj C x)
      have hv' := ihAut C.truncate βx hβx_cent hu' hS
      have hprod' := ihProd C.truncate hv'
      have hres := assemble C hprod' hS
      have heq :
          (fun a ↦
            ((C.sub (Fin.last k).castSucc).subtype
              (prodZ (fun i ↦ (βx ^ S (Fin.snoc (Fin.init a) i))
                (u' (Fin.snoc (Fin.init a) i))) (a (Fin.last m)))) * x ^ S a) =
          fun a ↦ prodZ (fun i ↦ u (Fin.snoc (Fin.init a) i)) (a (Fin.last m)) := by
        funext a
        let b := Fin.init a
        suffices hgen : ∀ z : ℤ,
            ((C.sub (Fin.last k).castSucc).subtype
              (prodZ (fun i ↦ (βx ^ S (Fin.snoc b i)) (u' (Fin.snoc b i))) z)) *
              x ^ S (Fin.snoc b z) =
            prodZ (fun i ↦ u (Fin.snoc b i)) z by
          have hsnoc : Fin.snoc b (a (Fin.last m)) = a := Fin.snoc_init_self a
          have := hgen (a (Fin.last m))
          rwa [hsnoc] at this
        intro z
        have hS_snoc : ∀ i : ℤ,
            S (Fin.snoc b i) = sumZ (fun j ↦ Pu (Fin.last k) (Fin.snoc b j)) i := by
          intro i
          simp [S, PaperLib.sumLast_apply, Fin.init_snoc, Fin.snoc_last]
        have hstep : ∀ i : ℤ,
            ((C.sub (Fin.last k).castSucc).subtype
              (prodZ (fun j ↦ (βx ^ S (Fin.snoc b j)) (u' (Fin.snoc b j))) (i + 1))) *
              x ^ S (Fin.snoc b (i + 1)) =
            (((C.sub (Fin.last k).castSucc).subtype
              (prodZ (fun j ↦ (βx ^ S (Fin.snoc b j)) (u' (Fin.snoc b j))) i)) *
              x ^ S (Fin.snoc b i)) * u (Fin.snoc b i) := by
          intro i
          rw [prodZ_add_one, map_mul, hS_snoc (i + 1), sumZ_add_one, ← hS_snoc i,
            hu (Fin.snoc b i), collectedProd_succ]
          change ((C.sub (Fin.last k).castSucc).subtype (prodZ _ i)) *
              ((βx ^ S (Fin.snoc b i)) (u' (Fin.snoc b i)) : G) *
              x ^ (S (Fin.snoc b i) + Pu (Fin.last k) (Fin.snoc b i)) =
            ((C.sub (Fin.last k).castSucc).subtype (prodZ _ i)) * x ^ S (Fin.snoc b i) *
              ((u' (Fin.snoc b i) : G) * x ^ Pu (Fin.last k) (Fin.snoc b i))
          rw [aut_zpow_restrict (MulAut.conj x) βx hβx]
          have hconj : ((MulAut.conj x) ^ S (Fin.snoc b i)) (u' (Fin.snoc b i) : G) =
              x ^ S (Fin.snoc b i) * (u' (Fin.snoc b i) : G) * (x ^ S (Fin.snoc b i))⁻¹ := by
            rw [← map_zpow (MulAut.conj : G →* MulAut G), MulAut.conj_apply]
          rw [hconj, zpow_add]
          group
        refine Int.induction_on z ?_ ?_ ?_
        · simp [prodZ_zero, hS_snoc, sumZ_zero]
        · intro i ihz
          rw [hstep, ihz, prodZ_add_one]
        · intro i ihz
          have hs := hstep (-(i : ℤ) - 1)
          have hp := prodZ_add_one (fun j ↦ u (Fin.snoc b j)) (-(i : ℤ) - 1)
          have hadd : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
          rw [hadd] at hs hp
          rw [ihz] at hs
          exact mul_right_cancel (hs.symm.trans hp)
      rw [← heq]
      exact hres
    · -- (3) Iterated series-central automorphism
      intro G _ C α hα m d q u Q ⟨Pu, hPu, hu⟩ hQ
      let x := C.gen (Fin.last k)
      let H' := C.sub (Fin.last k).castSucc
      let u' : (Fin m → ℤ) → H' :=
        fun a ↦ collectedProd C.truncate.gen (fun j ↦ Pu j.castSucc a)
      have hu' : HasPolyNormalForm C.truncate.gen d u' :=
        ⟨fun j ↦ Pu j.castSucc, fun j ↦ hPu j.castSucc, fun _ ↦ rfl⟩
      obtain ⟨β, hβ, hβ_cent⟩ := isSeriesCentralAut_restrict C hα
      obtain ⟨βx, hβx, hβx_cent⟩ := isSeriesCentralAut_restrict C (isSeriesCentralAut_conj C x)
      have hpartA := ihAut C.truncate β hβ_cent hu' hQ
      have hc'_mem : x⁻¹ * α x ∈ H' := hα.2 (Fin.last k) x (C.gen_mem (Fin.last k))
      let c' : H' := ⟨x⁻¹ * α x, hc'_mem⟩
      obtain ⟨cc, hcc⟩ := C.truncate.exists_collectedProd c'
      have hc'_poly : HasPolyNormalForm C.truncate.gen 0 (fun _ : Fin 1 → ℤ ↦ c') :=
        ⟨fun j _ ↦ cc j, fun j ↦ isMvRatPolyDeg_const (cc j), fun _ ↦ hcc⟩
      have hβc' := ihAut C.truncate β hβ_cent hc'_poly (isMvRatPolyDeg_coord 0)
      have hw : HasPolyNormalForm C.truncate.gen (centralProdDeg k (centralAutDeg k 0 1))
          (fun a : Fin 1 → ℤ ↦ prodZ (fun i ↦ (β ^ i) c') (a 0)) := by
        have h := ihProd C.truncate (m := 0) hβc'
        have hfun :
            (fun a : Fin 1 → ℤ ↦
                prodZ (fun i ↦ (β ^ (Fin.snoc (Fin.init a) i 0)) c') (a (Fin.last 0))) =
              fun a : Fin 1 → ℤ ↦ prodZ (fun i ↦ (β ^ i) c') (a 0) := by
          funext a
          have h0 : (0 : Fin 1) = Fin.last 0 := rfl
          conv_lhs => rw [h0]
          simp only [Fin.snoc_last]
          rfl
        rwa [hfun] at h
      let w : ℤ → H' := fun z ↦ prodZ (fun i ↦ (β ^ i) c') z
      have hw_Q : HasPolyNormalForm C.truncate.gen (centralProdDeg k (centralAutDeg k 0 1) * q)
          (fun a ↦ w (Q a)) :=
        hw.comp (Q := fun _ : Fin 1 ↦ Q) (fun _ ↦ hQ)
      have hv := ihAut C.truncate βx hβx_cent hw_Q (isMvRatPolyDeg_const 1)
      let v : (Fin m → ℤ) → H' := fun a ↦ βx (w (Q a))
      have hv_eq : (fun a ↦ (βx ^ (1 : ℤ)) (w (Q a))) = v := by funext a; simp [v]
      rw [hv_eq] at hv
      have hα_x : ∀ z : ℤ, (α ^ z) x = (βx (w z) : G) * x := by
        intro z
        suffices h : (α ^ z) x = x * (w z : G) by
          rw [h, hβx, MulAut.conj_apply]
          group
        refine Int.induction_on z ?_ ?_ ?_
        · simp [w, prodZ_zero]
        · intro i ihz
          rw [zpow_add_one]
          change (α ^ (i : ℤ)) (α x) = _
          have hax : α x = x * (c' : G) := by simp [c']
          have hw_step : (w ((i : ℤ) + 1) : G) = (w (i : ℤ) : G) * ((β ^ (i : ℤ)) c' : G) := by
            simp only [w, prodZ_add_one, MulMemClass.coe_mul]
          rw [hax, map_mul, ihz, ← aut_zpow_restrict α β hβ, hw_step, mul_assoc]
        · intro i ihz
          have hstep :
              (α ^ (-(i : ℤ))) x =
                (α ^ (-(i : ℤ) - 1)) x * ((β ^ (-(i : ℤ) - 1)) c' : G) := by
            have h1 : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
            conv_lhs => rw [← h1]
            rw [zpow_add_one]
            change (α ^ (-(i : ℤ) - 1)) (α x) = _
            have hax : α x = x * (c' : G) := by simp [c']
            rw [hax, map_mul, aut_zpow_restrict α β hβ]
          have hp :
              (w (-(i : ℤ)) : G) =
                (w (-(i : ℤ) - 1) : G) * ((β ^ (-(i : ℤ) - 1)) c' : G) := by
            have h1 : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
            conv_lhs => rw [← h1]
            simp only [w, prodZ_add_one, MulMemClass.coe_mul]
          rw [ihz, hp, ← mul_assoc] at hstep
          exact mul_right_cancel hstep.symm
      let v_ext : (Fin (m + 1) → ℤ) → H' := fun a' ↦ v (Fin.init a')
      have hv_ext : HasPolyNormalForm C.truncate.gen
          (centralAutDeg k (centralProdDeg k (centralAutDeg k 0 1) * q) 0) v_ext := by
        have hcomp := hv.comp (Q := fun i : Fin m ↦ fun a' : Fin (m + 1) → ℤ ↦ a' i.castSucc)
          (fun i ↦ isMvRatPolyDeg_coord i.castSucc)
        have hdeg :
            centralAutDeg k (centralProdDeg k (centralAutDeg k 0 1) * q) 0 * 1 =
              centralAutDeg k (centralProdDeg k (centralAutDeg k 0 1) * q) 0 := mul_one _
        rw [hdeg] at hcomp
        exact hcomp
      have hv_conj := ihAut C.truncate βx hβx_cent hv_ext (isMvRatPolyDeg_coord (Fin.last m))
      have hv_prod : HasPolyNormalForm C.truncate.gen
          (centralProdDeg k (centralAutDeg k
            (centralAutDeg k (centralProdDeg k (centralAutDeg k 0 1) * q) 0) 1))
          (fun a' : Fin (m + 1) → ℤ ↦
            prodZ (fun i ↦ (βx ^ i) (v (Fin.init a'))) (a' (Fin.last m))) := by
        simpa [v_ext, Fin.init_snoc, Fin.snoc_last] using ihProd C.truncate hv_conj
      let subs : Fin (m + 1) → (Fin m → ℤ) → ℤ :=
        Fin.snoc (fun i a ↦ a i) (Pu (Fin.last k))
      have hsubs : ∀ j, IsMvRatPolyDeg (max d 1) (subs j) := by
        intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [subs] using (hPu (Fin.last k)).mono (le_max_left d 1)
        · simpa [subs] using (isMvRatPolyDeg_coord i).mono (le_max_right d 1)
      have hpartB' : HasPolyNormalForm C.truncate.gen
          (centralProdDeg k (centralAutDeg k
            (centralAutDeg k (centralProdDeg k (centralAutDeg k 0 1) * q) 0) 1) * max d 1)
          (fun a ↦ prodZ (fun i ↦ (βx ^ i) (v a)) (Pu (Fin.last k) a)) := by
        have hcomp := hv_prod.comp hsubs
        have hfeq :
            (fun a ↦ prodZ (fun i ↦ (βx ^ i) (v (Fin.init (fun j ↦ subs j a))))
              (subs (Fin.last m) a)) =
            (fun a ↦ prodZ (fun i ↦ (βx ^ i) (v a)) (Pu (Fin.last k) a)) := by
          funext a
          have hinit : Fin.init (fun j ↦ subs j a) = a := by
            ext i; simp [subs, Fin.init]
          simp [subs, hinit]
        rwa [hfeq] at hcomp
      have hvx_pow : ∀ (a : Fin m → ℤ) (z : ℤ),
          ((v a : G) * x) ^ z = (H'.subtype (prodZ (fun i ↦ (βx ^ i) (v a)) z)) * x ^ z := by
        intro a z
        have hstep : ∀ i : ℤ,
            (H'.subtype (prodZ (fun j ↦ (βx ^ j) (v a)) (i + 1))) * x ^ (i + 1) =
              ((H'.subtype (prodZ (fun j ↦ (βx ^ j) (v a)) i)) * x ^ i) * ((v a : G) * x) := by
          intro i
          rw [prodZ_add_one, map_mul]
          change H'.subtype (prodZ (fun j ↦ (βx ^ j) (v a)) i) * ((βx ^ i) (v a) : G) *
              x ^ (i + 1) = _
          rw [aut_zpow_restrict (MulAut.conj x) βx hβx]
          have hconj : ((MulAut.conj x) ^ i) (v a : G) = x ^ i * (v a : G) * (x ^ i)⁻¹ := by
            rw [← map_zpow (MulAut.conj : G →* MulAut G), MulAut.conj_apply]
          rw [hconj, zpow_add_one]
          group
        refine Int.induction_on z ?_ ?_ ?_
        · simp [prodZ_zero]
        · intro i ihz
          rw [zpow_add_one, ihz, hstep]
        · intro i ihz
          have hs := hstep (-(i : ℤ) - 1)
          have hadd : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
          rw [hadd] at hs
          have hz : ((v a : G) * x) ^ (-(i : ℤ)) =
              ((v a : G) * x) ^ (-(i : ℤ) - 1) * ((v a : G) * x) := by
            rw [← zpow_add_one, hadd]
          rw [← ihz, hz] at hs
          exact mul_right_cancel hs
      have hAB := ihMul C.truncate hpartA hpartB'
      have hres := assemble C hAB (hPu (Fin.last k))
      have heq :
          (fun a ↦ (((β ^ Q a) (u' a) * prodZ (fun i ↦ (βx ^ i) (v a))
              (Pu (Fin.last k) a) : H') : G) *
            x ^ Pu (Fin.last k) a) = fun a ↦ (α ^ Q a) (u a) := by
        funext a
        rw [hu a, collectedProd_succ, map_mul, map_zpow, hα_x (Q a), MulMemClass.coe_mul]
        change ((β ^ Q a) (u' a) : G) *
            (H'.subtype (prodZ (fun i ↦ (βx ^ i) (v a)) (Pu (Fin.last k) a))) *
            x ^ Pu (Fin.last k) a =
          (α ^ Q a) (u' a : G) * ((v a : G) * x) ^ Pu (Fin.last k) a
        rw [aut_zpow_restrict α β hβ, hvx_pow, mul_assoc]
      rw [← heq]
      exact hres

/-- Universal degree bound for peeling off top generators from a polynomial normal form lying
inside a member `C.sub t` of a central cyclic series of length `r`. -/
def centralPeelDeg : ℕ → ℕ → ℕ → ℕ
  | 0, _, d => d
  | k + 1, t, d =>
      if t = k + 1 then d
      else centralPeelDeg k t (centralMulDeg k d (centralProdDeg k 0 * d))

/-- If `f : ℤ → G` has polynomial normal form of degree `≤ d` in a central cyclic series `C` of
length `r` and lands in `C.sub t` for all `z : ℤ`, then `f` has polynomial normal form of degree
`≤ centralPeelDeg r t d` using only the first `t` generators. -/
theorem centralCyclicSeries_peel.{u} {r : ℕ} :
    ∀ {G : Type u} [Group G] (C : CentralCyclicSeries G r) (t : Fin (r + 1)) {d : ℕ} {f : ℤ → G},
      HasPolyNormalForm C.gen d (fun a : Fin 1 → ℤ ↦ f (a 0)) →
      (∀ z : ℤ, f z ∈ C.sub t) →
      ∃ P : Fin t.val → ℤ → ℤ,
        (∀ j : Fin t.val,
          IsMvRatPolyDeg (centralPeelDeg r t.val d) (fun a : Fin 1 → ℤ ↦ P j (a 0))) ∧
        ∀ z : ℤ, f z = (List.ofFn fun j : Fin t.val ↦
          C.gen ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ t.isLt)⟩ ^ P j z).prod := by
  induction r with
  | zero =>
    intro G _ C t d f _ hmem
    have ht0 : t.val = 0 := Nat.lt_one_iff.mp t.isLt
    refine ⟨fun j ↦ Fin.elim0 (ht0 ▸ j), fun j ↦ Fin.elim0 (ht0 ▸ j), fun z ↦ ?_⟩
    have ht : t = 0 := Fin.ext ht0
    have hz : f z ∈ (⊥ : Subgroup G) := C.bot_eq ▸ ht ▸ hmem z
    simp [Subgroup.mem_bot.mp hz]
  | succ k ih =>
    intro G _ C t d f hf hmem
    by_cases ht_last : t = Fin.last (k + 1)
    · subst ht_last
      obtain ⟨P, hP, hPf⟩ := hf
      have hdeg : centralPeelDeg (k + 1) (Fin.last (k + 1)).val d = d := by
        simp [centralPeelDeg]
      rw [hdeg]
      refine ⟨fun j z ↦ P j (fun _ ↦ z), fun j ↦ ?_, fun z ↦ ?_⟩
      · have hfun : (fun a : Fin 1 → ℤ ↦ P j (fun _ ↦ a 0)) = P j := by
          funext a; congr 1; funext i; rw [Fin.eq_zero i]
        rw [hfun]
        exact hP j
      · simpa [collectedProd] using hPf (fun _ ↦ z)
    · have ht_ne : t.val ≠ k + 1 := fun h ↦ ht_last (Fin.ext h)
      have ht_lt : t.val ≤ k := by have := t.isLt; omega
      let t' : Fin (k + 1) := ⟨t.val, Nat.lt_succ_of_le ht_lt⟩
      have ht_cast : t'.castSucc = t := Fin.ext rfl
      have hle_H' : C.sub t ≤ C.sub (Fin.last k).castSucc :=
        C.sub_mono (Fin.le_def.mpr (by dsimp; omega))
      let H' := C.sub (Fin.last k).castSucc
      have hf_H' : ∀ z, f z ∈ H' := fun z ↦ hle_H' (hmem z)
      obtain ⟨P, hP, hPf⟩ := hf
      let x := C.gen (Fin.last k)
      let u' : (Fin 1 → ℤ) → H' := fun a ↦ collectedProd C.truncate.gen (fun j ↦ P j.castSucc a)
      have hu' : HasPolyNormalForm C.truncate.gen d u' :=
        ⟨fun j ↦ P j.castSucc, fun j ↦ hP j.castSucc, fun _ ↦ rfl⟩
      have hxpow_mem : ∀ z : ℤ, x ^ P (Fin.last k) (fun _ ↦ z) ∈ H' := by
        intro z
        have h1 : f z = (u' (fun _ ↦ z) : G) * x ^ P (Fin.last k) (fun _ ↦ z) := by
          simpa [u', x] using (hPf (fun _ ↦ z)).trans (collectedProd_succ C _)
        have h2 : (u' (fun _ ↦ z) : G)⁻¹ * f z = x ^ P (Fin.last k) (fun _ ↦ z) := by
          rw [h1]; group
        rw [← h2]
        exact H'.mul_mem (H'.inv_mem (u' (fun _ ↦ z)).property) (hf_H' z)
      have : H'.Normal := C.normal (Fin.last k).castSucc
      let qx : G ⧸ H' := QuotientGroup.mk x
      let m : ℕ := orderOf qx
      have hpow_poly : HasPolyNormalForm C.truncate.gen (centralProdDeg k 0 * d)
          (fun a : Fin 1 → ℤ ↦ (⟨x ^ P (Fin.last k) a, by
            have ha : a = fun _ ↦ a 0 := funext fun i ↦ by rw [Fin.eq_zero i]
            rw [ha]; exact hxpow_mem (a 0)⟩ : H')) := by
        have hq1 : ∀ a : Fin 1 → ℤ, qx ^ P (Fin.last k) a = 1 := by
          intro a
          have ha : a = fun _ ↦ a 0 := funext fun i ↦ by rw [Fin.eq_zero i]
          change (QuotientGroup.mk' H' x) ^ P (Fin.last k) a = 1
          rw [← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          rw [ha]; exact hxpow_mem (a 0)
        by_cases hm : m = 0
        · have hP0 : ∀ a : Fin 1 → ℤ, P (Fin.last k) a = 0 := by
            intro a
            have hd := orderOf_dvd_iff_zpow_eq_one.mpr (hq1 a)
            change (m : ℤ) ∣ P (Fin.last k) a at hd
            rw [hm, Nat.cast_zero, zero_dvd_iff] at hd
            exact hd
          refine ⟨fun _ _ ↦ 0, fun _ ↦ (isMvRatPolyDeg_const 0).mono (Nat.zero_le _), fun a ↦ ?_⟩
          ext
          simp [collectedProd, hP0 a]
        · have hm_pos : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
          have hdvd : ∀ a : Fin 1 → ℤ, (m : ℤ) ∣ P (Fin.last k) a := fun a ↦
            orderOf_dvd_iff_zpow_eq_one.mpr (hq1 a)
          have hxm_mem : x ^ (m : ℤ) ∈ H' := by
            rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_zpow]
            change qx ^ (m : ℤ) = 1
            rw [zpow_natCast]
            exact pow_orderOf_eq_one qx
          let y : H' := ⟨x ^ (m : ℤ), hxm_mem⟩
          obtain ⟨cy, hcy⟩ := C.truncate.exists_collectedProd y
          have hy_const : HasPolyNormalForm C.truncate.gen 0 (fun _ : Fin 1 → ℤ ↦ y) :=
            ⟨fun j _ ↦ cy j, fun j ↦ isMvRatPolyDeg_const (cy j), fun _ ↦ hcy⟩
          have hy_pow : HasPolyNormalForm C.truncate.gen (centralProdDeg k 0)
              (fun a : Fin 1 → ℤ ↦ y ^ a 0) := by
            have h := (centralCyclicSeries_poly_ops.{u} k).2.1 C.truncate (m := 0) hy_const
            have hfun :
                (fun a : Fin 1 → ℤ ↦ prodZ (fun _ ↦ y) (a (Fin.last 0))) =
                  fun a : Fin 1 → ℤ ↦ y ^ a 0 := by
              funext a; exact prodZ_const y (a 0)
            rwa [hfun] at h
          have hQ : IsMvRatPolyDeg d (fun a : Fin 1 → ℤ ↦ P (Fin.last k) a / (m : ℤ)) :=
            (hP (Fin.last k)).div_exact (m : ℤ) hm_pos hdvd
          have hcomp := hy_pow.comp (Q := fun _ : Fin 1 ↦ fun a ↦ P (Fin.last k) a / (m : ℤ))
            (fun _ ↦ hQ)
          have hfeq :
              (fun a : Fin 1 → ℤ ↦ y ^ (P (Fin.last k) a / (m : ℤ))) =
                (fun a : Fin 1 → ℤ ↦ (⟨x ^ P (Fin.last k) a, by
                  have ha : a = fun _ ↦ a 0 := funext fun i ↦ by rw [Fin.eq_zero i]
                  rw [ha]; exact hxpow_mem (a 0)⟩ : H')) := by
            funext a
            ext
            change (x ^ (m : ℤ)) ^ (P (Fin.last k) a / (m : ℤ)) = x ^ P (Fin.last k) a
            rw [← zpow_mul, Int.mul_ediv_cancel' (hdvd a)]
          rwa [hfeq] at hcomp
      let f' : ℤ → H' := fun z ↦ ⟨f z, hf_H' z⟩
      have hf'_poly : HasPolyNormalForm C.truncate.gen
          (centralMulDeg k d (centralProdDeg k 0 * d)) (fun a : Fin 1 → ℤ ↦ f' (a 0)) := by
        have hmul := (centralCyclicSeries_poly_ops.{u} k).1 C.truncate hu' hpow_poly
        have hfeq :
            (fun a : Fin 1 → ℤ ↦ u' a * (⟨x ^ P (Fin.last k) a, by
              have ha : a = fun _ ↦ a 0 := funext fun i ↦ by rw [Fin.eq_zero i]
              rw [ha]; exact hxpow_mem (a 0)⟩ : H')) =
            fun a : Fin 1 → ℤ ↦ f' (a 0) := by
          funext a
          ext
          change (u' a : G) * x ^ P (Fin.last k) a = f (a 0)
          have h1 := (hPf a).trans (collectedProd_succ C _)
          exact h1.symm
        rwa [hfeq] at hmul
      have hdeg :
          centralPeelDeg (k + 1) t.val d =
            centralPeelDeg k t'.val (centralMulDeg k d (centralProdDeg k 0 * d)) := by
        simp [centralPeelDeg, ht_ne, t']
      rw [hdeg]
      obtain ⟨P', hP', hf'eq⟩ := ih C.truncate t' hf'_poly (fun z ↦ by
        change f z ∈ C.sub t'.castSucc
        rw [ht_cast]; exact hmem z)
      refine ⟨P', hP', fun z ↦ ?_⟩
      have h1 := congrArg (Subtype.val : H' → G) (hf'eq z)
      change f z = H'.subtype (List.ofFn fun j : Fin t'.val ↦ _).prod at h1
      rw [map_list_prod] at h1
      simpa [CentralCyclicSeries.truncate, List.map_ofFn, Function.comp_def] using h1

/-- Iterated group forward difference `(groupDelta f) z = f (z + 1) * (f z)⁻¹`. -/
@[expose] def groupDelta {G : Type*} [Group G] (f : ℤ → G) : ℤ → G :=
  fun z ↦ f (z + 1) * (f z)⁻¹

/-- Evaluation of the group forward difference `groupDelta`. -/
@[simp] theorem groupDelta_apply {G : Type*} [Group G] (f : ℤ → G) (z : ℤ) :
    groupDelta f z = f (z + 1) * (f z)⁻¹ := rfl

private theorem groupDelta_iterate_prod_abelian {G : Type*} [Group G] {A : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {k : ℕ}
    (e : Fin k → G) (he : ∀ j, e j ∈ A) (P : Fin k → ℤ → ℤ) (n : ℕ) (z : ℤ) :
    (groupDelta^[n] (fun w : ℤ ↦ (List.ofFn fun j : Fin k ↦ e j ^ P j w).prod)) z =
      (List.ofFn fun j : Fin k ↦ e j ^ ((intDelta^[n] (P j)) z)).prod := by
  induction n generalizing P z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hstep :
        groupDelta (fun w : ℤ ↦ (List.ofFn fun j : Fin k ↦ e j ^ P j w).prod) =
          fun w : ℤ ↦ (List.ofFn fun j : Fin k ↦ e j ^ (intDelta (P j) w)).prod := by
      funext w
      simp only [groupDelta, intDelta_apply]
      suffices hprod : ∀ {m : ℕ} (g : Fin m → G) (_ : ∀ j, g j ∈ A) (a b : Fin m → ℤ),
          (List.ofFn fun j : Fin m ↦ g j ^ a j).prod *
              ((List.ofFn fun j : Fin m ↦ g j ^ b j).prod)⁻¹ =
            (List.ofFn fun j : Fin m ↦ g j ^ (a j - b j)).prod from
        hprod e he (fun j ↦ P j (w + 1)) (fun j ↦ P j w)
      intro m
      induction m with
      | zero => intro _ _ _ _; simp
      | succ m ihm =>
        intro g hg a b
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
          List.prod_cons, mul_inv_rev]
        have hmem_tail :
            ((List.ofFn fun j : Fin m ↦ g j.succ ^ b j.succ).prod)⁻¹ ∈ A := by
          refine A.inv_mem (A.list_prod_mem fun x hx ↦ ?_)
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact A.zpow_mem (hg j.succ) _
        have hmem_head : (g 0 ^ b 0)⁻¹ ∈ A := A.inv_mem (A.zpow_mem (hg 0) _)
        have hmem_tail_a : (List.ofFn fun j : Fin m ↦ g j.succ ^ a j.succ).prod ∈ A := by
          refine A.list_prod_mem fun x hx ↦ ?_
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact A.zpow_mem (hg j.succ) _
        have hswap1 :
            (List.ofFn fun j : Fin m ↦ g j.succ ^ a j.succ).prod *
              (((List.ofFn fun j : Fin m ↦ g j.succ ^ b j.succ).prod)⁻¹ * (g 0 ^ b 0)⁻¹) =
            (g 0 ^ b 0)⁻¹ *
              ((List.ofFn fun j : Fin m ↦ g j.succ ^ a j.succ).prod *
                ((List.ofFn fun j : Fin m ↦ g j.succ ^ b j.succ).prod)⁻¹) := by
          rw [← mul_assoc, hcomm _ (A.mul_mem hmem_tail_a hmem_tail) _ hmem_head]
        rw [mul_assoc, hswap1, ← mul_assoc, ← zpow_sub,
          ihm (fun j ↦ g j.succ) (fun j ↦ hg j.succ)]
    rw [hstep]
    simpa [Function.iterate_succ_apply] using ih (fun j ↦ intDelta (P j)) z

/-- Universal degree bound for a product `y_1^m ⋯ y_L^m` in a central cyclic series of length
`r`. -/
def centralWordProdDeg (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => centralMulDeg r (centralProdDeg r 0) (centralWordProdDeg r L)

/-- Universal finite-difference vanishing bound for `y_1^m ⋯ y_L^m` landing in an abelian member
of a central cyclic series of length `r`. -/
def centralPolyDeltaBound (r L : ℕ) : ℕ :=
  (Finset.range (r + 1)).sup fun s ↦ centralPeelDeg r s (centralWordProdDeg r L)

/-- **Universal Finite-Difference Vanishing on Central Cyclic Series**:
If `C` is a central cyclic series of length `r` in a group `H`, `C.sub t` is abelian, and
`y : Fin L → H` satisfies `f m := (List.ofFn fun i ↦ y i ^ m).prod ∈ C.sub t` for all `m : ℤ`,
then `groupDelta^[centralPolyDeltaBound r L + 1] f = 1` identically. The bound depends **only**
on `r` and `L`. -/
theorem centralCyclicSeries_wordProd_delta_eq_one.{u} {H : Type u} [Group H] {r L : ℕ}
    (C : CentralCyclicSeries H r) (t : Fin (r + 1))
    (hcomm : ∀ a ∈ C.sub t, ∀ b ∈ C.sub t, a * b = b * a)
    (y : Fin L → H)
    (hmem : ∀ m : ℤ, (List.ofFn fun i : Fin L ↦ y i ^ m).prod ∈ C.sub t) :
    (groupDelta^[centralPolyDeltaBound r L + 1]
      (fun m : ℤ ↦ (List.ofFn fun i : Fin L ↦ y i ^ m).prod)) = fun _ ↦ 1 := by
  have hf_poly :
      ∀ {k : ℕ} (ys : Fin k → H),
        HasPolyNormalForm C.gen (centralWordProdDeg r k)
          (fun a : Fin 1 → ℤ ↦ (List.ofFn fun i : Fin k ↦ ys i ^ a 0).prod) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ ↦ 0, fun _ ↦ isMvRatPolyDeg_const 0, fun _ ↦ ?_⟩
      simp [collectedProd]
    | succ k ih =>
      intro ys
      obtain ⟨c, hc⟩ := C.exists_collectedProd (ys 0)
      have h0 : HasPolyNormalForm C.gen 0 (fun _ : Fin 1 → ℤ ↦ ys 0) :=
        ⟨fun j _ ↦ c j, fun j ↦ isMvRatPolyDeg_const (c j), fun _ ↦ hc⟩
      have hpow0 : HasPolyNormalForm C.gen (centralProdDeg r 0)
          (fun a : Fin 1 → ℤ ↦ ys 0 ^ a 0) := by
        have h := (centralCyclicSeries_poly_ops.{u} r).2.1 C (m := 0) h0
        have hfun :
            (fun a : Fin 1 → ℤ ↦ prodZ (fun _ ↦ ys 0) (a (Fin.last 0))) =
              fun a : Fin 1 → ℤ ↦ ys 0 ^ a 0 := by
          funext a; exact prodZ_const (ys 0) (a 0)
        rwa [hfun] at h
      have htail := ih (fun i ↦ ys i.succ)
      have hmul := (centralCyclicSeries_poly_ops.{u} r).1 C hpow0 htail
      have hfeq :
          (fun a : Fin 1 → ℤ ↦ ys 0 ^ a 0 * (List.ofFn fun i : Fin k ↦ ys i.succ ^ a 0).prod) =
            fun a : Fin 1 → ℤ ↦ (List.ofFn fun i : Fin (k + 1) ↦ ys i ^ a 0).prod := by
        funext a
        rw [List.ofFn_succ, List.prod_cons]
      rw [centralWordProdDeg, ← hfeq]
      exact hmul
  obtain ⟨P, hP, hPeq⟩ := centralCyclicSeries_peel.{u} C t (hf_poly y) hmem
  have hD_le : centralPeelDeg r t.val (centralWordProdDeg r L) ≤ centralPolyDeltaBound r L := by
    refine Finset.le_sup (f := fun s ↦ centralPeelDeg r s (centralWordProdDeg r L)) ?_
    rw [Finset.mem_range]
    exact t.isLt
  have he_mem : ∀ j : Fin t.val,
      C.gen ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ t.isLt)⟩ ∈ C.sub t := fun j ↦
    C.sub_mono (Fin.le_def.mpr (by dsimp; omega))
      (C.gen_mem ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ t.isLt)⟩)
  funext z
  have hfun :
      (fun m : ℤ ↦ (List.ofFn fun i : Fin L ↦ y i ^ m).prod) =
        fun m : ℤ ↦ (List.ofFn fun j : Fin t.val ↦
          C.gen ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ t.isLt)⟩ ^ P j m).prod :=
    funext hPeq
  rw [hfun, groupDelta_iterate_prod_abelian hcomm _ he_mem]
  refine List.prod_eq_one fun g hg ↦ ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
  have hzero := intDelta_iterate_eq_zero_of_isMvRatPolyDeg ((hP j).mono hD_le)
  have hz : (intDelta^[centralPolyDeltaBound r L + 1] (P j)) z = 0 := congrFun hzero z
  rw [hz, zpow_zero]

/-- Degree bound for `groupDelta f` in a central cyclic series of length `r`. -/
def centralDeltaDeg (r d : ℕ) : ℕ :=
  centralMulDeg r (d * 1) (centralProdDeg r (d * 1) * 1)

/-- Recursive finite-difference vanishing bound for polynomial maps landing in `C.sub k`
of a central cyclic series of length `r` (without any abelianness assumption). -/
def centralFullDeltaBound (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d =>
      let n := centralPeelDeg r (k + 1) d + 1
      centralFullDeltaBound r k ((centralDeltaDeg r)^[n] d) + n

/-- Universal finite-difference vanishing bound for `y_1^m ⋯ y_L^m` in any group admitting a
central cyclic series of length `r` (no abelian target subgroup required). -/
def centralWordFullDeltaBound (r L : ℕ) : ℕ :=
  centralFullDeltaBound r r (centralWordProdDeg r L)

theorem map_groupDelta {G H : Type*} [Group G] [Group H] (φ : G →* H) (f : ℤ → G)
    (n : ℕ) (z : ℤ) :
    φ ((groupDelta^[n] f) z) = (groupDelta^[n] (fun m ↦ φ (f m))) z := by
  induction n generalizing f z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    have hstep : (fun m ↦ φ (groupDelta f m)) = groupDelta (fun m ↦ φ (f m)) := by
      funext m; simp [groupDelta, map_mul, map_inv]
    rw [hstep]

theorem groupDelta_iterate_zpow {G : Type*} [Group G] (a : G) (P : ℤ → ℤ)
    (n : ℕ) (z : ℤ) :
    (groupDelta^[n] (fun m ↦ a ^ P m)) z = a ^ ((intDelta^[n] P) z) := by
  induction n generalizing P z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : groupDelta (fun m ↦ a ^ P m) = fun m ↦ a ^ intDelta P m := by
      funext m; simp [groupDelta, intDelta_apply, zpow_sub]
    rw [hstep, ih]

/-- **Universal Finite-Difference Vanishing on Full Central Cyclic Series**:
If `C` is a central cyclic series of length `r` in a group `H` and `y : Fin L → H`, then
`groupDelta^[centralWordFullDeltaBound r L] (fun m ↦ (List.ofFn fun i ↦ y i ^ m).prod) = 1`
identically, with bound depending **only** on `r` and `L`. -/
theorem centralCyclicSeries_wordProd_delta_eq_one_full.{u} {H : Type u} [Group H] {r L : ℕ}
    (C : CentralCyclicSeries H r) (y : Fin L → H) :
    (groupDelta^[centralWordFullDeltaBound r L]
      (fun m : ℤ ↦ (List.ofFn fun i : Fin L ↦ y i ^ m).prod)) = fun _ ↦ 1 := by
  have hf_poly :
      ∀ {k : ℕ} (ys : Fin k → H),
        HasPolyNormalForm C.gen (centralWordProdDeg r k)
          (fun a : Fin 1 → ℤ ↦ (List.ofFn fun i : Fin k ↦ ys i ^ a 0).prod) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ ↦ 0, fun _ ↦ isMvRatPolyDeg_const 0, fun _ ↦ ?_⟩
      simp [collectedProd]
    | succ k ih =>
      intro ys
      obtain ⟨c, hc⟩ := C.exists_collectedProd (ys 0)
      have h0 : HasPolyNormalForm C.gen 0 (fun _ : Fin 1 → ℤ ↦ ys 0) :=
        ⟨fun j _ ↦ c j, fun j ↦ isMvRatPolyDeg_const (c j), fun _ ↦ hc⟩
      have hpow0 : HasPolyNormalForm C.gen (centralProdDeg r 0)
          (fun a : Fin 1 → ℤ ↦ ys 0 ^ a 0) := by
        have h := (centralCyclicSeries_poly_ops.{u} r).2.1 C (m := 0) h0
        have hfun :
            (fun a : Fin 1 → ℤ ↦ prodZ (fun _ ↦ ys 0) (a (Fin.last 0))) =
              fun a : Fin 1 → ℤ ↦ ys 0 ^ a 0 := by
          funext a; exact prodZ_const (ys 0) (a 0)
        rwa [hfun] at h
      have htail := ih (fun i ↦ ys i.succ)
      have hmul := (centralCyclicSeries_poly_ops.{u} r).1 C hpow0 htail
      have hfeq :
          (fun a : Fin 1 → ℤ ↦ ys 0 ^ a 0 * (List.ofFn fun i : Fin k ↦ ys i.succ ^ a 0).prod) =
            fun a : Fin 1 → ℤ ↦ (List.ofFn fun i : Fin (k + 1) ↦ ys i ^ a 0).prod := by
        funext a; rw [List.ofFn_succ, List.prod_cons]
      rw [centralWordProdDeg, ← hfeq]
      exact hmul
  have hdelta_poly : ∀ {d : ℕ} {f : ℤ → H},
      HasPolyNormalForm C.gen d (fun a : Fin 1 → ℤ ↦ f (a 0)) →
      HasPolyNormalForm C.gen (centralDeltaDeg r d)
        (fun a : Fin 1 → ℤ ↦ groupDelta f (a 0)) := by
    intro d f hf
    have hshift : HasPolyNormalForm C.gen (d * 1) (fun a : Fin 1 → ℤ ↦ f (a 0 + 1)) := by
      have hQ : ∀ _ : Fin 1, IsMvRatPolyDeg 1 (fun a : Fin 1 → ℤ ↦ a 0 + 1) := fun _ ↦ by
        simpa using (isMvRatPolyDeg_coord (0 : Fin 1)).add (isMvRatPolyDeg_const 1)
      simpa using hf.comp (m := 1) (q := 1) (Q := fun _ a ↦ a 0 + 1) hQ
    have hinv : HasPolyNormalForm C.gen (centralProdDeg r (d * 1) * 1)
        (fun a : Fin 1 → ℤ ↦ (f (a 0))⁻¹) := by
      have hlift : HasPolyNormalForm C.gen (d * 1) (fun a : Fin 2 → ℤ ↦ f (a 0)) := by
        have hQ : ∀ _ : Fin 1, IsMvRatPolyDeg 1 (fun a : Fin 2 → ℤ ↦ a 0) :=
          fun _ ↦ isMvRatPolyDeg_coord (0 : Fin 2)
        simpa using hf.comp (m := 2) (q := 1) (Q := fun _ a ↦ a 0) hQ
      have hpow := (centralCyclicSeries_poly_ops.{u} r).2.1 C (m := 1) hlift
      have hfun : (fun a : Fin 2 → ℤ ↦
            prodZ (fun i ↦ f (Fin.snoc (Fin.init a) i 0)) (a (Fin.last 1))) =
          fun a : Fin 2 → ℤ ↦ f (a 0) ^ a 1 := by
        funext a
        have hsnoc : ∀ i : ℤ, Fin.snoc (Fin.init a) i (0 : Fin 2) = a 0 := fun i ↦ by
          simp [Fin.snoc, Fin.init]
        simp only [hsnoc]
        exact prodZ_const (f (a 0)) (a 1)
      rw [hfun] at hpow
      let Q : Fin 2 → (Fin 1 → ℤ) → ℤ := Fin.cases (fun a ↦ a 0) (fun _ _ ↦ (-1 : ℤ))
      have hQ : ∀ j : Fin 2, IsMvRatPolyDeg 1 (Q j) := Fin.cases
        (isMvRatPolyDeg_coord (0 : Fin 1))
        (fun _ ↦ (isMvRatPolyDeg_const (-1 : ℤ)).mono (Nat.zero_le 1))
      have hcomp := hpow.comp (m := 1) (q := 1) (Q := Q) hQ
      have hfeq : (fun a : Fin 1 → ℤ ↦ f (Q 0 a) ^ Q 1 a) =
          fun a : Fin 1 → ℤ ↦ (f (a 0))⁻¹ := by
        funext a; change f (a 0) ^ (-1 : ℤ) = (f (a 0))⁻¹; simp
      rwa [hfeq] at hcomp
    exact (centralCyclicSeries_poly_ops.{u} r).1 C hshift hinv
  have hdelta_iter_poly : ∀ (n d : ℕ) (f : ℤ → H),
      HasPolyNormalForm C.gen d (fun a : Fin 1 → ℤ ↦ f (a 0)) →
      HasPolyNormalForm C.gen ((centralDeltaDeg r)^[n] d)
        (fun a : Fin 1 → ℤ ↦ (groupDelta^[n] f) (a 0)) := by
    intro n
    induction n with
    | zero => intro d f hf; simpa using hf
    | succ n ih =>
      intro d f hf
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hdelta_poly (ih d f hf)
  have hdescend : ∀ (k : ℕ) (hk : k ≤ r) (d : ℕ) (f : ℤ → H),
      HasPolyNormalForm C.gen d (fun a : Fin 1 → ℤ ↦ f (a 0)) →
      (∀ m : ℤ, f m ∈ C.sub ⟨k, Nat.lt_succ_of_le hk⟩) →
      (groupDelta^[centralFullDeltaBound r k d] f) = fun _ ↦ 1 := by
    intro k
    induction k with
    | zero =>
      intro _ d f _ hmem
      funext z
      have hz := hmem z
      change f z ∈ C.sub 0 at hz
      rw [C.bot_eq, Subgroup.mem_bot] at hz
      exact hz
    | succ k ih =>
      intro hk d f hf hmem
      let t : Fin (r + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      let t₀ : Fin (r + 1) := ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      obtain ⟨P, hP, hPeq⟩ := centralCyclicSeries_peel.{u} C t hf hmem
      let n := centralPeelDeg r (k + 1) d + 1
      have hN : (C.sub t₀).Normal := C.normal t₀
      let π := QuotientGroup.mk' (C.sub t₀)
      have hπf : ∀ m : ℤ, π (f m) = π (C.gen ⟨k, hk⟩) ^ P (Fin.last k) m := fun m ↦ by
        rw [hPeq m, List.ofFn_succ', List.prod_concat, map_mul, map_zpow]
        have hpref : (List.ofFn fun j : Fin k ↦
            C.gen ⟨j.castSucc.val, lt_of_lt_of_le j.castSucc.isLt (Nat.le_of_lt_succ t.isLt)⟩ ^
              P j.castSucc m).prod ∈ C.sub t₀ := by
          refine (C.sub t₀).list_prod_mem fun g hg ↦ ?_
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
          refine (C.sub t₀).zpow_mem ?_ _
          exact C.sub_mono (Fin.le_def.mpr (by dsimp [t₀]; omega)) (C.gen_mem _)
        have h1 : π (List.ofFn fun j : Fin k ↦
            C.gen ⟨j.castSucc.val, lt_of_lt_of_le j.castSucc.isLt (Nat.le_of_lt_succ t.isLt)⟩ ^
              P j.castSucc m).prod = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hpref
        rw [h1, one_mul]; rfl
      have hmem_next : ∀ z : ℤ, (groupDelta^[n] f) z ∈ C.sub t₀ := fun z ↦ by
        have h1 : π ((groupDelta^[n] f) z) = 1 := by
          rw [map_groupDelta]
          have hfun : (fun m ↦ π (f m)) = fun m ↦ π (C.gen ⟨k, hk⟩) ^ P (Fin.last k) m :=
            funext hπf
          rw [hfun, groupDelta_iterate_zpow]
          have hzero := intDelta_iterate_eq_zero_of_isMvRatPolyDeg (hP (Fin.last k))
          have hz : (intDelta^[n] (P (Fin.last k))) z = 0 := congrFun hzero z
          rw [hz, zpow_zero]
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hf_next : HasPolyNormalForm C.gen ((centralDeltaDeg r)^[n] d)
          (fun a : Fin 1 → ℤ ↦ (groupDelta^[n] f) (a 0)) := hdelta_iter_poly n d f hf
      have hih := ih (Nat.le_of_succ_le hk) ((centralDeltaDeg r)^[n] d) (groupDelta^[n] f)
        hf_next hmem_next
      change (groupDelta^[centralFullDeltaBound r k ((centralDeltaDeg r)^[n] d) + n] f) = _
      rw [Function.iterate_add_apply]
      exact hih
  exact hdescend r le_rfl (centralWordProdDeg r L)
    (fun m : ℤ ↦ (List.ofFn fun i : Fin L ↦ y i ^ m).prod) (hf_poly y) (fun m ↦ by
      have : C.sub ⟨r, Nat.lt_succ_self r⟩ = ⊤ := C.top_eq
      rw [this]; trivial)

end PolyNormalFormOps

/-! ### Section 3: Refining Central Series into Central Cyclic Series -/

section RefineCentralSeries

/-- A partial central cyclic series reaching a normal subgroup `M ◁ G`. -/
structure PartialCentralCyclicSeries (G : Type*) [Group G] (r : ℕ) (M : Subgroup G) where
  /-- The ascending chain of normal subgroups `⊥ = sub 0 ≤ ... ≤ sub r = M`. -/
  sub : Fin (r + 1) → Subgroup G
  /-- Chosen cyclic step generators `gen j ∈ sub (j + 1)`. -/
  gen : Fin r → G
  bot_eq : sub 0 = ⊥
  top_eq : sub (Fin.last r) = M
  mono : ∀ j : Fin r, sub j.castSucc ≤ sub j.succ
  normal : ∀ j : Fin (r + 1), (sub j).Normal
  central : ∀ j : Fin r, ∀ x ∈ sub j.succ, ∀ g : G, ⁅x, g⁆ ∈ sub j.castSucc
  gen_mem : ∀ j : Fin r, gen j ∈ sub j.succ
  gen_cover : ∀ j : Fin r, ∀ x ∈ sub j.succ, ∃ u ∈ sub j.castSucc, ∃ k : ℤ, x = u * gen j ^ k

/-- Extend a partial central cyclic series ending at `M` by one element `g` whose commutators with
`G` lie in `M`. -/
def PartialCentralCyclicSeries.snoc {G : Type*} [Group G] {r : ℕ} {M : Subgroup G}
    (P : PartialCentralCyclicSeries G r M) (g : G)
    (hg : ∀ x : G, ⁅g, x⁆ ∈ M) :
    PartialCentralCyclicSeries G (r + 1) (M ⊔ Subgroup.zpowers g) := by
  have hMnorm : M.Normal := P.top_eq ▸ P.normal (Fin.last r)
  have hcomm_zpow : ∀ (k : ℤ) (x : G), ⁅g ^ k, x⁆ ∈ M := by
    intro k x
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement, map_zpow]
    have hq_comm : Commute (QuotientGroup.mk' M g) (QuotientGroup.mk' M x) := by
      have h1 : ⁅QuotientGroup.mk' M g, QuotientGroup.mk' M x⁆ = 1 := by
        rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact hg x
      rw [commutatorElement_def] at h1
      exact mul_inv_eq_one.mp (by simpa [mul_assoc] using h1)
    have hqk := hq_comm.zpow_left k
    rw [commutatorElement_def, hqk.eq]
    group
  have hcover : ∀ x ∈ M ⊔ Subgroup.zpowers g, ∃ u ∈ M, ∃ k : ℤ, x = u * g ^ k := by
    let S : Subgroup G :=
      { carrier := {x : G | ∃ u ∈ M, ∃ k : ℤ, x = u * g ^ k}
        one_mem' := ⟨1, M.one_mem, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, hu₁, k₁, rfl⟩ ⟨u₂, hu₂, k₂, rfl⟩
          have hc : g ^ k₁ * u₂ * (g ^ k₁)⁻¹ ∈ M := hMnorm.conj_mem u₂ hu₂ (g ^ k₁)
          refine ⟨u₁ * (g ^ k₁ * u₂ * (g ^ k₁)⁻¹), M.mul_mem hu₁ hc, k₁ + k₂, ?_⟩
          rw [zpow_add]
          group
        inv_mem' := by
          rintro _ ⟨u, hu, k, rfl⟩
          have hc : (g ^ k)⁻¹ * u⁻¹ * ((g ^ k)⁻¹)⁻¹ ∈ M :=
            hMnorm.conj_mem u⁻¹ (M.inv_mem hu) (g ^ k)⁻¹
          refine ⟨(g ^ k)⁻¹ * u⁻¹ * ((g ^ k)⁻¹)⁻¹, hc, -k, ?_⟩
          rw [zpow_neg]
          group }
    have hle : M ⊔ Subgroup.zpowers g ≤ S := by
      refine sup_le ?_ ?_
      · intro u hu; exact ⟨u, hu, 0, by simp⟩
      · intro y hy
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        exact ⟨1, M.one_mem, k, by simp⟩
    intro x hx
    exact hle hx
  have hcent : ∀ x ∈ M ⊔ Subgroup.zpowers g, ∀ y : G, ⁅x, y⁆ ∈ M := by
    intro x hx y
    obtain ⟨u, hu, k, rfl⟩ := hcover x hx
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement, map_mul]
    have hu1 : QuotientGroup.mk' M u = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hu
    rw [hu1, one_mul, ← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hcomm_zpow k y
  have hnorm_top : (M ⊔ Subgroup.zpowers g).Normal := by
    refine ⟨fun x hx y ↦ ?_⟩
    have hc : ⁅x⁻¹, y⁆ ∈ M := hcent x⁻¹ ((M ⊔ Subgroup.zpowers g).inv_mem hx) y
    have heq : y * x * y⁻¹ = x * ⁅x⁻¹, y⁆ := by
      rw [commutatorElement_def]; group
    rw [heq]
    exact (M ⊔ Subgroup.zpowers g).mul_mem hx ((le_sup_left : M ≤ M ⊔ Subgroup.zpowers g) hc)
  exact
    { sub := Fin.snoc P.sub (M ⊔ Subgroup.zpowers g)
      gen := Fin.snoc P.gen g
      bot_eq := by simp [P.bot_eq]
      top_eq := by simp
      mono := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [P.top_eq]
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact P.mono i
      normal := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using hnorm_top
        · simpa using P.normal i
      central := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · intro x hx y
          simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, P.top_eq] at hx ⊢
          exact hcent x hx y
        · intro x hx y
          rw [Fin.succ_castSucc, Fin.snoc_castSucc] at hx
          rw [Fin.snoc_castSucc]
          exact P.central i x hx y
      gen_mem := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last, Fin.succ_last]
          exact (le_sup_right : Subgroup.zpowers g ≤ M ⊔ Subgroup.zpowers g)
            (Subgroup.mem_zpowers g)
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact P.gen_mem i
      gen_cover := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · intro x hx
          simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, P.top_eq] at hx ⊢
          exact hcover x hx
        · intro x hx
          rw [Fin.succ_castSucc, Fin.snoc_castSucc] at hx
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact P.gen_cover i x hx }

/-- Extend a partial central cyclic series ending at `M` by a list of generators `L` whose
commutators with `G` all lie in `M`, preserving all existing subgroups in the series. -/
theorem PartialCentralCyclicSeries.exists_extendList {G : Type*} [Group G] {r : ℕ}
    {M : Subgroup G} (P : PartialCentralCyclicSeries G r M) (L : List G)
    (hL : ∀ g ∈ L, ∀ x : G, ⁅g, x⁆ ∈ M) :
    ∃ P' : PartialCentralCyclicSeries G (r + L.length) (M ⊔ Subgroup.closure {g | g ∈ L}),
      ∀ i : Fin (r + 1), P'.sub ⟨i.val, by omega⟩ = P.sub i := by
  induction L generalizing r M with
  | nil =>
    have hbot : M ⊔ Subgroup.closure {g : G | g ∈ ([] : List G)} = M := by simp
    refine ⟨hbot.symm ▸ P, fun i ↦ ?_⟩
    have hcast : ∀ {N₁ N₂ : Subgroup G} (hN : N₁ = N₂)
        (R : PartialCentralCyclicSeries G r N₁),
        (hN ▸ R).sub i = R.sub i := by
      rintro N₁ _ rfl R; rfl
    exact hcast hbot.symm P
  | cons a L ih =>
    have ha : ∀ x : G, ⁅a, x⁆ ∈ M := hL a List.mem_cons_self
    have hL' : ∀ g ∈ L, ∀ x : G, ⁅g, x⁆ ∈ M ⊔ Subgroup.zpowers a := fun g hg x ↦
      (le_sup_left : M ≤ M ⊔ Subgroup.zpowers a) (hL g (List.mem_cons_of_mem a hg) x)
    obtain ⟨P2, hP2⟩ := ih (P.snoc a ha) hL'
    have hlen : r + 1 + L.length = r + (a :: L).length := by simp; omega
    have hsub :
        (M ⊔ Subgroup.zpowers a) ⊔ Subgroup.closure {g | g ∈ L} =
          M ⊔ Subgroup.closure {g | g ∈ a :: L} := by
      rw [sup_assoc, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
      congr 2
      ext x
      simp
    have hcast :
        ∀ {n₁ n₂ : ℕ} {N₁ N₂ : Subgroup G} (hn : n₁ = n₂) (hN : N₁ = N₂)
          (R : PartialCentralCyclicSeries G n₁ N₁) (k : ℕ) (hk₁ : k < n₁ + 1)
          (hk₂ : k < n₂ + 1),
          (hn ▸ hN ▸ R).sub ⟨k, hk₂⟩ = R.sub ⟨k, hk₁⟩ := by
      rintro n₁ _ N₁ _ rfl rfl R k hk₁ hk₂; rfl
    refine ⟨hlen ▸ hsub ▸ P2, fun i ↦ ?_⟩
    rw [hcast hlen hsub P2 i.val (by omega) (by omega)]
    have h1 := hP2 i.castSucc
    have hsnoc : (P.snoc a ha).sub i.castSucc = P.sub i := by
      simp [PartialCentralCyclicSeries.snoc]
    exact h1.trans hsnoc

/-- Convert a `PartialCentralCyclicSeries G r ⊤` into a `CentralCyclicSeries G r`. -/
def PartialCentralCyclicSeries.toFull {G : Type*} [Group G] {r : ℕ}
    (P : PartialCentralCyclicSeries G r ⊤) : CentralCyclicSeries G r where
  sub := P.sub
  gen := P.gen
  bot_eq := P.bot_eq
  top_eq := P.top_eq
  mono := P.mono
  normal := P.normal
  central := P.central
  gen_mem := P.gen_mem
  gen_cover := P.gen_cover

/-- Every finitely generated nilpotent group `H` with a normal subgroup `A ◁ H` admits a
`CentralCyclicSeries H r` having `A` as one of its members `C.sub t = A`. -/
theorem exists_centralCyclicSeries_through {H : Type*} [Group H] [Group.FG H]
    [Group.IsNilpotent H] (A : Subgroup H) [hAnorm : A.Normal] :
    ∃ (r : ℕ) (C : CentralCyclicSeries H r) (t : Fin (r + 1)), C.sub t = A := by
  obtain ⟨c, hc⟩ := Group.IsNilpotent.nilpotent (G := H)
  have hpoly : Group.IsPolycyclic H := Group.IsPolycyclic.of_fg_isNilpotent
  have hfg_sub : ∀ K : Subgroup H, Group.FG K := fun K ↦ (Group.IsPolycyclic.subgroup K).fg
  have hcastN :
      ∀ {n : ℕ} {N₁ N₂ : Subgroup H} (hN : N₁ = N₂)
        (R : PartialCentralCyclicSeries H n N₁) (i : Fin (n + 1)),
        (hN ▸ R).sub i = R.sub i := by
    rintro n N₁ _ rfl R i; rfl
  have refine_step :
      ∀ {r : ℕ} {M : Subgroup H} (P : PartialCentralCyclicSeries H r M) (K : Subgroup H)
        (hK : ∀ g ∈ K, ∀ x : H, ⁅g, x⁆ ∈ M),
        ∃ (r' : ℕ) (hr : r ≤ r') (P' : PartialCentralCyclicSeries H r' (M ⊔ K)),
          ∀ i : Fin (r + 1), P'.sub ⟨i.val, by omega⟩ = P.sub i := by
    intro r M P K hK
    obtain ⟨_, s, _, hs⟩ := Group.fg_iff'.mp (hfg_sub K)
    let L : List H := s.toList.map Subtype.val
    have hL : ∀ g ∈ L, ∀ x : H, ⁅g, x⁆ ∈ M := by
      intro g hg x
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
      exact hK y.val y.property x
    have hclos : Subgroup.closure {g | g ∈ L} = K := by
      have hset : {g : H | g ∈ L} = Subtype.val '' (s : Set K) := by
        ext x; simp [L]
      rw [hset]
      have hmap : Subgroup.closure (Subtype.val '' (s : Set K)) =
          Subgroup.map K.subtype (Subgroup.closure (s : Set K)) := by
        rw [MonoidHom.map_closure]; rfl
      rw [hmap, hs]
      ext x; simp
    obtain ⟨P0, hP0⟩ := P.exists_extendList L hL
    have hMeq : M ⊔ Subgroup.closure {g | g ∈ L} = M ⊔ K := congrArg (M ⊔ ·) hclos
    refine ⟨r + L.length, Nat.le_add_right r L.length, hMeq ▸ P0, fun i ↦ ?_⟩
    exact (hcastN hMeq P0 ⟨i.val, by omega⟩).trans (hP0 i)
  have hphase1 :
      ∀ k : ℕ, ∃ (r : ℕ),
        Nonempty (PartialCentralCyclicSeries H r (A ⊓ Subgroup.upperCentralSeries H k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ⟨{
        sub := fun _ ↦ ⊥
        gen := fun j ↦ Fin.elim0 j
        bot_eq := rfl
        top_eq := by simp [Subgroup.upperCentralSeries_zero]
        mono := fun j ↦ Fin.elim0 j
        normal := fun _ ↦ inferInstance
        central := fun j ↦ Fin.elim0 j
        gen_mem := fun j ↦ Fin.elim0 j
        gen_cover := fun j ↦ Fin.elim0 j }⟩⟩
    | succ k ih =>
      obtain ⟨r, ⟨P⟩⟩ := ih
      have hK : ∀ g ∈ A ⊓ Subgroup.upperCentralSeries H (k + 1), ∀ x : H,
          ⁅g, x⁆ ∈ A ⊓ Subgroup.upperCentralSeries H k := by
        intro g ⟨hgA, hgZ⟩ x
        refine ⟨?_, ?_⟩
        · have h1 : ⁅g, x⁆ = g * (x * g⁻¹ * x⁻¹) := by
            rw [commutatorElement_def]; group
          rw [h1]
          exact A.mul_mem hgA (hAnorm.conj_mem g⁻¹ (A.inv_mem hgA) x)
        · exact (Subgroup.mem_upperCentralSeries_succ_iff.mp hgZ) x
      obtain ⟨r', _, P', _⟩ := refine_step P (A ⊓ Subgroup.upperCentralSeries H (k + 1)) hK
      have hsup : (A ⊓ Subgroup.upperCentralSeries H k) ⊔
          (A ⊓ Subgroup.upperCentralSeries H (k + 1)) =
          A ⊓ Subgroup.upperCentralSeries H (k + 1) :=
        sup_eq_right.mpr (inf_le_inf_left A (Subgroup.upperCentralSeries_mono H (Nat.le_succ k)))
      exact ⟨r', ⟨hsup ▸ P'⟩⟩
  obtain ⟨rA, ⟨PA0⟩⟩ := hphase1 c
  have hAeq : A ⊓ Subgroup.upperCentralSeries H c = A := by rw [hc, inf_top_eq]
  let PA : PartialCentralCyclicSeries H rA A := hAeq ▸ PA0
  have hphase2 :
      ∀ k : ℕ, ∃ (r : ℕ) (hr : rA ≤ r)
        (P : PartialCentralCyclicSeries H r (A ⊔ Subgroup.upperCentralSeries H k)),
        P.sub ⟨rA, by omega⟩ = A := by
    intro k
    induction k with
    | zero =>
      have h0 : A ⊔ Subgroup.upperCentralSeries H 0 = A := by
        simp [Subgroup.upperCentralSeries_zero]
      refine ⟨rA, le_rfl, h0.symm ▸ PA, ?_⟩
      exact (hcastN h0.symm PA ⟨rA, by omega⟩).trans PA.top_eq
    | succ k ih =>
      obtain ⟨r, hr, P, hsubA⟩ := ih
      have hK : ∀ g ∈ Subgroup.upperCentralSeries H (k + 1), ∀ x : H,
          ⁅g, x⁆ ∈ A ⊔ Subgroup.upperCentralSeries H k := fun g hg x ↦
        (le_sup_right : Subgroup.upperCentralSeries H k ≤ A ⊔ Subgroup.upperCentralSeries H k)
          ((Subgroup.mem_upperCentralSeries_succ_iff.mp hg) x)
      obtain ⟨r', hr', P', hpres⟩ := refine_step P (Subgroup.upperCentralSeries H (k + 1)) hK
      have hsup : (A ⊔ Subgroup.upperCentralSeries H k) ⊔ Subgroup.upperCentralSeries H (k + 1) =
          A ⊔ Subgroup.upperCentralSeries H (k + 1) := by
        rw [sup_assoc, sup_eq_right.mpr (Subgroup.upperCentralSeries_mono H (Nat.le_succ k))]
      refine ⟨r', le_trans hr hr', hsup ▸ P', ?_⟩
      exact (hcastN hsup P' ⟨rA, by omega⟩).trans ((hpres ⟨rA, by omega⟩).trans hsubA)
  obtain ⟨r, hr, P, hsubA⟩ := hphase2 c
  have htop : A ⊔ Subgroup.upperCentralSeries H c = ⊤ := by rw [hc, sup_top_eq]
  let Ptop : PartialCentralCyclicSeries H r ⊤ := htop ▸ P
  exact ⟨r, Ptop.toFull, ⟨rA, by omega⟩, (hcastN htop P ⟨rA, by omega⟩).trans hsubA⟩

end RefineCentralSeries

end PaperLib
