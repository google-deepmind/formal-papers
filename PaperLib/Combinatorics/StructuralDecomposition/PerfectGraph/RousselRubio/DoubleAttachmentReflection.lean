/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A path attached to two consecutive vertices gives a reflection

Let `{a₁, a₂, a₃}` be a triangle in a graph in `F₇`, and let `F` be a set whose only neighbours of
`aᵢ` are single vertices `bᵢ`. This file treats a path `P` and a path `R` in `F` where the vertex of
`R` before its end on `P` sees exactly two consecutive vertices of `P`. It shows that `b₁, b₂, b₃`
lie in `F` and form a reflection of the triangle. It is one case of the result on catching a
triangle.

## Main results

* `isReflectionOfTriangle_of_double_attachment`: the reflection

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem getElem_congr_idx {V : Type*} {l : List V} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

private theorem mem_take_iff {V : Type*} {l : List V} {k : ℕ} {x : V} :
    x ∈ l.take k ↔ ∃ (m : ℕ) (h : m < l.length), m < k ∧ l[m]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_take] at hi
    exact ⟨i, by omega, by omega, by simp⟩
  · rintro ⟨m, hm, hmk, rfl⟩
    exact ⟨m, by rw [List.length_take]; omega, by simp⟩

private theorem mem_drop_iff {V : Type*} {l : List V} {k : ℕ} {x : V} :
    x ∈ l.drop k ↔ ∃ (m : ℕ) (h : m < l.length), k ≤ m ∧ l[m]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_drop] at hi
    exact ⟨k + i, by omega, by omega, by simp⟩
  · rintro ⟨m, hm, hkm, rfl⟩
    refine ⟨m - k, by rw [List.length_drop]; omega, ?_⟩
    simp only [List.getElem_drop]
    exact getElem_congr_idx _ _ (by omega)

private theorem isPathFrom_take {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.take (k + 1)) (p[0]'(by omega)) (p[k]'hk) := by
  refine ⟨isPathList_take hp (Nat.succ_pos k), ?_, ?_⟩
  · rw [List.head?_take]
    simp only [Nat.succ_ne_zero, ite_false]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  · rw [List.getLast?_take]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hk]
    rfl

private theorem isPathFrom_drop {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.drop k) (p[k]'hk) (p[p.length - 1]'(by omega)) := by
  refine ⟨isPathList_drop hp hk, ?_, ?_⟩
  · rw [List.head?_drop, List.getElem?_eq_getElem hk]
  · rw [List.getLast?_drop]
    simp only [Nat.not_le.mpr hk, ite_false]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

private theorem isPathFrom_congr {V : Type*} {G : SimpleGraph V} {l : List V}
    {x y x' y' : V} (h : IsPathFrom G l x y) (hx : x = x') (hy : y = y') :
    IsPathFrom G l x' y' :=
  ⟨h.1, hx ▸ h.2.1, hy ▸ h.2.2⟩

private def triple {α : Type*} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

private theorem triple_zero {α : Type*} (a b c : α) : triple a b c 0 = a := rfl
private theorem triple_one {α : Type*} (a b c : α) : triple a b c 1 = b := rfl
private theorem triple_two {α : Type*} (a b c : α) : triple a b c 2 = c := rfl

private theorem fin3_pairs {motive : Fin 3 → Fin 3 → Prop}
    (hsymm : ∀ i j : Fin 3, motive i j → motive j i)
    (h01 : motive 0 1) (h02 : motive 0 2) (h12 : motive 1 2) :
    ∀ i j : Fin 3, i ≠ j → motive i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact h01
      | exact h02
      | exact h12
      | exact hsymm _ _ h01
      | exact hsymm _ _ h02
      | exact hsymm _ _ h12

private theorem isPathFrom_cons {V : Type*} {G : SimpleGraph V} {p : List V}
    {a b c : V} (hp : IsPathFrom G p b c) (ha : a ∉ p)
    (hadj : ∀ x ∈ p, G.Adj a x ↔ x = b) : IsPathFrom G (a :: p) a c := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have hzero : p[0]'hpos = b := getElem_zero_of_head? hp.2.1 hpos
  refine ⟨?_, rfl, ?_⟩
  · refine ⟨by simp, List.nodup_cons.mpr ⟨ha, path_nodup hp.1⟩, ?_⟩
    intro i j hi hj
    cases i with
    | zero =>
        cases j with
        | zero => simp
        | succ j =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hadj _ (List.getElem_mem _), ← hzero,
              List.Nodup.getElem_inj_iff (path_nodup hp.1)]
            omega
    | succ i =>
        cases j with
        | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [SimpleGraph.adj_comm, hadj _ (List.getElem_mem _), ← hzero,
              List.Nodup.getElem_inj_iff (path_nodup hp.1)]
            omega
        | succ j =>
            simp only [List.getElem_cons_succ]
            rw [path_adj_iff hp.1]
            omega
  · rw [List.getLast?_cons_of_ne_nil (path_ne_nil hp.1)]
    exact hp.2.2

private theorem cross_cons {V : Type*} {G : SimpleGraph V} {L M : List V}
    {a c b d : V}
    (hac : G.Adj a c)
    (haM : ∀ v ∈ M, ¬ G.Adj a v)
    (hLc : ∀ u ∈ L, ¬ G.Adj u c)
    (hLM : ∀ u ∈ L, ∀ v ∈ M, G.Adj u v ↔ u = b ∧ v = d)
    (hab : a ≠ b) (hcd : c ≠ d) (haL : a ∉ L) (hcM : c ∉ M) :
    ∀ u ∈ a :: L, ∀ v ∈ c :: M,
      G.Adj u v ↔ (u = a ∧ v = c) ∨ (u = b ∧ v = d) := by
  intro u huAll v hvAll
  rcases List.mem_cons.mp huAll with rfl | huL
  · rcases List.mem_cons.mp hvAll with rfl | hvM
    · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => hac⟩
    · constructor
      · exact fun h => False.elim (haM v hvM h)
      · rintro (⟨_, rfl⟩ | ⟨h, -⟩)
        · exact False.elim (hcM hvM)
        · exact False.elim (hab h)
  · rcases List.mem_cons.mp hvAll with rfl | hvM
    · constructor
      · exact fun h => False.elim (hLc u huL h)
      · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
        · exact False.elim (haL huL)
        · exact False.elim (hcd h)
    · rw [hLM u huL v hvM]
      constructor
      · exact fun h => Or.inr h
      · rintro (⟨rfl, -⟩ | h)
        · exact False.elim (haL huL)
        · exact h

private theorem ends_eq_of_length_one {V : Type*} {G : SimpleGraph V} {p : List V}
    {a b : V} (hp : IsPathFrom G p a b) (hlen : p.length = 1) : a = b := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have h0 : p[0]'hpos = a := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hp.2.2 hpos
  rw [← h0, ← hl]
  exact getElem_congr_idx _ _ (by omega)

/-- Splits `P` at `(s, s + 1)` and trims `R` before `w` into three pairwise disjoint paths
`L₁, L₂, L₃` from `b₁, b₂, b₃` to `y, z, x`, with cross-adjacencies only among `{y, z, x}`. -/
private theorem three_paths_of_double_attachment {V : Type*} {G : SimpleGraph V}
    {b₁ b₂ b₃ w y z : V} {P R : List V} (hP : IsPathFrom G P b₁ b₂)
    (hR : IsPathFrom G R b₃ w) (hRlen : 2 ≤ R.length)
    (hinter : {v : V | v ∈ R} ∩ {v : V | v ∈ P} = {w})
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < P.length),
      ¬ G.Adj (R[t]'(by omega)) (P[d]'hd))
    {s : ℕ} (hs : s + 1 < P.length)
    (hy : y = P[s]'(by omega)) (hz : z = P[s + 1]'hs)
    (hattach : ∀ p ∈ P, G.Adj (R[R.length - 2]'(by omega)) p ↔ p = y ∨ p = z) :
    let x : V := R[R.length - 2]'(by omega)
    let L₁ : List V := P.take (s + 1)
    let L₂ : List V := (P.drop (s + 1)).reverse
    let L₃ : List V := R.take (R.length - 1)
    IsPathFrom G L₁ b₁ y ∧ IsPathFrom G L₂ b₂ z ∧ IsPathFrom G L₃ b₃ x ∧
    (∀ u ∈ L₁, ∀ v ∈ L₂, u ≠ v) ∧ (∀ u ∈ L₁, ∀ v ∈ L₃, u ≠ v) ∧
    (∀ u ∈ L₂, ∀ v ∈ L₃, u ≠ v) ∧
    (∀ u ∈ L₁, ∀ v ∈ L₂, G.Adj u v ↔ u = y ∧ v = z) ∧
    (∀ u ∈ L₁, ∀ v ∈ L₃, G.Adj u v ↔ u = y ∧ v = x) ∧
    (∀ u ∈ L₂, ∀ v ∈ L₃, G.Adj u v ↔ u = z ∧ v = x) := by
  intro x L₁ L₂ L₃
  have hPl := hP.isPathList
  have hPnd := hP.nodup
  have hPpos := path_length_pos hPl
  have hP0 : P[0]'hPpos = b₁ := getElem_zero_of_head? hP.head?_eq hPpos
  have hPlast : P[P.length - 1]'(by omega) = b₂ := getElem_last_of_getLast? hP.getLast?_eq hPpos
  have hRl := hR.isPathList
  have hRnd := hR.nodup
  have hRpos := path_length_pos hRl
  have hR0 : R[0]'hRpos = b₃ := getElem_zero_of_head? hR.head?_eq hRpos
  have hRlast : R[R.length - 1]'(by omega) = w := getElem_last_of_getLast? hR.getLast?_eq hRpos
  have hL₁ : IsPathFrom G L₁ b₁ y :=
    isPathFrom_congr (isPathFrom_take hPl (by omega)) hP0 hy.symm
  have hL₂ : IsPathFrom G L₂ b₂ z :=
    isPathFrom_congr (isPathFrom_reverse (isPathFrom_drop hPl hs)) hPlast hz.symm
  have hL₃ : IsPathFrom G L₃ b₃ x := by
    have h := isPathFrom_take hRl (k := R.length - 2) (by omega)
    rw [show R.length - 2 + 1 = R.length - 1 by omega] at h
    exact isPathFrom_congr h hR0 rfl
  have hL₃notP : ∀ v ∈ L₃, v ∉ P := by
    intro v hvL hvP
    have hv : v ∈ ({q : V | q ∈ R} ∩ {q : V | q ∈ P}) := ⟨List.mem_of_mem_take hvL, hvP⟩
    rw [hinter] at hv
    have hvw : v = w := Set.mem_singleton_iff.mp hv
    obtain ⟨m, hm, hmlt, rfl⟩ := mem_take_iff.mp hvL
    have := hRnd.getElem_inj_iff.mp (hvw.trans hRlast.symm); omega
  have hcrossPL₃ : ∀ (m : ℕ) (hm : m < P.length), ∀ v ∈ L₃,
      G.Adj (P[m]'hm) v ↔ (m = s ∨ m = s + 1) ∧ v = x := by
    intro m hm v hvL
    obtain ⟨t, ht, htlt, rfl⟩ := mem_take_iff.mp hvL
    refine ⟨fun hedge => ?_, fun ⟨hmidx, hvx⟩ => ?_⟩
    · by_cases htx : t = R.length - 2
      · subst t
        refine ⟨?_, rfl⟩
        rcases (hattach _ (List.getElem_mem hm)).mp hedge.symm with hp | hp
        · exact Or.inl (hPnd.getElem_inj_iff.mp (hp.trans hy))
        · exact Or.inr (hPnd.getElem_inj_iff.mp (hp.trans hz))
      · exact (hclean t m (by omega) hm hedge.symm).elim
    · rw [hvx]
      exact ((hattach _ (List.getElem_mem hm)).mpr
        (hmidx.elim (fun h => Or.inl (h ▸ hy.symm)) (fun h => Or.inr (h ▸ hz.symm)))).symm
  refine ⟨hL₁, hL₂, hL₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv he
    obtain ⟨m, hm, hmle, hmu⟩ := mem_take_iff.mp hu
    obtain ⟨n, hn, hnge, hnv⟩ := mem_drop_iff.mp (List.mem_reverse.mp hv)
    have := hPnd.getElem_inj_iff.mp (hmu.trans (he.trans hnv.symm)); omega
  · intro u hu v hv he; exact hL₃notP v hv (he ▸ List.mem_of_mem_take hu)
  · intro u hu v hv he; exact hL₃notP v hv (he ▸ List.mem_of_mem_drop (List.mem_reverse.mp hu))
  · intro u hu v hv
    obtain ⟨m, hm, hmle, rfl⟩ := mem_take_iff.mp hu
    obtain ⟨n, hn, hnge, rfl⟩ := mem_drop_iff.mp (List.mem_reverse.mp hv)
    rw [hP.adj_iff m n hm hn]
    refine ⟨fun hmn => ⟨hy.symm ▸ getElem_congr_idx _ _ (by omega),
      hz.symm ▸ getElem_congr_idx _ _ (by omega)⟩, fun ⟨hmy, hnz⟩ => ?_⟩
    have := hPnd.getElem_inj_iff.mp (hmy.trans hy)
    have := hPnd.getElem_inj_iff.mp (hnz.trans hz); omega
  · intro u hu v hv
    obtain ⟨m, hm, hmle, rfl⟩ := mem_take_iff.mp hu
    rw [hcrossPL₃ m hm v hv]
    refine ⟨fun ⟨hmidx, hvx⟩ => ⟨hmidx.elim
        (fun h => (getElem_congr_idx hm (by omega) h).trans hy.symm)
        (fun h => by omega), hvx⟩,
      fun ⟨hmy, hvx⟩ => ⟨Or.inl (hPnd.getElem_inj_iff.mp (hmy.trans hy)), hvx⟩⟩
  · intro u hu v hv
    obtain ⟨m, hm, hmge, rfl⟩ := mem_drop_iff.mp (List.mem_reverse.mp hu)
    rw [hcrossPL₃ m hm v hv]
    refine ⟨fun ⟨hmidx, hvx⟩ => ⟨hmidx.elim (fun h => by omega)
        (fun h => (getElem_congr_idx hm hs h).trans hz.symm), hvx⟩,
      fun ⟨hmz, hvx⟩ => ⟨Or.inr (hPnd.getElem_inj_iff.mp (hmz.trans hz)), hvx⟩⟩

/-- Prepends `a₁, a₂, a₃` to three disjoint paths `L₁, L₂, L₃` in `F` to build a prism between
`{a₁, a₂, a₃}` and `{y, z, x}`. -/
private theorem formPrism_of_three_paths {V : Type*} {G : SimpleGraph V}
    {A F : Set V} {a₁ a₂ a₃ b₁ b₂ b₃ x y z : V} {L₁ L₂ L₃ : List V}
    (hA : IsTriangle G A) (hAeq : A = {a₁, a₂, a₃})
    (haDistinct : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) (hdisj : Disjoint F A)
    (hadj : ∀ f ∈ F, (G.Adj a₁ f ↔ f = b₁) ∧ (G.Adj a₂ f ↔ f = b₂) ∧ (G.Adj a₃ f ↔ f = b₃))
    (hL₁ : IsPathFrom G L₁ b₁ y) (hL₂ : IsPathFrom G L₂ b₂ z) (hL₃ : IsPathFrom G L₃ b₃ x)
    (hL₁F : ∀ v ∈ L₁, v ∈ F) (hL₂F : ∀ v ∈ L₂, v ∈ F) (hL₃F : ∀ v ∈ L₃, v ∈ F)
    (hL₁L₂disj : ∀ u ∈ L₁, ∀ v ∈ L₂, u ≠ v) (hL₁L₃disj : ∀ u ∈ L₁, ∀ v ∈ L₃, u ≠ v)
    (hL₂L₃disj : ∀ u ∈ L₂, ∀ v ∈ L₃, u ≠ v)
    (hcross₁₂ : ∀ u ∈ L₁, ∀ v ∈ L₂, G.Adj u v ↔ u = y ∧ v = z)
    (hcross₁₃ : ∀ u ∈ L₁, ∀ v ∈ L₃, G.Adj u v ↔ u = y ∧ v = x)
    (hcross₂₃ : ∀ u ∈ L₂, ∀ v ∈ L₃, G.Adj u v ↔ u = z ∧ v = x)
    (hyz : G.Adj y z) (hyx : G.Adj y x) (hzx : G.Adj z x) :
    FormPrism G (triple a₁ a₂ a₃) (triple y z x) (a₁ :: L₁) (a₂ :: L₂) (a₃ :: L₃) := by
  have ha₁A : a₁ ∈ A := by rw [hAeq]; simp
  have ha₂A : a₂ ∈ A := by rw [hAeq]; simp
  have ha₃A : a₃ ∈ A := by rw [hAeq]; simp
  have hnotAF : ∀ a ∈ A, ∀ v ∈ F, a ≠ v := fun a ha v hv hav =>
    (Set.disjoint_left.mp hdisj) (hav ▸ hv) ha
  have hxF : x ∈ F := hL₃F x (mem_of_getLast?_eq_some hL₃.getLast?_eq)
  have hyF : y ∈ F := hL₁F y (mem_of_getLast?_eq_some hL₁.getLast?_eq)
  have hzF : z ∈ F := hL₂F z (mem_of_getLast?_eq_some hL₂.getLast?_eq)
  have hpath₁ : IsPathFrom G (a₁ :: L₁) a₁ y :=
    isPathFrom_cons hL₁ (fun h => hnotAF a₁ ha₁A _ (hL₁F a₁ h) rfl)
      (fun v hv => (hadj v (hL₁F v hv)).1)
  have hpath₂ : IsPathFrom G (a₂ :: L₂) a₂ z :=
    isPathFrom_cons hL₂ (fun h => hnotAF a₂ ha₂A _ (hL₂F a₂ h) rfl)
      (fun v hv => (hadj v (hL₂F v hv)).2.1)
  have hpath₃ : IsPathFrom G (a₃ :: L₃) a₃ x :=
    isPathFrom_cons hL₃ (fun h => hnotAF a₃ ha₃A _ (hL₃F a₃ h) rfl)
      (fun v hv => (hadj v (hL₃F v hv)).2.2)
  have hAA : ∀ i j : Fin 3, i ≠ j → G.Adj (triple a₁ a₂ a₃ i) (triple a₁ a₂ a₃ j) :=
    fin3_pairs (fun _ _ h => h.symm)
      (hA.2 a₁ ha₁A a₂ ha₂A haDistinct.1)
      (hA.2 a₁ ha₁A a₃ ha₃A haDistinct.2.1)
      (hA.2 a₂ ha₂A a₃ ha₃A haDistinct.2.2)
  have hBB : ∀ i j : Fin 3, i ≠ j → G.Adj (triple y z x i) (triple y z x j) :=
    fin3_pairs (fun _ _ h => h.symm) hyz hyx hzx
  have haabb : ∀ i j : Fin 3, triple a₁ a₂ a₃ i ≠ triple y z x j := fun i j => by
    fin_cases i <;> fin_cases j
    · exact hnotAF a₁ ha₁A y hyF
    · exact hnotAF a₁ ha₁A z hzF
    · exact hnotAF a₁ ha₁A x hxF
    · exact hnotAF a₂ ha₂A y hyF
    · exact hnotAF a₂ ha₂A z hzF
    · exact hnotAF a₂ ha₂A x hxF
    · exact hnotAF a₃ ha₃A y hyF
    · exact hnotAF a₃ ha₃A z hzF
    · exact hnotAF a₃ ha₃A x hxF
  have hcrossC₁₂ : ∀ u ∈ a₁ :: L₁, ∀ v ∈ a₂ :: L₂,
      G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = y ∧ v = z) :=
    cross_cons (hA.2 a₁ ha₁A a₂ ha₂A haDistinct.1)
      (fun v hv h => hL₁L₂disj b₁ (mem_of_head?_eq_some hL₁.head?_eq) v hv
        ((hadj v (hL₂F v hv)).1.mp h).symm)
      (fun u hu h => hL₁L₂disj u hu b₂ (mem_of_head?_eq_some hL₂.head?_eq)
        ((hadj u (hL₁F u hu)).2.1.mp h.symm))
      hcross₁₂ (hnotAF a₁ ha₁A y hyF) (hnotAF a₂ ha₂A z hzF)
      (fun h => hnotAF a₁ ha₁A _ (hL₁F a₁ h) rfl) (fun h => hnotAF a₂ ha₂A _ (hL₂F a₂ h) rfl)
  have hcrossC₁₃ : ∀ u ∈ a₁ :: L₁, ∀ v ∈ a₃ :: L₃,
      G.Adj u v ↔ (u = a₁ ∧ v = a₃) ∨ (u = y ∧ v = x) :=
    cross_cons (hA.2 a₁ ha₁A a₃ ha₃A haDistinct.2.1)
      (fun v hv h => hL₁L₃disj b₁ (mem_of_head?_eq_some hL₁.head?_eq) v hv
        ((hadj v (hL₃F v hv)).1.mp h).symm)
      (fun u hu h => hL₁L₃disj u hu b₃ (mem_of_head?_eq_some hL₃.head?_eq)
        ((hadj u (hL₁F u hu)).2.2.mp h.symm))
      hcross₁₃ (hnotAF a₁ ha₁A y hyF) (hnotAF a₃ ha₃A x hxF)
      (fun h => hnotAF a₁ ha₁A _ (hL₁F a₁ h) rfl) (fun h => hnotAF a₃ ha₃A _ (hL₃F a₃ h) rfl)
  have hcrossC₂₃ : ∀ u ∈ a₂ :: L₂, ∀ v ∈ a₃ :: L₃,
      G.Adj u v ↔ (u = a₂ ∧ v = a₃) ∨ (u = z ∧ v = x) :=
    cross_cons (hA.2 a₂ ha₂A a₃ ha₃A haDistinct.2.2)
      (fun v hv h => hL₂L₃disj b₂ (mem_of_head?_eq_some hL₂.head?_eq) v hv
        ((hadj v (hL₃F v hv)).2.1.mp h).symm)
      (fun u hu h => hL₂L₃disj u hu b₃ (mem_of_head?_eq_some hL₃.head?_eq)
        ((hadj u (hL₂F u hu)).2.2.mp h.symm))
      hcross₂₃ (hnotAF a₂ ha₂A z hzF) (hnotAF a₃ ha₃A x hxF)
      (fun h => hnotAF a₂ ha₂A _ (hL₂F a₂ h) rfl) (fun h => hnotAF a₃ ha₃A _ (hL₃F a₃ h) rfl)
  exact ⟨hAA, hBB, haabb, hpath₁, hpath₂, hpath₃, hcrossC₁₂, hcrossC₁₃, hcrossC₂₃⟩

/-- Once `b₁, b₂, b₃` form a triangle in `F`, they form a reflection of `{a₁, a₂, a₃}`. -/
private theorem isReflectionOfTriangle_of_adj_triple {V : Type*} {G : SimpleGraph V}
    {A F : Set V} {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (hA : IsTriangle G A) (hAeq : A = {a₁, a₂, a₃})
    (haDistinct : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃)
    (hbDistinct : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃)
    (hbF : b₁ ∈ F ∧ b₂ ∈ F ∧ b₃ ∈ F) (hdisj : Disjoint F A)
    (hadj : ∀ f ∈ F, (G.Adj a₁ f ↔ f = b₁) ∧ (G.Adj a₂ f ↔ f = b₂) ∧ (G.Adj a₃ f ↔ f = b₃))
    (h12 : G.Adj b₁ b₂) (h13 : G.Adj b₁ b₃) (h23 : G.Adj b₂ b₃) :
    ({b₁, b₂, b₃} : Set V) ⊆ F ∧ IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃ := by
  have hsub : ({b₁, b₂, b₃} : Set V) ⊆ F := by
    intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    exacts [hbF.1, hbF.2.1, hbF.2.2]
  refine ⟨hsub, by simpa [hAeq] using hA,
    ⟨by simp [hbDistinct.1, hbDistinct.2.1, hbDistinct.2.2], fun u hu v hv huv => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals try exact False.elim (huv rfl)
      exacts [h12, h13, h12.symm, h23, h13.symm, h23.symm]⟩,
    Set.disjoint_left.mpr fun v hvA hvB => (Set.disjoint_left.mp hdisj) (hsub hvB) (hAeq ▸ hvA),
    fun u hu v hv => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · simpa only [hu, hv, true_and, true_or, and_self] using (hadj b₁ hbF.1).1
  · simpa [hu, hv, haDistinct, hbDistinct, haDistinct.1.symm, hbDistinct.1.symm] using
      (hadj b₂ hbF.2.1).1
  · simpa [hu, hv, haDistinct, hbDistinct, haDistinct.1.symm, haDistinct.2.1.symm,
      hbDistinct.2.1.symm, hbDistinct.2.2.symm] using (hadj b₃ hbF.2.2).1
  · simpa [hu, hv, haDistinct, hbDistinct, haDistinct.1.symm, hbDistinct.1.symm] using
      (hadj b₁ hbF.1).2.1
  · simpa [hu, hv, haDistinct, hbDistinct] using (hadj b₂ hbF.2.1).2.1
  · simpa [hu, hv, haDistinct, hbDistinct, haDistinct.1.symm, hbDistinct.2.1.symm,
      hbDistinct.2.2.symm] using (hadj b₃ hbF.2.2).2.1
  · simpa [hu, hv, haDistinct, hbDistinct, haDistinct.2.1.symm, hbDistinct.2.1.symm] using
      (hadj b₁ hbF.1).2.2
  · simpa [hu, hv, haDistinct, hbDistinct, haDistinct.2.2.symm, haDistinct.2.1.symm,
      hbDistinct.1.symm, hbDistinct.2.2.symm] using (hadj b₂ hbF.2.1).2.2
  · simpa [hu, hv, haDistinct, hbDistinct] using (hadj b₃ hbF.2.2).2.2

/-- Let `G` be in `F₇`, let `{a₁, a₂, a₃}` be a triangle, and let `F` be disjoint from it such that
the only neighbour of each `aᵢ` in `F` is `bᵢ`. Let `P` and `R` be paths in `F` as in the proof of
the result on catching a triangle, where the vertex of `R` before its last vertex is adjacent on `P`
exactly to two consecutive vertices `y` and `z`. Then `b₁, b₂, b₃` lie in `F` and `{b₁, b₂, b₃}` is
a reflection of the triangle. -/
theorem isReflectionOfTriangle_of_double_attachment
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF7 G)
    (A F : Set V) (a₁ a₂ a₃ b₁ b₂ b₃ : V)
    (hA : IsTriangle G A)
    (hAeq : A = {a₁, a₂, a₃})
    (haDistinct : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃)
    (hbDistinct : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃)
    (hbF : b₁ ∈ F ∧ b₂ ∈ F ∧ b₃ ∈ F)
    (hdisj : Disjoint F A)
    (hadj : ∀ f ∈ F,
      (G.Adj a₁ f ↔ f = b₁) ∧
      (G.Adj a₂ f ↔ f = b₂) ∧
      (G.Adj a₃ f ↔ f = b₃))
    (P R : List V) (w : V)
    (hP : IsPathFrom G P b₁ b₂)
    (hPF : ∀ p ∈ P, p ∈ F)
    (hR : IsPathFrom G R b₃ w)
    (hRF : ∀ r ∈ R, r ∈ F)
    (hRlen : 2 ≤ R.length)
    (hinter : {v : V | v ∈ R} ∩ {v : V | v ∈ P} = {w})
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < P.length),
      ¬ G.Adj (R[t]'(by omega)) (P[d]'hd))
    (s : ℕ) (y z : V)
    (hs : s + 1 < P.length)
    (hy : y = P[s]'(by omega))
    (hz : z = P[s + 1]'hs)
    (hattach : ∀ p ∈ P,
      G.Adj (R[R.length - 2]'(by omega)) p ↔ p = y ∨ p = z) :
    ({b₁, b₂, b₃} : Set V) ⊆ F ∧
      IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃ := by
  have := Fintype.ofFinite V
  classical
  set x : V := R[R.length - 2]'(by omega)
  set L₁ : List V := P.take (s + 1)
  set L₂ : List V := (P.drop (s + 1)).reverse
  set L₃ : List V := R.take (R.length - 1)
  obtain ⟨hL₁, hL₂, hL₃, hL₁L₂disj, hL₁L₃disj, hL₂L₃disj, hcross₁₂, hcross₁₃, hcross₂₃⟩ :=
    three_paths_of_double_attachment hP hR hRlen hinter hclean hs hy hz hattach
  have hyz : G.Adj y z := by rw [hy, hz]; exact path_adj_succ hP.isPathList hs
  have hyx : G.Adj y x :=
    ((hattach y (by rw [hy]; exact List.getElem_mem (by omega))).mpr (Or.inl rfl)).symm
  have hzx : G.Adj z x :=
    ((hattach z (by rw [hz]; exact List.getElem_mem hs)).mpr (Or.inr rfl)).symm
  have hprism := formPrism_of_three_paths hA hAeq haDistinct hdisj hadj hL₁ hL₂ hL₃
    (fun v hv => hPF v (List.mem_of_mem_take hv))
    (fun v hv => hPF v (List.mem_of_mem_drop (List.mem_reverse.mp hv)))
    (fun v hv => hRF v (List.mem_of_mem_take hv))
    hL₁L₂disj hL₁L₃disj hL₂L₃disj hcross₁₂ hcross₁₃ hcross₂₃ hyz hyx hzx
  have hlen₁ : L₁.length ≤ 1 := by_contra fun hlong => hG.inF6.inF5.not_isLongPrism
    ⟨_, _, a₁ :: L₁, a₂ :: L₂, a₃ :: L₃, hprism, Or.inl (by rw [pathLength_cons]; omega)⟩
  have hlen₂ : L₂.length ≤ 1 := by_contra fun hlong => hG.inF6.inF5.not_isLongPrism
    ⟨_, _, a₁ :: L₁, a₂ :: L₂, a₃ :: L₃, hprism, Or.inr (Or.inl (by rw [pathLength_cons]; omega))⟩
  have hlen₃ : L₃.length ≤ 1 := by_contra fun hlong => hG.inF6.inF5.not_isLongPrism
    ⟨_, _, a₁ :: L₁, a₂ :: L₂, a₃ :: L₃, hprism, Or.inr (Or.inr (by rw [pathLength_cons]; omega))⟩
  have hb₁y : b₁ = y := ends_eq_of_length_one hL₁ (by
    have := path_length_pos hL₁.isPathList; dsimp only [L₁] at hlen₁; omega)
  have hb₂z : b₂ = z := ends_eq_of_length_one hL₂ (by
    have := path_length_pos hL₂.isPathList; dsimp only [L₂] at hlen₂; omega)
  have hb₃x : b₃ = x := ends_eq_of_length_one hL₃ (by
    have := path_length_pos hL₃.isPathList; dsimp only [L₃] at hlen₃; omega)
  exact isReflectionOfTriangle_of_adj_triple hA hAeq haDistinct hbDistinct hbF hdisj hadj
    (hb₁y ▸ hb₂z ▸ hyz) (hb₁y ▸ hb₃x ▸ hyx) (hb₂z ▸ hb₃x ▸ hzx)

end PaperLib.PerfectGraph
