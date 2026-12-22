module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareReduct

/-!
# Upward Extension of Embeddings and Full $\Sigma_1$-Soundness of the Reduct Tower

This module establishes the fine-structural upward extension theorem and the iterated reduct
tower for every Jensen level `jensen β` (`0 < β`):

1. `ZFSet.vecToTuple_get_eq_ordListToTuple`, `ZFSet.list_lex_trichotomy`, and
   `ZFSet.mapOrdList`: pushing finite decreasing lists of ordinals along `IsSigma1EmbA` while
   preserving strict monotonicity, `ordListToTuple`, and lexicographic order.
2. `ZFSet.exists_delta0A3_of_sigma1_with_hull_params`, `ZFSet.le_reductOrd_of_hull_amenable`,
   and `ZFSet.reductOrd_le_of_strictHullA`: exact characterization of `reductOrd` from a
   strict $\Sigma_1(B)$-Skolem hull plus amenability of the corresponding master code.
3. `ZFSet.exists_upward_extension_reduct`: given `0 < β`, amenable `⟨jensen β, B⟩` admitting a
   reduct parameter, `0 < ρ' ≤ reductOrd β B` with `A' = reductPred β B ∩ jensen ρ'` amenable,
   and `π : ⟨jensen τ₁, A0⟩ ≺_{Σ₁} ⟨jensen ρ', A'⟩`, constructs a unique upward extension
   `πS : ⟨jensen β0, B0⟩ ≺_{Σ₁} ⟨jensen β, B⟩` with `reductOrd β0 B0 = τ₁`,
   `reductPred β0 B0 = A0`, and `mapOrdList πS (reductParam β0 B0) = reductParam β B`.
4. `ZFSet.reductTower`, `ZFSet.exists_fo_formula_reductTower`, `ZFSet.reductTower_hasParam`
   (full $\Sigma_1$-soundness of the iterated reduct tower at every level `k : ℕ`), and
   `ZFSet.exists_iterated_upward_extension_full` / `ZFSet.exists_iterated_upward_extension_succ`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Ordinal Lists, Tuple Packing, and Pushforward Along `IsSigma1EmbA` -/

theorem vecToTuple_get_eq_ordListToTuple :
    ∀ p : List Ordinal.{u},
      vecToTuple (fun i : Fin p.length ↦ (p.get i).toZFSet) = ordListToTuple p
  | [] => rfl
  | a :: l => by
    simp only [List.length_cons, vecToTuple_succ, ordListToTuple_cons, List.get_eq_getElem]
    exact congrArg (pair a.toZFSet) (vecToTuple_get_eq_ordListToTuple l)

theorem list_lex_trichotomy :
    ∀ p q : List Ordinal.{u}, List.Lex (· < ·) p q ∨ p = q ∨ List.Lex (· < ·) q p
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl List.Lex.nil
  | _ :: _, [] => Or.inr (Or.inr List.Lex.nil)
  | a :: l, b :: l' => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (List.Lex.rel hab)
    · rcases list_lex_trichotomy l l' with h | rfl | h
      · exact Or.inl (List.Lex.cons h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.Lex.cons h))
    · exact Or.inr (Or.inr (List.Lex.rel hba))

/-- Pushforward of a list of ordinals `< ω * ρ0` along an embedding `π`, returning the ranks
of `π o.toZFSet`. -/
noncomputable def mapOrdList (π : ZFSet.{u} → ZFSet.{u}) (p : List Ordinal.{u}) :
    List Ordinal.{u} :=
  p.map fun o ↦ (π o.toZFSet).rank

@[simp] theorem mapOrdList_nil (π : ZFSet.{u} → ZFSet.{u}) : mapOrdList π [] = [] := rfl

@[simp] theorem mapOrdList_cons (π : ZFSet.{u} → ZFSet.{u}) (a : Ordinal.{u})
    (l : List Ordinal.{u}) :
    mapOrdList π (a :: l) = (π a.toZFSet).rank :: mapOrdList π l := rfl

theorem mapOrdList_length (π : ZFSet.{u} → ZFSet.{u}) (p : List Ordinal.{u}) :
    (mapOrdList π p).length = p.length :=
  List.length_map _

theorem IsSigma1EmbA.map_rank_toZFSet {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {o : Ordinal.{u}} (ho : o < Ordinal.omega0 * ρ0) :
    (π o.toZFSet).rank < Ordinal.omega0 * ρ ∧ ((π o.toZFSet).rank).toZFSet = π o.toZFSet := by
  obtain ⟨η, hηlt, hηeq⟩ := hπ.map_isOrdinal hρ0 ho
  have hr : (π o.toZFSet).rank = η := by rw [hηeq, rank_toZFSet]
  rw [hr]
  exact ⟨hηlt, hηeq.symm⟩

theorem IsSigma1EmbA.mapOrdList_lt {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {p : List Ordinal.{u}} (hp : ∀ o ∈ p, o < Ordinal.omega0 * ρ0) :
    ∀ o ∈ mapOrdList π p, o < Ordinal.omega0 * ρ := by
  intro o ho
  obtain ⟨a, hap, rfl⟩ := List.mem_map.mp ho
  exact (hπ.map_rank_toZFSet hρ0 (hp a hap)).1

theorem IsSigma1EmbA.mapOrdList_toZFSet {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {p : List Ordinal.{u}} (hp : ∀ o ∈ p, o < Ordinal.omega0 * ρ0) :
    p.map (fun o ↦ π o.toZFSet) = (mapOrdList π p).map Ordinal.toZFSet := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, mapOrdList_cons, List.cons.injEq]
    exact ⟨(hπ.map_rank_toZFSet hρ0 (hp a (List.mem_cons_self ..))).2.symm,
      ih fun o ho ↦ hp o (List.mem_cons_of_mem a ho)⟩

theorem IsSigma1EmbA.mapOrdList_ordListToTuple {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {p : List Ordinal.{u}} (hp : ∀ o ∈ p, o < Ordinal.omega0 * ρ0) :
    π (ordListToTuple p) = ordListToTuple (mapOrdList π p) :=
  hπ.map_ordListToTuple hρ0 hp (hπ.mapOrdList_toZFSet hρ0 hp)

theorem IsSigma1EmbA.map_rank_lt_iff {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {a b : Ordinal.{u}} (ha : a < Ordinal.omega0 * ρ0) (hb : b < Ordinal.omega0 * ρ0) :
    (π a.toZFSet).rank < (π b.toZFSet).rank ↔ a < b := by
  have h1 := (hπ.map_rank_toZFSet hρ0 ha).2
  have h2 := (hπ.map_rank_toZFSet hρ0 hb).2
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, h1, h2,
    ← hπ.mem_iff hρ0 (toZFSet_mem_jensen_iff.mpr ha) (toZFSet_mem_jensen_iff.mpr hb),
    Ordinal.toZFSet_mem_toZFSet_iff]

theorem IsSigma1EmbA.mapOrdList_pairwise {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {p : List Ordinal.{u}} (hp : ∀ o ∈ p, o < Ordinal.omega0 * ρ0)
    (hpw : p.Pairwise (· > ·)) : (mapOrdList π p).Pairwise (· > ·) := by
  induction p with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    simp only [mapOrdList_cons, List.pairwise_cons] at hpw ⊢
    refine ⟨fun x hx ↦ ?_, ih (fun o ho ↦ hp o (List.mem_cons_of_mem a ho)) hpw.2⟩
    obtain ⟨b, hbl, rfl⟩ := List.mem_map.mp hx
    exact (hπ.map_rank_lt_iff hρ0 (hp b (List.mem_cons_of_mem a hbl))
      (hp a (List.mem_cons_self ..))).mpr (hpw.1 b hbl)

theorem IsSigma1EmbA.mapOrdList_lex {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π) :
    ∀ {p q : List Ordinal.{u}}, (∀ o ∈ p, o < Ordinal.omega0 * ρ0) →
      (∀ o ∈ q, o < Ordinal.omega0 * ρ0) →
      List.Lex (· < ·) p q → List.Lex (· < ·) (mapOrdList π p) (mapOrdList π q)
  | [], _ :: _, _, _, _ => List.Lex.nil
  | a :: l, b :: l', hp, hq, hlex => by
    cases hlex with
    | rel hab =>
      exact List.Lex.rel ((hπ.map_rank_lt_iff hρ0 (hp a (List.mem_cons_self ..))
        (hq b (List.mem_cons_self ..))).mpr hab)
    | cons htail =>
      exact List.Lex.cons (hπ.mapOrdList_lex hρ0 (fun o ho ↦ hp o (List.mem_cons_of_mem a ho))
        (fun o ho ↦ hq o (List.mem_cons_of_mem a ho)) htail)

theorem IsSigma1EmbA.mapOrdList_set {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {p : List Ordinal.{u}} (hp : ∀ o ∈ p, o < Ordinal.omega0 * ρ0) :
    {z : ZFSet.{u} | ∃ o ∈ mapOrdList π p, z = o.toZFSet} =
      π '' {z : ZFSet.{u} | ∃ o ∈ p, z = o.toZFSet} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨a, hap, rfl⟩ := List.mem_map.mp ho
    exact ⟨a.toZFSet, ⟨a, hap, rfl⟩, (hπ.map_rank_toZFSet hρ0 (hp a hap)).2.symm⟩
  · rintro ⟨_, ⟨a, hap, rfl⟩, rfl⟩
    exact ⟨(π a.toZFSet).rank, List.mem_map.mpr ⟨a, hap, rfl⟩,
      (hπ.map_rank_toZFSet hρ0 (hp a hap)).2.symm⟩

theorem mapOrdList_congr {π₁ π₂ : ZFSet.{u} → ZFSet.{u}} {p : List Ordinal.{u}}
    (heq : ∀ o ∈ p, π₁ o.toZFSet = π₂ o.toZFSet) :
    mapOrdList π₁ p = mapOrdList π₂ p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [mapOrdList_cons, List.cons.injEq]
    exact ⟨congrArg ZFSet.rank (heq a (List.mem_cons_self ..)),
      ih fun o ho ↦ heq o (List.mem_cons_of_mem a ho)⟩

/-- Pulling back a strictly decreasing ordinal list `p₁` along `π : jensen ρ0 → jensen ρ`
when every `o ∈ p₁` has `o.toZFSet ∈ ran(π)`. -/
theorem IsSigma1EmbA.exists_pullback_ordList {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {p₁ : List Ordinal.{u}} (hp₁_pw : p₁.Pairwise (· > ·))
    (hRan : ∀ o ∈ p₁, ∃ x ∈ jensen ρ0, π x = o.toZFSet) :
    ∃ p0 : List Ordinal.{u}, p0.Pairwise (· > ·) ∧ (∀ o ∈ p0, o < Ordinal.omega0 * ρ0) ∧
      mapOrdList π p0 = p₁ := by
  have hBase : ∀ q : List Ordinal.{u}, (∀ o ∈ q, ∃ x ∈ jensen ρ0, π x = o.toZFSet) →
      ∃ q0 : List Ordinal.{u}, (∀ o ∈ q0, o < Ordinal.omega0 * ρ0) ∧ mapOrdList π q0 = q := by
    intro q
    induction q with
    | nil => intro _; exact ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
    | cons a l ih =>
      intro hR
      obtain ⟨x, hxJ, hxEq⟩ := hR a (List.mem_cons_self ..)
      have hOrd : x.IsOrdinal := by
        have h1 : d0AIsOrdinal.Eval A ![π x] :=
          (eval_d0A_isOrdinal A).mpr (hxEq ▸ isOrdinal_toZFSet a)
        have hvec : π ∘ ![x] = ![π x] := funext fun i ↦ by match i with | 0 => rfl
        rw [← hvec] at h1
        exact (eval_d0A_isOrdinal A0).mp ((hπ.eval_delta0 hρ0 d0AIsOrdinal (xs := ![x])
          (fun i ↦ by match i with | 0 => exact hxJ)).mpr h1)
      have hxlt : x.rank < Ordinal.omega0 * ρ0 :=
        toZFSet_mem_jensen_iff.mp (hOrd.toZFSet_rank_eq.symm ▸ hxJ)
      have hxπ : (π x.rank.toZFSet).rank = a := by
        rw [hOrd.toZFSet_rank_eq, hxEq, rank_toZFSet]
      obtain ⟨l0, hl0lt, hl0map⟩ := ih fun o ho ↦ hR o (List.mem_cons_of_mem a ho)
      refine ⟨x.rank :: l0, fun o ho ↦ ?_, by simp [hxπ, hl0map]⟩
      rcases List.mem_cons.mp ho with rfl | hol
      · exact hxlt
      · exact hl0lt o hol
  obtain ⟨p0, hp0lt, hp0map⟩ := hBase p₁ hRan
  refine ⟨p0, ?_, hp0lt, hp0map⟩
  clear hBase hRan
  induction p0 generalizing p₁ with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    cases p₁ with
    | nil => simp at hp0map
    | cons b l₁ =>
      simp only [mapOrdList_cons, List.cons.injEq] at hp0map
      obtain ⟨rfl, rfl⟩ := hp0map
      rw [List.pairwise_cons] at hp₁_pw ⊢
      refine ⟨fun x hxl ↦ ?_,
        ih hp₁_pw.2 (fun o ho ↦ hp0lt o (List.mem_cons_of_mem a ho)) rfl⟩
      exact (hπ.map_rank_lt_iff hρ0 (hp0lt x (List.mem_cons_of_mem a hxl))
        (hp0lt a (List.mem_cons_self ..))).mp (hp₁_pw.1 _ (List.mem_map.mpr ⟨x, hxl, rfl⟩))

/-! ### 2. Hull Parameter Elimination and Exact `reductOrd` Characterization -/

/-- Eliminating arbitrary parameters `ps : Fin n → jensen β0` from a $\Sigma_1(B0)$ formula
when `jensen β0 = StrictHullA β0 B0 (jensen τ₁ ∪ p0)`: reduces to a single `Delta0A 3` formula
using only `ordListToTuple p0` and one parameter `a0 ∈ jensen τ₁`. -/
theorem exists_delta0A3_of_sigma1_with_hull_params {β0 τ₁ : Ordinal.{u}} {B0 : Set ZFSet.{u}}
    (hβ0 : 0 < β0) (hτ₁ : 0 < τ₁) (hτ₁le : τ₁ ≤ β0)
    {p0 : List Ordinal.{u}}
    (hHull : ∀ y ∈ jensen β0,
      y ∈ StrictHullA β0 B0 ({z | z ∈ jensen τ₁} ∪ {z | ∃ o ∈ p0, z = o.toZFSet}))
    {n : ℕ} (φ : Delta0A (n + 2)) (ps : Fin n → ZFSet.{u}) (hps : ∀ i, ps i ∈ jensen β0) :
    ∃ (ψ : Delta0A 3) (a0 : ZFSet.{u}), a0 ∈ jensen τ₁ ∧
      ∀ x ∈ jensen τ₁,
        (∃ z ∈ jensen β0, φ.Eval B0 (Fin.snoc (Fin.snoc ps x) z)) ↔
          ∃ w ∈ jensen β0, ψ.Eval B0 ![ordListToTuple p0, pair a0 x, w] := by
  have htr := isTransitive_jensen β0
  have hrc := isRudClosedSet_jensen_of_pos hβ0
  obtain ⟨φ1, hφ1⟩ := exists_delta0A_pack_vec (k := 2) φ
  let p : ZFSet.{u} := vecToTuple ps
  have hpJ : p ∈ jensen β0 := vecToTuple_mem_jensen hβ0 ps hps
  let p0Vec : Fin p0.length → ZFSet.{u} := fun i ↦ (p0.get i).toZFSet
  have hSetEq : {z : ZFSet.{u} | ∃ o ∈ p0, z = o.toZFSet} = Set.range p0Vec := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_range, p0Vec]
    constructor
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem ho
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p0.get i, List.get_mem p0 i, rfl⟩
  have hpHull : p ∈ StrictHullA β0 B0 ({z | z ∈ jensen τ₁} ∪ Set.range p0Vec) :=
    hSetEq ▸ hHull p hpJ
  obtain ⟨θ, a0, ha0τ, ⟨u0, hu0J, hθ0⟩, hθUniq⟩ :=
    exists_delta0A4_of_mem_strictHullA hτ₁ p0Vec hpHull
  rw [vecToTuple_get_eq_ordListToTuple p0] at hθ0 hθUniq
  -- Build `ψ : Delta0A 3` (vars: `0 = p0Tup, 1 = ax, 2 = w`) binding `a=3, x=4, y=5, u=6, z=7`:
  let inner : Delta0A 8 :=
    (d0AEqPair.mapVars ![1, 3, 4]).and
      ((θ.mapVars ![0, 3, 5, 6]).and (φ1.mapVars ![5, 4, 7]))
  let ψ : Delta0A 3 :=
    Delta0A.bdEx (2 : Fin 3) <| Delta0A.bdEx (2 : Fin 4) <| Delta0A.bdEx (2 : Fin 5) <|
      Delta0A.bdEx (2 : Fin 6) <| Delta0A.bdEx (2 : Fin 7) inner
  refine ⟨ψ, a0, ha0τ, fun x hxτ ↦ ?_⟩
  have hSnoc : ∀ z : ZFSet.{u},
      Fin.append ps ![x, z] = Fin.snoc (Fin.snoc ps x) z := fun z ↦ by
    funext i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      have h1 : Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) := Fin.ext (by simp)
      rw [h1, Fin.append_right]; rfl
    | cast i1 =>
      cases i1 using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        have h1 : (Fin.last n).castSucc = Fin.natAdd n (0 : Fin 2) := Fin.ext (by simp)
        rw [h1, Fin.append_right]; rfl
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        have h1 : j.castSucc.castSucc = Fin.castAdd 2 j := Fin.ext rfl
        rw [h1, Fin.append_left]
  have hEval : ∀ w : ZFSet.{u}, ψ.Eval B0 ![ordListToTuple p0, pair a0 x, w] ↔
      ∃ a ∈ w, ∃ x' ∈ w, ∃ y ∈ w, ∃ u ∈ w, ∃ z ∈ w,
        pair a0 x = pair a x' ∧ θ.Eval B0 ![ordListToTuple p0, a, y, u] ∧
          φ1.Eval B0 ![y, x', z] := by
    intro w
    simp only [ψ, inner, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    refine exists_congr fun a ↦ and_congr (by rfl) (exists_congr fun x' ↦ and_congr (by rfl)
      (exists_congr fun y ↦ and_congr (by rfl) (exists_congr fun u ↦ and_congr (by rfl)
      (exists_congr fun z ↦ and_congr (by rfl) ?_))))
    let env : Fin 8 → ZFSet.{u} :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![ordListToTuple p0, pair a0 x, w] a)
        x') y) u) z
    have hV1 : env ∘ ![(1 : Fin 8), 3, 4] = ![pair a0 x, a, x'] := funext fun r ↦ by
      match r with | 0 | 1 | 2 => rfl
    have hV2 : env ∘ ![(0 : Fin 8), 3, 5, 6] = ![ordListToTuple p0, a, y, u] := funext fun r ↦ by
      match r with | 0 | 1 | 2 | 3 => rfl
    have hV3 : env ∘ ![(5 : Fin 8), 4, 7] = ![y, x', z] := funext fun r ↦ by
      match r with | 0 | 1 | 2 => rfl
    change d0AEqPair.Eval B0 (env ∘ ![1, 3, 4]) ∧
      θ.Eval B0 (env ∘ ![0, 3, 5, 6]) ∧ φ1.Eval B0 (env ∘ ![5, 4, 7]) ↔ _
    rw [hV1, eval_d0A_eq_pair, hV2, hV3]
  constructor
  · rintro ⟨z, hzJ, hφz⟩
    have ha0J : a0 ∈ jensen β0 := jensen_subset_of_le hτ₁le ha0τ
    have hxJ : x ∈ jensen β0 := jensen_subset_of_le hτ₁le hxτ
    let w : ZFSet.{u} := insert a0 (insert x (insert p (insert u0 {z})))
    have hwJ : w ∈ jensen β0 :=
      hrc.insert_mem ha0J (hrc.insert_mem hxJ (hrc.insert_mem hpJ
        (hrc.insert_mem hu0J (hrc.singleton_mem hzJ))))
    refine ⟨w, hwJ, (hEval w).mpr ⟨a0, by simp [w], x, by simp [w], p, by simp [w],
      u0, by simp [w], z, by simp [w], rfl, hθ0, ?_⟩⟩
    have hCons : Fin.cons p ![x, z] = ![p, x, z] := funext fun r ↦ by
      match r with | 0 | 1 | 2 => rfl
    rw [← hCons, hφ1 B0 ps ![x, z], hSnoc z]
    exact hφz
  · rintro ⟨w, hwJ, hEv⟩
    obtain ⟨a, _, x', _, y, hyw, u, huw, z, hzw, hPair, hθy, hφ1y⟩ := (hEval w).mp hEv
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hPair
    have hyEq : y = p := hθUniq y (htr.mem_trans hyw hwJ) ⟨u, htr.mem_trans huw hwJ, hθy⟩
    subst hyEq
    refine ⟨z, htr.mem_trans hzw hwJ, ?_⟩
    have hCons : Fin.cons p ![x, z] = ![p, x, z] := funext fun r ↦ by
      match r with | 0 | 1 | 2 => rfl
    rw [← hSnoc z, ← hφ1 B0 ps ![x, z], hCons]
    exact hφ1y

/-- If `jensen β0 = StrictHullA β0 B0 (jensen τ₁ ∪ p0)` and the master code
`masterCodeA β0 τ₁ B0 (ordListToTuple p0)` is amenable over `jensen τ₁`, then
`τ₁ ≤ reductOrd β0 B0`. -/
theorem le_reductOrd_of_hull_amenable {β0 τ₁ : Ordinal.{u}} {B0 : Set ZFSet.{u}}
    (hβ0 : 0 < β0) (hτ₁ : 0 < τ₁) (hτ₁le : τ₁ ≤ β0)
    {p0 : List Ordinal.{u}}
    (hHull : ∀ y ∈ jensen β0,
      y ∈ StrictHullA β0 B0 ({z | z ∈ jensen τ₁} ∪ {z | ∃ o ∈ p0, z = o.toZFSet}))
    (hAm : IsAmenable τ₁ (masterCodeA β0 τ₁ B0 (ordListToTuple p0))) :
    τ₁ ≤ reductOrd β0 B0 := by
  by_contra hlt
  have hρlt : reductOrd β0 B0 < τ₁ := lt_of_not_ge hlt
  have hrcτ := isRudClosedSet_jensen_of_pos hτ₁
  obtain ⟨_, _, D, hDS1, _, hNoRep⟩ := reductOrd_spec (A := B0) hβ0
  obtain ⟨_, n, φ, ps, hps, hDdef⟩ := hDS1
  obtain ⟨ψ, a0, ha0τ, hψ⟩ :=
    exists_delta0A3_of_sigma1_with_hull_params hβ0 hτ₁ hτ₁le hHull φ ps hps
  let δ := reductOrd β0 B0
  have hJδτ : jensen δ ∈ jensen τ₁ := jensen_mem_of_lt hρlt
  have hcτ : ψ.toZFCode.{u} ∈ jensen τ₁ := ψ.toZFCode_mem_jensen hτ₁
  let u : ZFSet.{u} := ({ψ.toZFCode.{u}} : ZFSet.{u}).prod (({a0} : ZFSet.{u}).prod (jensen δ))
  have huτ : u ∈ jensen τ₁ :=
    hrcτ.prod_mem (hrcτ.singleton_mem hcτ) (hrcτ.prod_mem (hrcτ.singleton_mem ha0τ) hJδτ)
  let t : ZFSet.{u} := u.sep (· ∈ masterCodeA β0 τ₁ B0 (ordListToTuple p0))
  have htτ : t ∈ jensen τ₁ := hAm.2 u huτ
  let s : ZFSet.{u} := (jensen δ).sep fun x ↦ pair ψ.toZFCode.{u} (pair a0 x) ∈ t
  have hsτ : s ∈ jensen τ₁ := by
    have hD0' : IsD0 4 (fun ws : Fin 4 → ZFSet.{u} ↦
        pair (ws 1) (pair (ws 2) (ws 0)) ∈ ws 3) := by
      have hSub : ∀ ws : Fin 4 → ZFSet.{u}, pair (ws 1) (pair (ws 2) (ws 0)) ∈ ws 3 ↔
          ∃ q ∈ ws 3, ∃ r ∈ q, ∃ y ∈ r,
            q = pair (ws 1) y ∧ y = pair (ws 2) (ws 0) := fun ws ↦ by
        constructor
        · intro hmem
          refine ⟨pair (ws 1) (pair (ws 2) (ws 0)), hmem,
            {ws 1, pair (ws 2) (ws 0)}, mem_insert_of_mem _ (mem_singleton.mpr rfl),
            pair (ws 2) (ws 0), mem_insert_of_mem _ (mem_singleton.mpr rfl), rfl, rfl⟩
        · rintro ⟨q, hq, _, _, y, _, rfl, rfl⟩; exact hq
      have hBase : IsD0 4 (fun ws : Fin 4 → ZFSet.{u} ↦
          ∃ q ∈ ws 3, ∃ r ∈ q, ∃ y ∈ r, q = pair (ws 1) y ∧ y = pair (ws 2) (ws 0)) :=
        IsD0.bdEx 3 <| IsD0.bdEx 0 <| IsD0.bdEx 0 <|
          (isD0_eq_pair.relabel ![2, 4, 0]).and (isD0_eq_pair.relabel ![0, 5, 3])
      obtain ⟨φB, hφB_d0, hφB⟩ := hBase
      exact ⟨φB, hφB_d0, fun ws ↦ (hSub ws).trans (hφB ws)⟩
    exact hrcτ hD0'.isRudimentary_sep ![jensen δ, ψ.toZFCode.{u}, a0, t] (fun i ↦ by
      match i with | 0 => exact hJδτ | 1 => exact hcτ | 2 => exact ha0τ | 3 => exact htτ)
  refine hNoRep ⟨s, jensen_subset_of_le hτ₁le hsτ, fun x hxδ ↦ ?_⟩
  have hxτ : x ∈ jensen τ₁ := jensen_subset_of_le hρlt.le hxδ
  have hxβ : x ∈ jensen β0 := jensen_subset_of_le hτ₁le hxτ
  have hPairU : pair ψ.toZFCode.{u} (pair a0 x) ∈ u :=
    pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,
      pair_mem_prod.mpr ⟨mem_singleton.mpr rfl, hxδ⟩⟩
  have hPairτ : pair ψ.toZFCode.{u} (pair a0 x) ∈ jensen τ₁ :=
    hrcτ.pair_mem hcτ (hrcτ.pair_mem ha0τ hxτ)
  simp only [s, t, mem_sep, hPairU, true_and]
  rw [hDdef x hxβ, hψ x hxτ]
  constructor
  · rintro ⟨w, hwJ, hEv⟩
    exact ⟨hxδ, hPairτ, ψ, pair a0 x, hrcτ.pair_mem ha0τ hxτ, rfl, w, hwJ, hEv⟩
  · rintro ⟨_, _, φ', x', _, hEq, w, hwJ, hEv⟩
    obtain ⟨hCode, rfl⟩ := pair_inj.mp hEq
    have hφEq : φ' = ψ := Delta0A.toZFCode_injective hCode.symm
    subst hφEq
    exact ⟨w, hwJ, hEv⟩

/-- Diagonal upper bound on `reductOrd`: whenever `⟨jensen β0, B0⟩` is amenable and equals
`StrictHullA β0 B0 (jensen τ₁ ∪ p0)`, its master code over `jensen τ₁` cannot be represented
by any element of `jensen β0`, so `reductOrd β0 B0 ≤ τ₁`. -/
theorem reductOrd_le_of_strictHullA {β0 τ₁ : Ordinal.{u}} {B0 : Set ZFSet.{u}}
    (hβ0 : 0 < β0) (hB0 : IsAmenable β0 B0) (hτ₁ : 0 < τ₁) (hτ₁le : τ₁ ≤ β0)
    {p0 : List Ordinal.{u}} (hp0 : ∀ o ∈ p0, o < Ordinal.omega0 * β0)
    (hHull : ∀ y ∈ jensen β0,
      y ∈ StrictHullA β0 B0 ({z | z ∈ jensen τ₁} ∪ {z | ∃ o ∈ p0, z = o.toZFSet})) :
    reductOrd β0 B0 ≤ τ₁ := by
  have htr := isTransitive_jensen β0
  have hrc := isRudClosedSet_jensen_of_pos hβ0
  have hrcτ := isRudClosedSet_jensen_of_pos hτ₁
  have hp0Tup : ordListToTuple p0 ∈ jensen β0 := ordListToTuple_mem_jensen hβ0 hp0
  refine reductOrd_le_of_hasNew ⟨hτ₁, hτ₁le, masterCodeA β0 τ₁ B0 (ordListToTuple p0),
    isSigma1SetA_masterCodeA hβ0 hB0 hτ₁le hp0Tup, fun _ h ↦ h.1, ?_⟩
  rintro ⟨s, hsJ, hsRep⟩
  let p0Vec : Fin p0.length → ZFSet.{u} := fun i ↦ (p0.get i).toZFSet
  have hSetEq : {z : ZFSet.{u} | ∃ o ∈ p0, z = o.toZFSet} = Set.range p0Vec := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_range, p0Vec]
    constructor
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem ho
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p0.get i, List.get_mem p0 i, rfl⟩
  obtain ⟨θ, x₀, hx₀τ, ⟨u₀, hu₀J, hθ₀⟩, hθUniq⟩ :=
    exists_delta0A4_of_mem_strictHullA hτ₁ p0Vec (hSetEq ▸ hHull s hsJ)
  rw [vecToTuple_get_eq_ordListToTuple p0] at hθ₀ hθUniq
  -- Diagonal `φD : Delta0A 3` (`0 = p0Tup, 1 = e, 2 = w`) binding `c=3, x=4, y=5, u=6, q=7`:
  obtain ⟨φD, hEvalD⟩ : ∃ φD : Delta0A 3, ∀ e w : ZFSet.{u},
      φD.Eval B0 ![ordListToTuple p0, e, w] ↔
        ∃ c ∈ w, ∃ x ∈ w, ∃ y ∈ w, ∃ u ∈ w, ∃ q ∈ w,
          e = pair c x ∧ θ.Eval B0 ![ordListToTuple p0, x, y, u] ∧ q = pair c e ∧ q ∉ y := by
    let innerD : Delta0A 8 :=
      (d0AEqPair.mapVars ![1, 3, 4]).and
        ((θ.mapVars ![0, 4, 5, 6]).and
          ((d0AEqPair.mapVars ![7, 3, 1]).and (Delta0A.mem 7 5).not))
    refine ⟨Delta0A.bdEx (2 : Fin 3) <| Delta0A.bdEx (2 : Fin 4) <| Delta0A.bdEx (2 : Fin 5) <|
      Delta0A.bdEx (2 : Fin 6) <| Delta0A.bdEx (2 : Fin 7) innerD, fun e w ↦ ?_⟩
    simp only [innerD, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.eval_not,
      Delta0A.eval_mem, Delta0A.mapVars_eval]
    refine exists_congr fun c ↦ and_congr (by rfl) (exists_congr fun x ↦ and_congr (by rfl)
      (exists_congr fun y ↦ and_congr (by rfl) (exists_congr fun u ↦ and_congr (by rfl)
      (exists_congr fun q ↦ and_congr (by rfl) ?_))))
    let env : Fin 8 → ZFSet.{u} :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![ordListToTuple p0, e, w] c) x) y) u) q
    have hV1 : env ∘ ![(1 : Fin 8), 3, 4] = ![e, c, x] := funext fun r ↦ by
      match r with | 0 | 1 | 2 => rfl
    have hV2 : env ∘ ![(0 : Fin 8), 4, 5, 6] = ![ordListToTuple p0, x, y, u] := funext fun r ↦ by
      match r with | 0 | 1 | 2 | 3 => rfl
    have hV3 : env ∘ ![(7 : Fin 8), 3, 1] = ![q, c, e] := funext fun r ↦ by
      match r with | 0 | 1 | 2 => rfl
    have hM7 : env (7 : Fin 8) = q := rfl
    have hM5 : env (5 : Fin 8) = y := rfl
    change d0AEqPair.Eval B0 (env ∘ ![1, 3, 4]) ∧
      θ.Eval B0 (env ∘ ![0, 4, 5, 6]) ∧ d0AEqPair.Eval B0 (env ∘ ![7, 3, 1]) ∧
      env (7 : Fin 8) ∉ env (5 : Fin 8) ↔ _
    rw [hV1, eval_d0A_eq_pair, hV2, hV3, eval_d0A_eq_pair, hM7, hM5]
  let c₀ : ZFSet.{u} := φD.toZFCode.{u}
  let e₀ : ZFSet.{u} := pair c₀ x₀
  let q₀ : ZFSet.{u} := pair c₀ e₀
  have hc₀τ : c₀ ∈ jensen τ₁ := φD.toZFCode_mem_jensen hτ₁
  have he₀τ : e₀ ∈ jensen τ₁ := hrcτ.pair_mem hc₀τ hx₀τ
  have hq₀τ : q₀ ∈ jensen τ₁ := hrcτ.pair_mem hc₀τ he₀τ
  have hDiag : q₀ ∈ masterCodeA β0 τ₁ B0 (ordListToTuple p0) ↔ q₀ ∉ s := by
    constructor
    · rintro ⟨_, φ', e', _, hEq, w, hwJ, hEv⟩
      obtain ⟨hCode, rfl⟩ := pair_inj.mp hEq
      have hφEq : φ' = φD := Delta0A.toZFCode_injective hCode.symm
      subst hφEq
      obtain ⟨c, _, x, _, y, hyw, u, huw, q, _, he, hθy, hq, hnotmem⟩ := (hEvalD e₀ w).mp hEv
      obtain ⟨rfl, rfl⟩ := pair_inj.mp he
      have hys : y = s := hθUniq y (htr.mem_trans hyw hwJ) ⟨u, htr.mem_trans huw hwJ, hθy⟩
      subst hys; subst hq
      exact hnotmem
    · intro hnotmem
      let w : ZFSet.{u} := insert c₀ (insert x₀ (insert s (insert u₀ {q₀})))
      have hwJ : w ∈ jensen β0 :=
        hrc.insert_mem (jensen_subset_of_le hτ₁le hc₀τ)
          (hrc.insert_mem (jensen_subset_of_le hτ₁le hx₀τ)
            (hrc.insert_mem hsJ (hrc.insert_mem hu₀J
              (hrc.singleton_mem (jensen_subset_of_le hτ₁le hq₀τ)))))
      refine ⟨hq₀τ, φD, e₀, he₀τ, rfl, w, hwJ, (hEvalD e₀ w).mpr
        ⟨c₀, by simp [w], x₀, by simp [w], s, by simp [w], u₀, by simp [w],
          q₀, by simp [w], rfl, hθ₀, rfl, hnotmem⟩⟩
  exact iff_not_self ((hsRep q₀ hq₀τ).symm.trans hDiag)

/-! ### 3. One-Step Upward Extension of Embeddings -/

/-- **One-Step Upward Extension Lemma for Amenable Reducts**:
Given an amenable `⟨jensen β, B⟩` admitting a reduct parameter, an amenable initial segment
`⟨jensen ρ', A'⟩` of its reduct (`0 < ρ' ≤ reductOrd β B`, `A' = reductPred β B ∩ jensen ρ'`),
and a $\Sigma_1$-elementary embedding `π : ⟨jensen τ₁, A0⟩ ≺_{Σ₁} ⟨jensen ρ', A'⟩`,
collapsing `StrictHullA β B (π '' jensen τ₁ ∪ reductParam β B)` yields a unique upward
extension `πS : ⟨jensen β0, B0⟩ ≺_{Σ₁} ⟨jensen β, B⟩` such that `reductOrd β0 B0 = τ₁`,
`reductPred β0 B0 = A0`, `mapOrdList πS (reductParam β0 B0) = reductParam β B`, and `πS`
agrees with `π` on `jensen τ₁`. -/
theorem exists_upward_extension_reduct {β ρ' τ₁ : Ordinal.{u}} {B A' A0 : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}}
    (hβ : 0 < β) (hB : IsAmenable β B) (hHasP : ∃ p, IsReductParam β B p)
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ reductOrd β B)
    (hA'eq : A' = reductPred β B ∩ {z | z ∈ jensen ρ'}) (hA'am : IsAmenable ρ' A')
    (hτ₁ : 0 < τ₁) (hA0sub : ∀ x ∈ A0, x ∈ jensen τ₁)
    (hπ : IsSigma1EmbA τ₁ A0 ρ' A' π) :
    ∃ (β0 : Ordinal.{u}) (B0 : Set ZFSet.{u}) (πS : ZFSet.{u} → ZFSet.{u})
      (p0 : List Ordinal.{u}),
      0 < β0 ∧ β0 ≤ β ∧ IsAmenable β0 B0 ∧ IsSigma1EmbA β0 B0 β B πS ∧
      (∀ x ∈ jensen τ₁, x ∈ jensen β0 ∧ πS x = π x) ∧
      reductOrd β0 B0 = τ₁ ∧ IsReductParam β0 B0 p0 ∧ reductParam β0 B0 = p0 ∧
      mapOrdList πS p0 = reductParam β B ∧ reductPred β0 B0 = A0 ∧
      ∀ y : ZFSet.{u}, (∃ x ∈ jensen β0, πS x = y) ↔
        y ∈ StrictHullA β B
          (π '' {z | z ∈ jensen τ₁} ∪ {z | ∃ o ∈ reductParam β B, z = o.toZFSet}) := by
  classical
  let p₁ : List Ordinal.{u} := reductParam β B
  have hp₁ : IsReductParam β B p₁ := reductParam_spec hHasP
  have hp₁_pw : p₁.Pairwise (· > ·) := hp₁.1
  have hp₁_lt : ∀ o ∈ p₁, o < Ordinal.omega0 * β := hp₁.2.1
  let P₁ : Set ZFSet.{u} := {z | ∃ o ∈ p₁, z = o.toZFSet}
  let p1Vec : Fin p₁.length → ZFSet.{u} := fun j ↦ (p₁.get j).toZFSet
  let X : Set ZFSet.{u} := StrictHullA β B (π '' {z | z ∈ jensen τ₁} ∪ P₁)
  have hrcτ := isRudClosedSet_jensen_of_pos hτ₁
  have hrcρ' := isRudClosedSet_jensen_of_pos hρ'pos
  have hrcβ := isRudClosedSet_jensen_of_pos hβ
  have htrβ := isTransitive_jensen β
  have htrτ := isTransitive_jensen τ₁
  have htrρ' := isTransitive_jensen ρ'
  -- Step A: `X ∩ jensen ρ' ⊆ π '' jensen τ₁`.
  have hXinter : ∀ y ∈ X, y ∈ jensen ρ' → ∃ y0 ∈ jensen τ₁, π y0 = y := by
    intro y hyX hyρ'
    obtain ⟨hyβ, m, φ, ws, hws, u, huβ, hev⟩ := hyX
    let as : Fin m → ZFSet.{u} := fun i ↦
      if h : ws i ∈ π '' {z | z ∈ jensen τ₁} then Classical.choose h else ∅
    have hasτ : ∀ i, as i ∈ jensen τ₁ := fun i ↦ by
      by_cases h : ws i ∈ π '' {z | z ∈ jensen τ₁}
      · simp only [as, ↓reduceDIte, h]
        exact (Classical.choose_spec h).1
      · simp only [as, ↓reduceDIte, h]
        exact hrcτ.empty_mem
    have hChoice : ∀ i : Fin m, ∃ idx : Fin (p₁.length + m),
        Fin.append p1Vec (π ∘ as) idx = ws i := fun i ↦ by
      rcases (hws i).1 with hImg | ⟨o, hop, hEq⟩
      · refine ⟨Fin.natAdd p₁.length i, ?_⟩
        simp only [Fin.append_right, Function.comp_apply, as, ↓reduceDIte, hImg]
        exact (Classical.choose_spec hImg).2
      · obtain ⟨j, rfl⟩ := List.get_of_mem hop
        refine ⟨Fin.castAdd m j, ?_⟩
        simp [Fin.append_left, p1Vec, hEq]
    choose f hf using hChoice
    let fExt : Fin (m + 2) → Fin (p₁.length + m + 2) :=
      Fin.snoc (Fin.snoc (fun i : Fin m ↦ Fin.castAdd 2 (f i)) (Fin.natAdd (p₁.length + m) 0))
        (Fin.natAdd (p₁.length + m) 1)
    let ψU : Delta0A (m + 2) := unifDelta0A.{u} φ
    obtain ⟨θ, hθ⟩ := exists_delta0A_pack_two_vecs (n := p₁.length) (m := m) (k := 2)
      (ψU.mapVars fExt)
    let a : ZFSet.{u} := vecToTuple as
    have haτ : a ∈ jensen τ₁ := vecToTuple_mem_jensen hτ₁ as hasτ
    have hπa : π a = vecToTuple (π ∘ as) := hπ.map_vecToTuple hτ₁ as hasτ
    have hθIff : ∀ y' u' : ZFSet.{u},
        θ.Eval B ![ordListToTuple p₁, π a, y', u'] ↔
          ψU.Eval B (Fin.snoc (Fin.snoc ws y') u') := by
      intro y' u'
      have hC : Fin.cons (vecToTuple p1Vec) (Fin.cons (vecToTuple (π ∘ as)) ![y', u']) =
          ![ordListToTuple p₁, π a, y', u'] := funext fun r ↦ by
        match r with
        | 0 => exact vecToTuple_get_eq_ordListToTuple p₁
        | 1 => exact hπa.symm
        | 2 => rfl
        | 3 => rfl
      rw [← hC, hθ B p1Vec (π ∘ as) ![y', u'], Delta0A.mapVars_eval]
      refine iff_of_eq (congrArg (ψU.Eval B) (funext fun r ↦ ?_))
      cases r using Fin.lastCases with
      | last => simp [fExt, Fin.append_right]
      | cast r1 =>
        cases r1 using Fin.lastCases with
        | last => simp [fExt, Fin.append_right]
        | cast j => simp [fExt, Fin.append_left, hf j]
    -- Wrap `θ` into `θ₁ : Delta0A 3` (`0 = p1Tup, 1 = e, 2 = w`) so it lives in `reductPred β B`:
    obtain ⟨θ₁, hθ₁Eval⟩ : ∃ θ₁ : Delta0A 3, ∀ e w : ZFSet.{u},
        θ₁.Eval B ![ordListToTuple p₁, e, w] ↔
          ∃ a' ∈ w, ∃ y' ∈ w, ∃ u' ∈ w, e = pair a' y' ∧
            θ.Eval B ![ordListToTuple p₁, a', y', u'] := by
      let inner1 : Delta0A 6 :=
        (d0AEqPair.mapVars ![1, 3, 4]).and (θ.mapVars ![0, 3, 4, 5])
      refine ⟨Delta0A.bdEx (2 : Fin 3) <| Delta0A.bdEx (2 : Fin 4) <|
        Delta0A.bdEx (2 : Fin 5) inner1, fun e w ↦ ?_⟩
      simp only [inner1, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
      refine exists_congr fun a' ↦ and_congr (by rfl) (exists_congr fun y' ↦ and_congr (by rfl)
        (exists_congr fun u' ↦ and_congr (by rfl) ?_))
      let env : Fin 6 → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc ![ordListToTuple p₁, e, w] a') y') u'
      have hV1 : env ∘ ![(1 : Fin 6), 3, 4] = ![e, a', y'] := funext fun r ↦ by
        match r with | 0 | 1 | 2 => rfl
      have hV2 : env ∘ ![(0 : Fin 6), 3, 4, 5] = ![ordListToTuple p₁, a', y', u'] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
      change d0AEqPair.Eval B (env ∘ ![1, 3, 4]) ∧ θ.Eval B (env ∘ ![0, 3, 4, 5]) ↔ _
      rw [hV1, eval_d0A_eq_pair, hV2]
    let c₁ : ZFSet.{u} := θ₁.toZFCode.{u}
    have hc₁τ : c₁ ∈ jensen τ₁ := θ₁.toZFCode_mem_jensen hτ₁
    have hc₁ρ' : c₁ ∈ jensen ρ' := θ₁.toZFCode_mem_jensen hρ'pos
    have hπaρ' : π a ∈ jensen ρ' := hπ.1 a haτ
    -- Express `∃ y' ∈ jensen ρ', pair c₁ (pair (π a) y') ∈ A'` as `Σ_1(A')`:
    let innerS : Delta0A 6 :=
      (d0AEqPair.mapVars ![4, 1, 3]).and
        ((d0AEqPair.mapVars ![5, 0, 4]).and (Delta0A.pred 5))
    let σ : Delta0A 3 :=
      Delta0A.bdEx (2 : Fin 3) <| Delta0A.bdEx (2 : Fin 4) <| Delta0A.bdEx (2 : Fin 5) innerS
    have hσEval : ∀ (C : Set ZFSet.{u}) (c pa w : ZFSet.{u}),
        σ.Eval C ![c, pa, w] ↔
          ∃ y' ∈ w, ∃ ay ∈ w, ∃ q ∈ w, ay = pair pa y' ∧ q = pair c ay ∧ q ∈ C := by
      intro C c pa w
      simp only [σ, innerS, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.eval_pred,
        Delta0A.mapVars_eval]
      refine exists_congr fun y' ↦ and_congr (by rfl) (exists_congr fun ay ↦ and_congr (by rfl)
        (exists_congr fun q ↦ and_congr (by rfl) ?_))
      let env : Fin 6 → ZFSet.{u} := Fin.snoc (Fin.snoc (Fin.snoc ![c, pa, w] y') ay) q
      have hV1 : env ∘ ![(4 : Fin 6), 1, 3] = ![ay, pa, y'] := funext fun r ↦ by
        match r with | 0 | 1 | 2 => rfl
      have hV2 : env ∘ ![(5 : Fin 6), 0, 4] = ![q, c, ay] := funext fun r ↦ by
        match r with | 0 | 1 | 2 => rfl
      have hM5 : env (5 : Fin 6) = q := rfl
      change d0AEqPair.Eval C (env ∘ ![4, 1, 3]) ∧
        d0AEqPair.Eval C (env ∘ ![5, 0, 4]) ∧ env (5 : Fin 6) ∈ C ↔ _
      rw [hV1, eval_d0A_eq_pair, hV2, eval_d0A_eq_pair, hM5]
    -- Show `pair c₁ (pair (π a) y) ∈ A'`, pull back via `hπ.2`, push forward, use uniqueness:
    have hqA' : pair c₁ (pair (π a) y) ∈ A' := by
      have hqρ' : pair c₁ (pair (π a) y) ∈ jensen ρ' :=
        hrcρ'.pair_mem hc₁ρ' (hrcρ'.pair_mem hπaρ' hyρ')
      rw [hA'eq, Set.mem_inter_iff, reductPred_def]
      refine ⟨⟨jensen_subset_of_le hρ'le hqρ', θ₁, pair (π a) y,
        jensen_subset_of_le hρ'le (hrcρ'.pair_mem hπaρ' hyρ'), rfl, ?_⟩, hqρ'⟩
      let w : ZFSet.{u} := insert (π a) (insert y {u})
      have hwβ : w ∈ jensen β :=
        hrcβ.insert_mem (jensen_subset_of_le (le_trans hρ'le (reductOrd_le hβ)) hπaρ')
          (hrcβ.insert_mem hyβ (hrcβ.singleton_mem huβ))
      exact ⟨w, hwβ, (hθ₁Eval _ w).mpr ⟨π a, by simp [w], y, by simp [w], u, by simp [w],
        rfl, (hθIff y u).mpr hev⟩⟩
    have hExR : ∃ w ∈ jensen ρ', σ.Eval A' (Fin.snoc (π ∘ ![c₁, a]) w) := by
      let w : ZFSet.{u} := insert y (insert (pair (π a) y) {pair c₁ (pair (π a) y)})
      have hwρ' : w ∈ jensen ρ' :=
        hrcρ'.insert_mem hyρ' (hrcρ'.insert_mem (hrcρ'.pair_mem hπaρ' hyρ')
          (hrcρ'.singleton_mem (hrcρ'.pair_mem hc₁ρ' (hrcρ'.pair_mem hπaρ' hyρ'))))
      refine ⟨w, hwρ', ?_⟩
      have hVec : Fin.snoc (π ∘ ![c₁, a]) w = ![c₁, π a, w] := funext fun r ↦ by
        match r with
        | 0 => exact hπ.map_toZFCode hτ₁ θ₁
        | 1 => rfl
        | 2 => rfl
      rw [hVec, hσEval]
      exact ⟨y, by simp [w], pair (π a) y, by simp [w], pair c₁ (pair (π a) y), by simp [w],
        rfl, rfl, hqA'⟩
    obtain ⟨w0, hw0τ, hσ0⟩ :=
      (hπ.2 2 σ ![c₁, a] (fun i ↦ by match i with | 0 => exact hc₁τ | 1 => exact haτ)).mpr hExR
    have hVec0 : Fin.snoc ![c₁, a] w0 = ![c₁, a, w0] := funext fun r ↦ by
      match r with | 0 | 1 | 2 => rfl
    rw [hVec0, hσEval] at hσ0
    obtain ⟨y0, hy0w, _, _, _, _, rfl, rfl, hqA0⟩ := hσ0
    have hy0τ : y0 ∈ jensen τ₁ := htrτ.mem_trans hy0w hw0τ
    have hqA'0 : pair c₁ (pair (π a) (π y0)) ∈ A' := by
      have h1 := (hπ.pred_iff hτ₁ (hrcτ.pair_mem hc₁τ (hrcτ.pair_mem haτ hy0τ))).mp hqA0
      rw [hπ.map_pair hτ₁ hc₁τ (hrcτ.pair_mem haτ hy0τ), hπ.map_toZFCode hτ₁ θ₁,
        hπ.map_pair hτ₁ haτ hy0τ] at h1
      exact h1
    rw [hA'eq, Set.mem_inter_iff, reductPred_def] at hqA'0
    obtain ⟨_, θ₁', e', _, hPairEq, w', hw'β, hEv'⟩ := hqA'0.1
    obtain ⟨hCode, rfl⟩ := pair_inj.mp hPairEq
    have hθ₁Eq : θ₁' = θ₁ := Delta0A.toZFCode_injective hCode.symm
    subst hθ₁Eq
    obtain ⟨a', _, y', _, u', hu'w, hPair2, hθEv'⟩ := (hθ₁Eval _ w').mp hEv'
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hPair2
    have hUnif0 : (unifDelta0A.{u} φ).Eval B (Fin.snoc (Fin.snoc ws (π y0)) u') :=
      (hθIff (π y0) u').mp hθEv'
    exact ⟨y0, hy0τ, unifDelta0A_unique φ (htrβ.mem_trans hu'w hw'β) huβ hUnif0 hev⟩
  -- Step B: Mostowski collapse of `X`.
  obtain ⟨β0, B0, πS, hβ0pos, hβ0le, hB0sub, hπS, hRan, _, hB0amFun⟩ :=
    exists_jensen_collapse_of_isSigma1SubA hβ (strictHullA_tarskiVaught hβ)
  have hB0am : IsAmenable β0 B0 := hB0amFun hB
  have htrβ0 := isTransitive_jensen β0
  -- Step C: `∈`-induction showing `∀ x ∈ jensen τ₁, x ∈ jensen β0 ∧ πS x = π x`.
  have hAgree : ∀ x : ZFSet.{u}, x ∈ jensen τ₁ → x ∈ jensen β0 ∧ πS x = π x := by
    intro x
    induction x using ZFSet.inductionOn with
    | h x ih =>
      intro hxτ
      have hπxX : π x ∈ X := subset_strictHullA hβ (Or.inl ⟨x, hxτ, rfl⟩)
        (jensen_subset_of_le (le_trans hρ'le (reductOrd_le hβ)) (hπ.1 x hxτ))
      obtain ⟨x', hx'β0, hπSx'⟩ := (hRan (π x)).mpr hπxX
      have hxEq : x' = x := by
        ext t
        constructor
        · intro htx'
          have htβ0 : t ∈ jensen β0 := htrβ0.mem_trans htx' hx'β0
          have hπStMem : πS t ∈ π x := by
            rw [← hπSx']
            exact (hπS.mem_iff hβ0pos htβ0 hx'β0).mp htx'
          have hπStρ' : πS t ∈ jensen ρ' := htrρ'.mem_trans hπStMem (hπ.1 x hxτ)
          have hπStX : πS t ∈ X := (hRan (πS t)).mp ⟨t, htβ0, rfl⟩
          obtain ⟨t0, ht0τ, hπt0⟩ := hXinter (πS t) hπStX hπStρ'
          have ht0x : t0 ∈ x := (hπ.mem_iff hτ₁ ht0τ hxτ).mpr (hπt0.symm ▸ hπStMem)
          obtain ⟨ht0β0, hπSt0⟩ := ih t0 ht0x ht0τ
          have htt0 : t = t0 := hπS.inj hβ0pos htβ0 ht0β0 (hπSt0.trans hπt0).symm
          exact htt0 ▸ ht0x
        · intro htx
          have htτ : t ∈ jensen τ₁ := htrτ.mem_trans htx hxτ
          obtain ⟨htβ0, hπSt⟩ := ih t htx htτ
          have hmem : πS t ∈ πS x' := by
            rw [hπSt, hπSx']
            exact (hπ.mem_iff hτ₁ htτ hxτ).mp htx
          exact (hπS.mem_iff hβ0pos htβ0 hx'β0).mpr hmem
      subst hxEq
      exact ⟨hx'β0, hπSx'⟩
  have hτ₁leβ0 : τ₁ ≤ β0 := by
    by_contra hlt
    have hβ0lt : β0 < τ₁ := lt_of_not_ge hlt
    exact mem_irrefl (jensen β0) (hAgree (jensen β0) (jensen_mem_of_lt hβ0lt)).1
  -- Step D: Pull back `p₁` to `p0`, establish `StrictHullA` and `A0 = masterCodeA`.
  obtain ⟨p0, hp0_pw, hp0_lt, hp0_map⟩ := hπS.exists_pullback_ordList hβ0pos hp₁_pw fun o ho ↦
    (hRan o.toZFSet).mpr (subset_strictHullA hβ (Or.inr ⟨o, ho, rfl⟩)
      (toZFSet_mem_jensen_iff.mpr (hp₁_lt o ho)))
  let P₀ : Set ZFSet.{u} := {z | ∃ o ∈ p0, z = o.toZFSet}
  have hImgEq : πS '' ({z | z ∈ jensen τ₁} ∪ P₀) = π '' {z | z ∈ jensen τ₁} ∪ P₁ := by
    rw [Set.image_union, ← hπS.mapOrdList_set hβ0pos hp0_lt, hp0_map]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxτ, rfl⟩
      exact ⟨x, hxτ, (hAgree x hxτ).2.symm⟩
    · rintro ⟨x, hxτ, rfl⟩
      exact ⟨x, hxτ, (hAgree x hxτ).2⟩
  have hHull0 : ∀ y ∈ jensen β0, y ∈ StrictHullA β0 B0 ({z | z ∈ jensen τ₁} ∪ P₀) := by
    intro y hyβ0
    have hπSyX : πS y ∈ StrictHullA β B (πS '' ({z | z ∈ jensen τ₁} ∪ P₀)) :=
      hImgEq.symm ▸ (hRan (πS y)).mp ⟨y, hyβ0, rfl⟩
    refine strictHullA_reflect hπS ?_ hyβ0 hπSyX
    rintro z (hzτ | ⟨o, hop, rfl⟩)
    · exact (hAgree z hzτ).1
    · exact toZFSet_mem_jensen_iff.mpr (hp0_lt o hop)
  have hπSTup : πS (ordListToTuple p0) = ordListToTuple p₁ := by
    rw [hπS.mapOrdList_ordListToTuple hβ0pos hp0_lt, hp0_map]
  have hA0eq : A0 = masterCodeA β0 τ₁ B0 (ordListToTuple p0) := by
    ext w
    by_cases hwτ : w ∈ jensen τ₁
    · have hπSw : πS w = π w := (hAgree w hwτ).2
      have hπwρ' : π w ∈ jensen ρ' := hπ.1 w hwτ
      have h1 : w ∈ A0 ↔ π w ∈ A' := hπ.pred_iff hτ₁ hwτ
      rw [h1, hA'eq, Set.mem_inter_iff, reductPred_def]
      simp only [Set.mem_ofPred_eq, hπwρ', and_true]
      constructor
      · rintro ⟨_, φ, x', _, hEq, v, hvβ, hEv⟩
        -- Pull `x'` back to `jensen τ₁` using `π w = pair (π φ.toZFCode) x'`:
        have hExX : ∃ x0 ∈ jensen ρ',
            d0AEqPair.Eval A' (Fin.snoc (π ∘ ![w, φ.toZFCode.{u}]) x0) := by
          have hx'ρ' : x' ∈ jensen ρ' := htrρ'.mem_trans
            (mem_insert_of_mem _ (mem_singleton.mpr rfl))
            (htrρ'.mem_trans (mem_insert_of_mem _ (mem_singleton.mpr rfl)) (hEq ▸ hπwρ'))
          refine ⟨x', hx'ρ', ?_⟩
          have hV : Fin.snoc (π ∘ ![w, φ.toZFCode.{u}]) x' = ![π w, φ.toZFCode.{u}, x'] :=
            funext fun r ↦ by
              match r with
              | 0 => rfl
              | 1 => exact hπ.map_toZFCode hτ₁ φ
              | 2 => rfl
          rw [hV, eval_d0A_eq_pair]
          exact hEq
        obtain ⟨x, hxτ, hPair0⟩ := (hπ.2 2 d0AEqPair ![w, φ.toZFCode.{u}]
          (fun i ↦ by match i with
            | 0 => exact hwτ
            | 1 => exact φ.toZFCode_mem_jensen hτ₁)).mpr hExX
        have hV0 : Fin.snoc ![w, φ.toZFCode.{u}] x = ![w, φ.toZFCode.{u}, x] := funext fun r ↦ by
          match r with | 0 | 1 | 2 => rfl
        rw [hV0, eval_d0A_eq_pair] at hPair0
        have hxEq : π x = x' := by
          have hmap := hπ.map_pair hτ₁ (φ.toZFCode_mem_jensen hτ₁) hxτ
          rw [← hPair0, hπ.map_toZFCode hτ₁ φ] at hmap
          exact (pair_inj.mp (hmap.symm.trans hEq)).2
        have hπSx : πS x = x' := (hAgree x hxτ).2.trans hxEq
        have hExV : ∃ v ∈ jensen β, φ.Eval B (Fin.snoc (πS ∘ ![ordListToTuple p0, x]) v) := by
          refine ⟨v, hvβ, ?_⟩
          have hV : Fin.snoc (πS ∘ ![ordListToTuple p0, x]) v = ![ordListToTuple p₁, x', v] :=
            funext fun r ↦ by
              match r with | 0 => exact hπSTup | 1 => exact hπSx | 2 => rfl
          rwa [hV]
        obtain ⟨v0, hv0β0, hEv0⟩ := (hπS.2 2 φ ![ordListToTuple p0, x] (fun i ↦ by
          match i with
          | 0 => exact ordListToTuple_mem_jensen hβ0pos hp0_lt
          | 1 => exact (hAgree x hxτ).1)).mpr hExV
        have hV1 : Fin.snoc ![ordListToTuple p0, x] v0 = ![ordListToTuple p0, x, v0] :=
          funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
        rw [hV1] at hEv0
        exact ⟨hwτ, φ, x, hxτ, hPair0, v0, hv0β0, hEv0⟩
      · rintro ⟨_, φ, x, hxτ, hPair0, v0, hv0β0, hEv0⟩
        have hV1 : Fin.snoc ![ordListToTuple p0, x] v0 = ![ordListToTuple p0, x, v0] :=
          funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
        obtain ⟨v, hvβ, hEv⟩ := (hπS.2 2 φ ![ordListToTuple p0, x] (fun i ↦ by
          match i with
          | 0 => exact ordListToTuple_mem_jensen hβ0pos hp0_lt
          | 1 => exact (hAgree x hxτ).1)).mp ⟨v0, hv0β0, hV1.symm ▸ hEv0⟩
        have hV2 : Fin.snoc (πS ∘ ![ordListToTuple p0, x]) v = ![ordListToTuple p₁, π x, v] :=
          funext fun r ↦ by
            match r with | 0 => exact hπSTup | 1 => exact (hAgree x hxτ).2 | 2 => rfl
        rw [hV2] at hEv
        have hπwEq : π w = pair φ.toZFCode.{u} (π x) := by
          rw [hPair0, hπ.map_pair hτ₁ (φ.toZFCode_mem_jensen hτ₁) hxτ, hπ.map_toZFCode hτ₁ φ]
        exact ⟨jensen_subset_of_le hρ'le hπwρ', φ, π x, jensen_subset_of_le hρ'le (hπ.1 x hxτ),
          hπwEq, v, hvβ, hEv⟩
    · exact ⟨fun h ↦ (hwτ (hA0sub w h)).elim, fun h ↦ (hwτ h.1).elim⟩
  -- Step E: `reductOrd β0 B0 = τ₁`.
  have hA0am : IsAmenable τ₁ A0 := isAmenable_of_sigma1EmbA hA0sub hA'am hπ
  have hρ0eq : reductOrd β0 B0 = τ₁ :=
    le_antisymm (reductOrd_le_of_strictHullA hβ0pos hB0am hτ₁ hτ₁leβ0 hp0_lt hHull0)
      (le_reductOrd_of_hull_amenable hβ0pos hτ₁ hτ₁leβ0 hHull0 (hA0eq ▸ hA0am))
  -- Step F: `IsReductParam β0 B0 p0`, `reductParam β0 B0 = p0`, and `reductPred β0 B0 = A0`.
  have hp0Red : IsReductParam β0 B0 p0 := ⟨hp0_pw, hp0_lt, hρ0eq.symm ▸ hHull0⟩
  have hParamEq : reductParam β0 B0 = p0 := by
    let q0 := reductParam β0 B0
    have hq0Red : IsReductParam β0 B0 q0 := reductParam_spec ⟨p0, hp0Red⟩
    have hNotLex : ¬ List.Lex (· < ·) p0 q0 := reductParam_min ⟨p0, hp0Red⟩ hp0Red
    rcases list_lex_trichotomy q0 p0 with hqLex | hqEq | hpLex
    · -- Push `q0` forward along `πS` to contradict minimality of `p₁ = reductParam β B`!
      let q₁ := mapOrdList πS q0
      have hq₁_pw : q₁.Pairwise (· > ·) := hπS.mapOrdList_pairwise hβ0pos hq0Red.2.1 hq0Red.1
      have hq₁_lt : ∀ o ∈ q₁, o < Ordinal.omega0 * β := hπS.mapOrdList_lt hβ0pos hq0Red.2.1
      have hq₁_lex : List.Lex (· < ·) q₁ p₁ :=
        hp0_map ▸ hπS.mapOrdList_lex hβ0pos hq0Red.2.1 hp0_lt hqLex
      let Q₀ : Set ZFSet.{u} := {z | ∃ o ∈ q0, z = o.toZFSet}
      let Q₁ : Set ZFSet.{u} := {z | ∃ o ∈ q₁, z = o.toZFSet}
      have hq₁Red : IsReductParam β B q₁ := by
        refine ⟨hq₁_pw, hq₁_lt, fun y hyβ ↦ ?_⟩
        have hGenSub : ({z | z ∈ jensen (reductOrd β B)} ∪ P₁) ⊆
            StrictHullA β B ({z | z ∈ jensen (reductOrd β B)} ∪ Q₁) := by
          rintro z (hzρ | ⟨o, hop₁, rfl⟩)
          · exact subset_strictHullA hβ (Or.inl hzρ) (jensen_subset_of_le (reductOrd_le hβ) hzρ)
          · rw [← hp0_map] at hop₁
            obtain ⟨a, hap0, rfl⟩ := List.mem_map.mp hop₁
            have haβ0 : a.toZFSet ∈ jensen β0 := toZFSet_mem_jensen_iff.mpr (hp0_lt a hap0)
            have haH0 : a.toZFSet ∈ StrictHullA β0 B0 ({z | z ∈ jensen τ₁} ∪ Q₀) :=
              hρ0eq ▸ hq0Red.2.2 a.toZFSet haβ0
            have hPush := strictHullA_pushforward hπS ⟨a.toZFSet, haH0, rfl⟩
            rw [(hπS.map_rank_toZFSet hβ0pos (hp0_lt a hap0)).2]
            refine strictHullA_mono ?_ hPush
            rintro _ ⟨w, hwτ | ⟨b, hbq0, rfl⟩, rfl⟩
            · exact Or.inl (jensen_subset_of_le hρ'le ((hAgree w hwτ).2 ▸ hπ.1 w hwτ))
            · exact Or.inr ⟨(πS b.toZFSet).rank, List.mem_map.mpr ⟨b, hbq0, rfl⟩,
                (hπS.map_rank_toZFSet hβ0pos (hq0Red.2.1 b hbq0)).2.symm⟩
        have hyP₁ : y ∈ StrictHullA β B ({z | z ∈ jensen (reductOrd β B)} ∪ P₁) := hp₁.2.2 y hyβ
        exact (strictHullA_idem hβ).subset (strictHullA_mono hGenSub hyP₁)
      exact (reductParam_min hHasP hq₁Red hq₁_lex).elim
    · exact hqEq
    · exact (hNotLex hpLex).elim
  have hPredEq : reductPred β0 B0 = A0 := by
    rw [reductPred_def, hρ0eq, hParamEq, hA0eq]
  exact ⟨β0, B0, πS, p0, hβ0pos, hβ0le, hB0am, hπS, hAgree, hρ0eq, hp0Red, hParamEq,
    hp0_map, hPredEq, hRan⟩

/-! ### 4. Iterated Reduct Tower, FO-Definability, and Full $\Sigma_1$-Soundness -/

/-- The iterated fine-structural reduct tower of `jensen β`:
`(ρ_0, A_0) = (β, ∅)` and `(ρ_{k+1}, A_{k+1}) = (reductOrd ρ_k A_k, reductPred ρ_k A_k)`. -/
noncomputable def reductTower (β : Ordinal.{u}) : ℕ → Ordinal.{u} × Set ZFSet.{u}
  | 0 => (β, ∅)
  | k + 1 =>
    let cur := reductTower β k
    (reductOrd cur.1 cur.2, reductPred cur.1 cur.2)

@[simp] theorem reductTower_zero (β : Ordinal.{u}) : reductTower β 0 = (β, ∅) := rfl

@[simp] theorem reductTower_succ (β : Ordinal.{u}) (k : ℕ) :
    reductTower β (k + 1) =
      (reductOrd (reductTower β k).1 (reductTower β k).2,
        reductPred (reductTower β k).1 (reductTower β k).2) := rfl

theorem reductTower_pos {β : Ordinal.{u}} (hβ : 0 < β) :
    ∀ k : ℕ, 0 < (reductTower β k).1
  | 0 => hβ
  | k + 1 => reductOrd_pos (reductTower_pos hβ k)

theorem reductTower_le_succ {β : Ordinal.{u}} (hβ : 0 < β) (k : ℕ) :
    (reductTower β (k + 1)).1 ≤ (reductTower β k).1 :=
  reductOrd_le (reductTower_pos hβ k)

theorem reductTower_le {β : Ordinal.{u}} (hβ : 0 < β) {j k : ℕ} (hjk : j ≤ k) :
    (reductTower β k).1 ≤ (reductTower β j).1 := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact le_trans (reductTower_le_succ hβ k) (ih (Nat.lt_succ_iff.mp hlt))

theorem reductTower_amenable {β : Ordinal.{u}} (hβ : 0 < β) :
    ∀ k : ℕ, IsAmenable (reductTower β k).1 (reductTower β k).2
  | 0 => ⟨fun _ h ↦ h.elim, fun u _ ↦ by
      dsimp only [reductTower_zero]
      have hE : u.sep (· ∈ (∅ : Set ZFSet.{u})) = ∅ := by ext x; simp
      rw [hE]; exact (isRudClosedSet_jensen_of_pos hβ).empty_mem⟩
  | k + 1 => isAmenable_reduct (reductTower_pos hβ k) (reductTower_amenable hβ k)

/-- Translating any `Delta0A k` formula evaluated with a first-order definable predicate `B`
over a transitive set `M = jensen τ₀` into a first-order `BoundedFormula` over `(M, ∈)`. -/
theorem exists_fo_of_delta0A_pred {τ₀ : Ordinal.{u}} {B : Set ZFSet.{u}} {r : ℕ}
    (cs : Fin r → ↥(jensen τ₀ : Set ZFSet.{u}))
    (φPred : Language.set.BoundedFormula Empty (r + 1))
    (hPred : ∀ a : ↥(jensen τ₀ : Set ZFSet.{u}),
      a.val ∈ B ↔ φPred.Realize Empty.elim (Fin.snoc cs a)) :
    ∀ {k : ℕ} (ψ : Delta0A k),
      ∃ ψFO : Language.set.BoundedFormula Empty (r + k),
        ∀ xs : Fin k → ↥(jensen τ₀ : Set ZFSet.{u}),
          ψ.Eval B (Subtype.val ∘ xs) ↔ ψFO.Realize Empty.elim (Fin.append cs xs) := by
  have htr := isTransitive_jensen τ₀
  intro k ψ
  induction ψ with
  | @falsum k =>
    refine ⟨⊥, fun _ ↦ by simp⟩
  | @eq k i j =>
    refine ⟨(Term.var (Sum.inr (Fin.natAdd r i))).bdEqual
      (Term.var (Sum.inr (Fin.natAdd r j))), fun xs ↦ ?_⟩
    simp only [Delta0A.eval_eq, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      Fin.append_right, Function.comp_apply, Subtype.ext_iff]
  | @mem k i j =>
    refine ⟨(Term.var (Sum.inr (Fin.natAdd r i))).bdMem
      (Term.var (Sum.inr (Fin.natAdd r j))), fun xs ↦ ?_⟩
    simp [Term.realize_bdMem]
  | @pred k i =>
    let f : Fin (r + 1) → Fin (r + k) :=
      Fin.snoc (Fin.castAdd k) (Fin.natAdd r i)
    refine ⟨mapVars f φPred, fun xs ↦ ?_⟩
    rw [mapVars_realize, Delta0A.eval_pred, Function.comp_apply, hPred (xs i)]
    refine iff_of_eq (congrArg (φPred.Realize Empty.elim) (funext fun idx ↦ ?_))
    cases idx using Fin.lastCases with
    | last => simp [f, Fin.append_right]
    | cast j => simp [f, Fin.append_left]
  | @imp k ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨φ₁, hφ₁⟩ := ih₁
    obtain ⟨φ₂, hφ₂⟩ := ih₂
    refine ⟨φ₁.imp φ₂, fun xs ↦ ?_⟩
    simp only [Delta0A.eval_imp, BoundedFormula.realize_imp, hφ₁ xs, hφ₂ xs]
  | @bdAll k b ψ ih =>
    obtain ⟨φ₁, hφ₁⟩ := ih
    let φ₁' : Language.set.BoundedFormula Empty ((r + k) + 1) :=
      mapVars (Fin.cast (Nat.add_assoc r k 1).symm) φ₁
    let res : Language.set.BoundedFormula Empty (r + k) :=
      ∀' (((Term.var (Sum.inr (Fin.last (r + k)))).bdMem
        (Term.var (Sum.inr (Fin.castSucc (Fin.natAdd r b))))).imp φ₁')
    refine ⟨res, fun xs ↦ ?_⟩
    have hComp : ∀ y : ↥(jensen τ₀ : Set ZFSet.{u}),
        Fin.snoc (Fin.append cs xs) y ∘ Fin.cast (Nat.add_assoc r k 1).symm =
          Fin.append cs (Fin.snoc xs y) := fun y ↦ funext fun idx ↦ by
      rw [Function.comp_apply]
      cases idx using Fin.addCases with
      | left j =>
        have h1 : Fin.cast (Nat.add_assoc r k 1).symm (Fin.castAdd (k + 1) j) =
            (Fin.castAdd k j).castSucc := Fin.ext rfl
        rw [h1, Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
      | right j =>
        cases j using Fin.lastCases with
        | last =>
          have h1 : Fin.cast (Nat.add_assoc r k 1).symm (Fin.natAdd r (Fin.last k)) =
              Fin.last (r + k) := Fin.ext (by simp)
          rw [h1, Fin.snoc_last, Fin.append_right, Fin.snoc_last]
        | cast j' =>
          have h1 : Fin.cast (Nat.add_assoc r k 1).symm (Fin.natAdd r j'.castSucc) =
              (Fin.natAdd r j').castSucc := Fin.ext (by simp)
          rw [h1, Fin.snoc_castSucc, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
    have hVal : ∀ y : ↥(jensen τ₀ : Set ZFSet.{u}),
        Subtype.val ∘ Fin.snoc xs y = Fin.snoc (Subtype.val ∘ xs) y.val :=
            fun y ↦ funext fun idx ↦ by
      cases idx using Fin.lastCases <;> simp
    simp only [res, φ₁', Delta0A.eval_bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Term.realize_bdMem, Term.realize_var, Sum.elim_inr, mapVars_realize, hComp,
      Fin.snoc_last, Fin.snoc_castSucc, Fin.append_right, Function.comp_apply]
    constructor
    · intro h y hyMem
      exact (hφ₁ (Fin.snoc xs y)).mp (hVal y ▸ h y.val hyMem)
    · intro h y hyMem
      have hyJ : y ∈ jensen τ₀ := htr.mem_trans hyMem (xs b).property
      exact hVal ⟨y, hyJ⟩ ▸ (hφ₁ (Fin.snoc xs ⟨y, hyJ⟩)).mpr (h ⟨y, hyJ⟩ hyMem)

/-- Every predicate `(reductTower τ₀ j).2` is first-order definable over `(jensen τ₀, ∈)`. -/
theorem exists_fo_formula_reductTower {τ₀ : Ordinal.{u}} (hτ₀ : 0 < τ₀) :
    ∀ j : ℕ, ∃ (r : ℕ) (cs : Fin r → ↥(jensen τ₀ : Set ZFSet.{u}))
      (φ : Language.set.BoundedFormula Empty (r + 1)),
      ∀ x : ↥(jensen τ₀ : Set ZFSet.{u}),
        x.val ∈ (reductTower τ₀ j).2 ↔ φ.Realize Empty.elim (Fin.snoc cs x)
  | 0 => ⟨0, Fin.elim0, ⊥, fun _ ↦ by simp⟩
  | j + 1 => by
    obtain ⟨r, cs, φj, hφj⟩ := exists_fo_formula_reductTower hτ₀ j
    set ρj := (reductTower τ₀ j).1
    set Aj := (reductTower τ₀ j).2
    have hρj_pos : 0 < ρj := reductTower_pos hτ₀ j
    have hρj_le : ρj ≤ τ₀ := reductTower_le hτ₀ (Nat.zero_le j)
    have hS1 : IsSigma1SetA ρj Aj (reductPred ρj Aj) :=
      isSigma1SetA_reductPred hρj_pos (reductTower_amenable hτ₀ j)
    obtain ⟨hSub, m, ψ, ps, hps, hDef⟩ := hS1
    obtain ⟨ψFO, hψFO⟩ := exists_fo_of_delta0A_pred cs φj hφj ψ
    let psM : Fin m → ↥(jensen τ₀ : Set ZFSet.{u}) :=
      fun i ↦ ⟨ps i, jensen_subset_of_le hρj_le (hps i)⟩
    rcases eq_or_lt_of_le hρj_le with hEq | hLt
    · -- `ρj = τ₀`: quantifiers range over all of `M = jensen τ₀`.
      let cs' : Fin (r + m) → ↥(jensen τ₀ : Set ZFSet.{u}) := Fin.append cs psM
      let f : Fin (r + (m + 2)) → Fin (((r + m) + 1) + 1) :=
        Fin.addCases (fun i ↦ (Fin.castAdd m i).castSucc.castSucc)
          (Fin.snoc (Fin.snoc (fun i ↦ (Fin.natAdd r i).castSucc.castSucc)
            (Fin.last (r + m)).castSucc) (Fin.last ((r + m) + 1)))
      refine ⟨r + m, cs', ∃' (mapVars f ψFO), fun x ↦ ?_⟩
      simp only [reductTower_succ, BoundedFormula.realize_ex, mapVars_realize]
      have hxρj : x.val ∈ jensen ρj := hEq.symm ▸ x.property
      rw [hDef x.val hxρj]
      have hComp : ∀ z : ↥(jensen τ₀ : Set ZFSet.{u}),
          Fin.snoc (Fin.snoc cs' x) z ∘ f = Fin.append cs (Fin.snoc (Fin.snoc psM x) z) := by
        intro z; funext idx
        rw [Function.comp_apply]
        cases idx using Fin.addCases with
        | left i =>
          dsimp only [f, cs']
          rw [Fin.addCases_left, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.append_left, Fin.append_left]
        | right i =>
          dsimp only [f, cs']
          rw [Fin.addCases_right, Fin.append_right]
          cases i using Fin.lastCases with
          | last => rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
          | cast i1 =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            cases i1 using Fin.lastCases with
            | last => rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
            | cast k =>
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.append_right]
      have hVal : ∀ z : ↥(jensen τ₀ : Set ZFSet.{u}),
          Subtype.val ∘ Fin.snoc (Fin.snoc psM x) z = Fin.snoc (Fin.snoc ps x.val) z.val := by
        intro z; funext idx
        cases idx using Fin.lastCases with
        | last => simp
        | cast i1 =>
          cases i1 using Fin.lastCases with
          | last => simp
          | cast k => simp [psM]
      constructor
      · rintro ⟨z, hzρj, hEv⟩
        let zM : ↥(jensen τ₀ : Set ZFSet.{u}) := ⟨z, hEq ▸ hzρj⟩
        refine ⟨zM, ?_⟩
        rw [hComp zM, ← hψFO, hVal zM]
        exact hEv
      · rintro ⟨zM, hR⟩
        rw [hComp zM, ← hψFO, hVal zM] at hR
        exact ⟨zM.val, hEq.symm ▸ zM.property, hR⟩
    · -- `ρj < τ₀`: `jensen ρj ∈ jensen τ₀`, so add `jensen ρj` as an extra parameter!
      have hJρj : jensen ρj ∈ jensen τ₀ := jensen_mem_of_lt hLt
      let cs' : Fin ((r + m) + 1) → ↥(jensen τ₀ : Set ZFSet.{u}) :=
        Fin.snoc (Fin.append cs psM) ⟨jensen ρj, hJρj⟩
      let f : Fin (r + (m + 2)) → Fin ((((r + m) + 1) + 1) + 1) :=
        Fin.addCases (fun i ↦ (Fin.castAdd m i).castSucc.castSucc.castSucc)
          (Fin.snoc (Fin.snoc (fun i ↦ (Fin.natAdd r i).castSucc.castSucc.castSucc)
            (Fin.last ((r + m) + 1)).castSucc) (Fin.last (((r + m) + 1) + 1)))
      let xMemJ : Language.set.BoundedFormula Empty (((r + m) + 1) + 1) :=
        (Term.var (Sum.inr (Fin.last ((r + m) + 1)))).bdMem
          (Term.var (Sum.inr (Fin.last (r + m)).castSucc))
      let zMemJ : Language.set.BoundedFormula Empty ((((r + m) + 1) + 1) + 1) :=
        (Term.var (Sum.inr (Fin.last (((r + m) + 1) + 1)))).bdMem
          (Term.var (Sum.inr (Fin.last (r + m)).castSucc.castSucc))
      refine ⟨(r + m) + 1, cs', xMemJ ⊓ (∃' (zMemJ ⊓ mapVars f ψFO)), fun x ↦ ?_⟩
      simp only [reductTower_succ, xMemJ, zMemJ, cs', BoundedFormula.realize_inf,
        BoundedFormula.realize_ex, Term.realize_bdMem, Term.realize_var, Sum.elim_inr,
        mapVars_realize, Fin.snoc_last, Fin.snoc_castSucc]
      have hComp : ∀ z : ↥(jensen τ₀ : Set ZFSet.{u}),
          Fin.snoc (Fin.snoc cs' x) z ∘ f = Fin.append cs (Fin.snoc (Fin.snoc psM x) z) := by
        intro z; funext idx
        rw [Function.comp_apply]
        cases idx using Fin.addCases with
        | left i =>
          dsimp only [f, cs']
          rw [Fin.addCases_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.append_left, Fin.append_left]
        | right i =>
          dsimp only [f, cs']
          rw [Fin.addCases_right, Fin.append_right]
          cases i using Fin.lastCases with
          | last => rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
          | cast i1 =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            cases i1 using Fin.lastCases with
            | last => rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
            | cast k =>
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.snoc_castSucc, Fin.append_right]
      have hVal : ∀ z : ↥(jensen τ₀ : Set ZFSet.{u}),
          Subtype.val ∘ Fin.snoc (Fin.snoc psM x) z = Fin.snoc (Fin.snoc ps x.val) z.val := by
        intro z; funext idx
        cases idx using Fin.lastCases with
        | last => simp
        | cast i1 =>
          cases i1 using Fin.lastCases with
          | last => simp
          | cast k => simp [psM]
      constructor
      · intro hxP
        have hxρj : x.val ∈ jensen ρj := hSub x.val hxP
        obtain ⟨z, hzρj, hEv⟩ := (hDef x.val hxρj).mp hxP
        let zM : ↥(jensen τ₀ : Set ZFSet.{u}) := ⟨z, jensen_subset_of_le hLt.le hzρj⟩
        refine ⟨hxρj, zM, hzρj, ?_⟩
        rw [hComp zM, ← hψFO, hVal zM]
        exact hEv
      · rintro ⟨hxρj, zM, hzρj, hR⟩
        rw [hComp zM, ← hψFO, hVal zM] at hR
        exact (hDef x.val hxρj).mpr ⟨zM.val, hzρj, hR⟩

/-- Separation of any $\Sigma_1$ subset of `(reductTower τ₀ k)` over either `u = jensen τ₀`
or any `u ∈ jensen τ₀` belongs to `jensen (τ₀ + 1)`. -/
theorem sep_sigma1A_reductTower_mem_jensen_succ {τ₀ : Ordinal.{u}} (hτ₀ : 0 < τ₀) (k : ℕ)
    {u : ZFSet.{u}} (hu : u = jensen τ₀ ∨ u ∈ jensen τ₀)
    {n : ℕ} (φ : Delta0A (n + 2)) (ps : Fin n → ZFSet.{u})
    (hps : ∀ i, ps i ∈ jensen (reductTower τ₀ k).1) :
    u.sep (fun x ↦ ∃ z ∈ jensen (reductTower τ₀ k).1,
      φ.Eval (reductTower τ₀ k).2 (Fin.snoc (Fin.snoc ps x) z)) ∈ jensen (τ₀ + 1) := by
  obtain ⟨r, cs, φk, hφk⟩ := exists_fo_formula_reductTower hτ₀ k
  set ρk := (reductTower τ₀ k).1
  set Ak := (reductTower τ₀ k).2
  have hρk_le : ρk ≤ τ₀ := reductTower_le hτ₀ (Nat.zero_le k)
  obtain ⟨ψFO, hψFO⟩ := exists_fo_of_delta0A_pred cs φk hφk φ
  let psM : Fin n → ↥(jensen τ₀ : Set ZFSet.{u}) :=
    fun i ↦ ⟨ps i, jensen_subset_of_le hρk_le (hps i)⟩
  have hSub : u.sep (fun x ↦ ∃ z ∈ jensen ρk, φ.Eval Ak (Fin.snoc (Fin.snoc ps x) z)) ⊆
      jensen τ₀ := by
    intro x hx
    rcases hu with rfl | huM
    · exact (mem_sep.mp hx).1
    · exact (isTransitive_jensen τ₀).mem_trans (mem_sep.mp hx).1 huM
  -- Reduce to `(jensen τ₀).sep P ∈ jensen (τ₀ + 1)`, then intersect with `u` if `u ∈ jensen τ₀`.
  have hFull : (jensen τ₀).sep (fun x ↦ ∃ z ∈ jensen ρk,
      φ.Eval Ak (Fin.snoc (Fin.snoc ps x) z)) ∈ jensen (τ₀ + 1) := by
    rcases eq_or_lt_of_le hρk_le with hEq | hLt
    · let params : Fin (r + n) → ↥(jensen τ₀ : Set ZFSet.{u}) := Fin.append cs psM
      let f : Fin (r + (n + 2)) → Fin (((r + n) + 1) + 1) :=
        Fin.addCases (fun i ↦ (Fin.castAdd n i).succ.castSucc)
          (Fin.snoc (Fin.snoc (fun i ↦ (Fin.natAdd r i).succ.castSucc)
            (0 : Fin (((r + n) + 1) + 1))) (Fin.last ((r + n) + 1)))
      refine mem_jensen_add_one_of_realize sep_subset params (∃' (mapVars f ψFO)) fun q ↦ ?_
      have hqJ : q.val ∈ jensen τ₀ := q.property
      simp only [mem_sep, hqJ, true_and, BoundedFormula.realize_ex, mapVars_realize]
      have hComp : ∀ z : ↥(jensen τ₀ : Set ZFSet.{u}),
          Fin.snoc (Fin.cons q params) z ∘ f = Fin.append cs (Fin.snoc (Fin.snoc psM q) z) := by
        intro z; funext idx
        rw [Function.comp_apply]
        cases idx using Fin.addCases with
        | left i =>
          dsimp only [f, params]
          rw [Fin.addCases_left, Fin.snoc_castSucc, Fin.cons_succ, Fin.append_left, Fin.append_left]
        | right i =>
          dsimp only [f, params]
          rw [Fin.addCases_right, Fin.append_right]
          cases i using Fin.lastCases with
          | last => rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
          | cast i1 =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            cases i1 using Fin.lastCases with
            | last =>
              rw [Fin.snoc_last, Fin.snoc_last]
              have h0 : (0 : Fin (((r + n) + 1) + 1)) = (0 : Fin ((r + n) + 1)).castSucc := rfl
              rw [h0, Fin.snoc_castSucc, Fin.cons_zero]
            | cast j =>
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ,
                Fin.append_right]
      have hVal : ∀ z : ↥(jensen τ₀ : Set ZFSet.{u}),
          Subtype.val ∘ Fin.snoc (Fin.snoc psM q) z = Fin.snoc (Fin.snoc ps q.val) z.val := by
        intro z; funext idx
        cases idx using Fin.lastCases with
        | last => simp
        | cast i1 =>
          cases i1 using Fin.lastCases with
          | last => simp
          | cast j => simp [psM]
      constructor
      · rintro ⟨z, hzρk, hEv⟩
        let zM : ↥(jensen τ₀ : Set ZFSet.{u}) := ⟨z, hEq ▸ hzρk⟩
        refine ⟨zM, ?_⟩
        rw [hComp zM, ← hψFO, hVal zM]
        exact hEv
      · rintro ⟨zM, hR⟩
        rw [hComp zM, ← hψFO, hVal zM] at hR
        exact ⟨zM.val, hEq.symm ▸ zM.property, hR⟩
    · have hJρk : jensen ρk ∈ jensen τ₀ := jensen_mem_of_lt hLt
      let params : Fin ((r + n) + 1) → ↥(jensen τ₀ : Set ZFSet.{u}) :=
        Fin.snoc (Fin.append cs psM) ⟨jensen ρk, hJρk⟩
      let f : Fin (r + (n + 2)) → Fin ((((r + n) + 1) + 1) + 1) :=
        Fin.addCases (fun i ↦ (Fin.castAdd n i).castSucc.succ.castSucc)
          (Fin.snoc (Fin.snoc (fun i ↦ (Fin.natAdd r i).castSucc.succ.castSucc)
            (0 : Fin ((((r + n) + 1) + 1) + 1))) (Fin.last (((r + n) + 1) + 1)))
      let zMemJ : Language.set.BoundedFormula Empty ((((r + n) + 1) + 1) + 1) :=
        (Term.var (Sum.inr (Fin.last (((r + n) + 1) + 1)))).bdMem
          (Term.var (Sum.inr (Fin.last (r + n)).succ.castSucc))
      refine mem_jensen_add_one_of_realize sep_subset params
        (∃' (zMemJ ⊓ mapVars f ψFO)) fun q ↦ ?_
      have hqJ : q.val ∈ jensen τ₀ := q.property
      simp only [mem_sep, hqJ, true_and, zMemJ, params, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, Term.realize_bdMem, Term.realize_var, Sum.elim_inr,
        mapVars_realize, Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_succ]
      have hComp : ∀ z : ↥(jensen τ₀ : Set ZFSet.{u}),
          Fin.snoc (Fin.cons q params) z ∘ f = Fin.append cs (Fin.snoc (Fin.snoc psM q) z) := by
        intro z; funext idx
        rw [Function.comp_apply]
        cases idx using Fin.addCases with
        | left i =>
          dsimp only [f, params]
          rw [Fin.addCases_left, Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc,
            Fin.append_left, Fin.append_left]
        | right i =>
          dsimp only [f, params]
          rw [Fin.addCases_right, Fin.append_right]
          cases i using Fin.lastCases with
          | last => rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
          | cast i1 =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            cases i1 using Fin.lastCases with
            | last =>
              rw [Fin.snoc_last, Fin.snoc_last]
              have h0 : (0 : Fin ((((r + n) + 1) + 1) + 1)) =
                  (0 : Fin (((r + n) + 1) + 1)).castSucc := rfl
              rw [h0, Fin.snoc_castSucc, Fin.cons_zero]
            | cast j =>
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ,
                Fin.snoc_castSucc, Fin.append_right]
      have hVal : ∀ z : ↥(jensen τ₀ : Set ZFSet.{u}),
          Subtype.val ∘ Fin.snoc (Fin.snoc psM q) z = Fin.snoc (Fin.snoc ps q.val) z.val := by
        intro z; funext idx
        cases idx using Fin.lastCases with
        | last => simp
        | cast i1 =>
          cases i1 using Fin.lastCases with
          | last => simp
          | cast j => simp [psM]
      constructor
      · rintro ⟨z, hzρk, hEv⟩
        let zM : ↥(jensen τ₀ : Set ZFSet.{u}) := ⟨z, jensen_subset_of_le hLt.le hzρk⟩
        refine ⟨zM, hzρk, ?_⟩
        rw [hComp zM, ← hψFO, hVal zM]
        exact hEv
      · rintro ⟨zM, hzρk, hR⟩
        rw [hComp zM, ← hψFO, hVal zM] at hR
        exact ⟨zM.val, hzρk, hR⟩
  rcases hu with rfl | huM
  · exact hFull
  · have hEq : u.sep (fun x ↦ ∃ z ∈ jensen ρk, φ.Eval Ak (Fin.snoc (Fin.snoc ps x) z)) =
        u ∩ (jensen τ₀).sep (fun x ↦ ∃ z ∈ jensen ρk, φ.Eval Ak (Fin.snoc (Fin.snoc ps x) z)) := by
      ext x; simp only [mem_sep, mem_inter]
      exact ⟨fun ⟨hxu, h⟩ ↦ ⟨hxu, (isTransitive_jensen τ₀).mem_trans hxu huM, h⟩,
        fun ⟨hxu, _, h⟩ ↦ ⟨hxu, h⟩⟩
    rw [hEq]
    exact (isRudClosedSet_jensen_of_pos (lt_of_le_of_lt zero_le (lt_add_one τ₀))).inter_mem
      (jensen_subset_of_le (Order.le_succ τ₀) huM) hFull

/-- Conditional `k`-step upward extension from the full `k`-th reduct `(reductTower β k)` back
to `(jensen β, ∅)`. -/
private theorem exists_iterated_upward_extension_aux {β : Ordinal.{u}} (hβ : 0 < β) :
    ∀ (k : ℕ),
      (∀ j < k, ∃ p, IsReductParam (reductTower β j).1 (reductTower β j).2 p) →
      ∀ {τ : Ordinal.{u}} {A0 : Set ZFSet.{u}} {π : ZFSet.{u} → ZFSet.{u}},
        0 < τ → (∀ x ∈ A0, x ∈ jensen τ) →
        IsSigma1EmbA τ A0 (reductTower β k).1 (reductTower β k).2 π →
        ∃ (β0 : Ordinal.{u}) (π₀ : ZFSet.{u} → ZFSet.{u}),
          0 < β0 ∧ β0 ≤ β ∧ IsSigma1EmbA β0 ∅ β ∅ π₀ ∧
          reductTower β0 k = (τ, A0) ∧
          (∀ x ∈ jensen τ, x ∈ jensen β0 ∧ π₀ x = π x) ∧
          (∀ j < k, IsSigma1EmbA (reductTower β0 j).1 (reductTower β0 j).2
            (reductTower β j).1 (reductTower β j).2 π₀) ∧
          ∀ j < k, mapOrdList π₀ (reductParam (reductTower β0 j).1 (reductTower β0 j).2) =
            reductParam (reductTower β j).1 (reductTower β j).2
  | 0, _, τ, A0, π, hτ, hA0sub, hπ => by
    have hA0eq : A0 = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact (hπ.pred_iff hτ (hA0sub x hx)).mp hx
    subst hA0eq
    have hτle : τ ≤ β := by
      by_contra hlt
      have hβlt : β < τ := lt_of_not_ge hlt
      have hOrd : Ordinal.omega0 * β < Ordinal.omega0 * τ :=
        mul_lt_mul_of_pos_left hβlt Ordinal.omega0_pos
      obtain ⟨η, hηlt, hηeq⟩ := hπ.map_isOrdinal hτ hOrd
      exact not_lt_of_ge (hπ.ord_le_map hτ hOrd hηeq) hηlt
    exact ⟨τ, π, hτ, hτle, hπ, rfl, fun x hx ↦ ⟨hx, rfl⟩,
      fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | k + 1, hHasP, τ, A0, π, hτ, hA0sub, hπ => by
    set ρk := (reductTower β k).1; set Ak := (reductTower β k).2
    have hρk_pos : 0 < ρk := reductTower_pos hβ k
    have hA'eq : (reductTower β (k + 1)).2 =
        reductPred ρk Ak ∩ {z | z ∈ jensen (reductOrd ρk Ak)} := by
      ext z; exact ⟨fun hz ↦ ⟨hz, hz.1⟩, fun hz ↦ hz.1⟩
    obtain ⟨τk, A0k, πk, p0k, hτk_pos, _, hA0k_am, hπk, hAgreeK, hRedOrd, _, hParamK,
      hMapK, hRedPred, _⟩ :=
      exists_upward_extension_reduct hρk_pos (reductTower_amenable hβ k)
        (hHasP k (Nat.lt_succ_self k)) (reductOrd_pos hρk_pos) le_rfl hA'eq
        (reductTower_amenable hβ (k + 1)) hτ hA0sub hπ
    obtain ⟨β0, π₀, hβ0pos, hβ0le, hπ₀, hTowK, hAgree0, hEmb0, hMap0⟩ :=
      exists_iterated_upward_extension_aux hβ k
        (fun j hj ↦ hHasP j (Nat.lt_succ_of_lt hj)) hτk_pos hA0k_am.1 hπk
    refine ⟨β0, π₀, hβ0pos, hβ0le, hπ₀,
      by rw [reductTower_succ, hTowK, hRedOrd, hRedPred],
      fun x hxτ ↦ let ⟨hxτk, hπkx⟩ := hAgreeK x hxτ; let ⟨hxβ0, hπ₀x⟩ := hAgree0 x hxτk;
        ⟨hxβ0, hπ₀x.trans hπkx⟩, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hEmb0 j hlt
      · rw [hTowK]
        refine ⟨fun x hx ↦ (hAgree0 x hx).2 ▸ hπk.1 x hx, fun m φ xs hxs ↦ ?_⟩
        have hEqComp : π₀ ∘ xs = πk ∘ xs := funext fun i ↦ (hAgree0 (xs i) (hxs i)).2
        rw [hEqComp]; exact hπk.2 m φ xs hxs
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hMap0 j hlt
      · rw [hTowK, hParamK]
        have hCon : mapOrdList π₀ p0k = mapOrdList πk p0k := mapOrdList_congr fun o ho ↦
          (hAgree0 o.toZFSet (toZFSet_mem_jensen_iff.mpr
            (reductParam_lt τk A0k o (hParamK.symm ▸ ho)))).2
        rw [hCon, hMapK]

/-- **Full $\Sigma_1$-Soundness of the Reduct Tower**:
For every `0 < β` and every `k : ℕ`, the `k`-th reduct `(reductTower β k)` admits a
reduct parameter `p` (`IsReductParam (reductTower β k).1 (reductTower β k).2 p`). -/
theorem reductTower_hasParam {β : Ordinal.{u}} (hβ : 0 < β) :
    ∀ k : ℕ, ∃ p : List Ordinal.{u},
      IsReductParam (reductTower β k).1 (reductTower β k).2 p := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set ρk := (reductTower β k).1; set Ak := (reductTower β k).2
    have hρk_pos : 0 < ρk := reductTower_pos hβ k
    set ρk1 := reductOrd ρk Ak
    rcases eq_or_lt_of_le (reductOrd_le (A := Ak) hρk_pos) with hEq | hLt
    · refine ⟨[], List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim, fun y hy ↦ ?_⟩
      exact subset_strictHullA hρk_pos (Or.inl (hEq.symm ▸ hy)) hy
    · obtain ⟨_, _, D, hDS1, _, hNoRep⟩ := reductOrd_spec (A := Ak) hρk_pos
      obtain ⟨_, n, φ, ps, hps, hDdef⟩ := hDS1
      have hGen : ∀ i : Fin n, ∃ qs : List Ordinal.{u},
          (∀ o ∈ qs, o < Ordinal.omega0 * ρk) ∧
          ps i ∈ StrictHullA ρk Ak {z | ∃ o ∈ qs, z = o.toZFSet} := by
        intro i
        obtain ⟨_, m, ψ, xs, hxs, u, huJ, hev⟩ :=
          jensen_eq_strictHullA_ords hρk_pos (ps i) (hps i)
        choose os hoslt hoseq using fun r ↦ (hxs r).1
        refine ⟨List.ofFn os, fun o ho ↦ ?_, hps i, m, ψ, xs, fun r ↦ ⟨?_, (hxs r).2⟩,
          u, huJ, hev⟩
        · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ho; exact hoslt r
        · exact ⟨os r, List.mem_ofFn.mpr ⟨r, rfl⟩, hoseq r⟩
      choose qs hqslt hqsHull using hGen
      obtain ⟨q, hq_pw, hq_mem⟩ :=
        exists_mergeOrdDec (List.flatten (List.ofFn qs)) (base := []) List.Pairwise.nil
      have hq_lt : ∀ o ∈ q, o < Ordinal.omega0 * ρk := by
        intro o ho
        rcases (hq_mem o).mp ho with hFl | hNil
        · obtain ⟨l, hl, hol⟩ := List.mem_flatten.mp hFl
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          exact hqslt i o hol
        · exact (List.not_mem_nil hNil).elim
      let Q : Set ZFSet.{u} := {z | ∃ o ∈ q, z = o.toZFSet}
      let H : Set ZFSet.{u} := StrictHullA ρk Ak ({z | z ∈ jensen ρk1} ∪ Q)
      have hpsH : ∀ i : Fin n, ps i ∈ H := fun i ↦ by
        refine strictHullA_mono (fun z hz ↦ Or.inr ?_) (hqsHull i)
        obtain ⟨o, hoqs, rfl⟩ := hz
        exact ⟨o, (hq_mem o).mpr (Or.inl (List.mem_flatten.mpr
          ⟨qs i, List.mem_ofFn.mpr ⟨i, rfl⟩, hoqs⟩)), rfl⟩
      have hJsubH : ∀ x ∈ jensen ρk1, x ∈ H := fun x hx ↦
        subset_strictHullA hρk_pos (Or.inl hx) (jensen_subset_of_le hLt.le hx)
      obtain ⟨τk, Bk, πk, hτk_pos, _, hBkSub, hπk, hRan, hFix, _⟩ :=
        exists_jensen_collapse_of_isSigma1SubA hρk_pos (strictHullA_tarskiVaught hρk_pos)
      have hFixJ : ∀ x ∈ jensen ρk1, x ∈ jensen τk ∧ πk x = x :=
        hFix (jensen ρk1) (isTransitive_jensen ρk1) hJsubH
      have hρk1leτk : ρk1 ≤ τk := by
        by_contra hlt
        exact mem_irrefl (jensen τk) (hFixJ (jensen τk) (jensen_mem_of_lt (lt_of_not_ge hlt))).1
      obtain ⟨τ₀, π₀, hτ₀pos, hτ₀le, _, hTowK, _, _, _⟩ :=
        exists_iterated_upward_extension_aux hβ k ih hτk_pos hBkSub hπk
      rcases eq_or_lt_of_le hτ₀le with hτ₀Eq | hτ₀Lt
      · have hEqPair : (τk, Bk) = (ρk, Ak) := by rw [← hTowK, hτ₀Eq]
        have hτkEq : τk = ρk := congrArg Prod.fst hEqPair
        have hBkEq : Bk = Ak := congrArg Prod.snd hEqPair
        subst hτkEq; subst hBkEq
        obtain ⟨q0, hq0_pw, hq0_lt, hq0_map⟩ := hπk.exists_pullback_ordList hτk_pos hq_pw fun o ho ↦
          (hRan o.toZFSet).mpr (subset_strictHullA hτk_pos (Or.inr ⟨o, ho, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr (hq_lt o ho)))
        let Q₀ : Set ZFSet.{u} := {z | ∃ o ∈ q0, z = o.toZFSet}
        have hImgEq : πk '' ({z | z ∈ jensen ρk1} ∪ Q₀) = {z | z ∈ jensen ρk1} ∪ Q := by
          rw [Set.image_union, ← hπk.mapOrdList_set hτk_pos hq0_lt, hq0_map]
          congr 1; ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
          exact ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ (hFixJ x hx).2.symm ▸ hx,
            fun hz ↦ ⟨z, hz, (hFixJ z hz).2⟩⟩
        refine ⟨q0, hq0_pw, hq0_lt, fun y hy ↦ ?_⟩
        refine strictHullA_reflect hπk ?_ hy (hImgEq.symm ▸ (hRan (πk y)).mp ⟨y, hy, rfl⟩)
        rintro z (hz | ⟨o, ho, rfl⟩)
        · exact jensen_subset_of_le hLt.le hz
        · exact toZFSet_mem_jensen_iff.mpr (hq0_lt o ho)
      · choose ps0 hps0τ hps0Eq using fun i : Fin n ↦ (hRan (ps i)).mpr (hpsH i)
        have hDpull : ∀ x ∈ jensen ρk1, x ∈ D ↔
            ∃ z ∈ jensen τk, φ.Eval Bk (Fin.snoc (Fin.snoc ps0 x) z) := by
          intro x hx
          rw [hDdef x (jensen_subset_of_le hLt.le hx)]
          let ps0x : Fin (n + 1) → ZFSet.{u} := Fin.snoc ps0 x
          have hComp : πk ∘ ps0x = Fin.snoc ps x := funext fun idx1 ↦ by
            cases idx1 using Fin.lastCases with
            | last => simp [ps0x, (hFixJ x hx).2]
            | cast i => simp [ps0x, hps0Eq i]
          have hPmem : ∀ i : Fin (n + 1), ps0x i ∈ jensen τk := fun i ↦ by
            cases i using Fin.lastCases with
            | last => simpa [ps0x] using (hFixJ x hx).1
            | cast j => simpa [ps0x] using hps0τ j
          simpa only [hComp] using (hπk.2 (n + 1) φ ps0x hPmem).symm
        let sD : ZFSet.{u} := (jensen ρk1).sep (· ∈ D)
        have hsD_mem_succ : sD ∈ jensen (τ₀ + 1) := by
          have hEqSep : sD = (jensen ρk1).sep (fun x ↦
              ∃ z ∈ jensen (reductTower τ₀ k).1,
                φ.Eval (reductTower τ₀ k).2 (Fin.snoc (Fin.snoc ps0 x) z)) := by
            ext x; simp only [sD, mem_sep, hTowK]
            exact and_congr_right fun hx ↦ hDpull x hx
          rw [hEqSep]
          have hτk_le_τ₀ : τk ≤ τ₀ := by
            have h1 : τk = (reductTower τ₀ k).1 := congrArg Prod.fst hTowK.symm
            rw [h1]; exact reductTower_le hτ₀pos (Nat.zero_le k)
          have hU : jensen ρk1 = jensen τ₀ ∨ jensen ρk1 ∈ jensen τ₀ :=
            (eq_or_lt_of_le (le_trans hρk1leτk hτk_le_τ₀)).imp (congrArg jensen) jensen_mem_of_lt
          exact sep_sigma1A_reductTower_mem_jensen_succ hτ₀pos k hU φ ps0
            (fun i ↦ hTowK.symm ▸ hps0τ i)
        have hsD_in_β : sD ∈ jensen β :=
          jensen_subset_of_le (Order.succ_le_of_lt hτ₀Lt) hsD_mem_succ
        have hsD_walk : ∀ j ≤ k, sD ∈ jensen (reductTower β j).1 := by
          intro j
          induction j with
          | zero => intro _; exact hsD_in_β
          | succ j ihj =>
            intro hjle
            exact subset_jensen_reductOrd_of_mem (reductTower_pos hβ j)
              (jensen_mem_of_lt (lt_of_lt_of_le hLt (reductTower_le hβ hjle))) sep_subset
              (ihj (Nat.le_of_succ_le hjle))
        exact False.elim <| hNoRep ⟨sD, hsD_walk k le_rfl, fun x hx ↦ by
          simp only [sD, mem_sep]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩⟩

/-- **Unconditional Iterated Upward Extension (Full Reduct Level)**:
For any `0 < β`, `k : ℕ`, and `π : ⟨jensen τ, A0⟩ ≺_{Σ₁} ⟨jensen ρ_k, A_k⟩`,
there exist `0 < β0 ≤ β` and `π₀ : jensen β0 ≺_{Σ₁} jensen β` extending `π` with
`reductTower β0 k = (τ, A0)` and preserving all reduct parameters `p_j` (`j < k`). -/
theorem exists_iterated_upward_extension_full {β τ : Ordinal.{u}} {A0 : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hβ : 0 < β) (k : ℕ)
    (hτ : 0 < τ) (hA0sub : ∀ x ∈ A0, x ∈ jensen τ)
    (hπ : IsSigma1EmbA τ A0 (reductTower β k).1 (reductTower β k).2 π) :
    ∃ (β0 : Ordinal.{u}) (π₀ : ZFSet.{u} → ZFSet.{u}),
      0 < β0 ∧ β0 ≤ β ∧ IsSigma1EmbA β0 ∅ β ∅ π₀ ∧
      reductTower β0 k = (τ, A0) ∧
      (∀ x ∈ jensen τ, x ∈ jensen β0 ∧ π₀ x = π x) ∧
      (∀ j < k, IsSigma1EmbA (reductTower β0 j).1 (reductTower β0 j).2
        (reductTower β j).1 (reductTower β j).2 π₀) ∧
      ∀ j < k, mapOrdList π₀ (reductParam (reductTower β0 j).1 (reductTower β0 j).2) =
        reductParam (reductTower β j).1 (reductTower β j).2 :=
  exists_iterated_upward_extension_aux hβ k (fun j _ ↦ reductTower_hasParam hβ j) hτ hA0sub hπ

/-- **Unconditional Iterated Upward Extension (Partial Amenable Initial Segment at `k + 1`)**:
Given `0 < β`, `k : ℕ`, an amenable initial segment `0 < ρ' ≤ (reductTower β (k + 1)).1` with
`A' = (reductTower β (k + 1)).2 ∩ jensen ρ'`, and `π : ⟨jensen τ, A0⟩ ≺_{Σ₁} ⟨jensen ρ', A'⟩`,
lifts `π` all the way to `π₀ : jensen β0 ≺_{Σ₁} jensen β` with `reductTower β0 (k + 1) = (τ, A0)`
and preserving all reduct parameters `p_j` (`j ≤ k`). -/
theorem exists_iterated_upward_extension_succ {β ρ' τ : Ordinal.{u}} {A' A0 : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hβ : 0 < β) (k : ℕ)
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ (reductTower β (k + 1)).1)
    (hA'eq : A' = (reductTower β (k + 1)).2 ∩ {z | z ∈ jensen ρ'})
    (hA'am : IsAmenable ρ' A')
    (hτ : 0 < τ) (hA0sub : ∀ x ∈ A0, x ∈ jensen τ)
    (hπ : IsSigma1EmbA τ A0 ρ' A' π) :
    ∃ (β0 : Ordinal.{u}) (π₀ : ZFSet.{u} → ZFSet.{u}),
      0 < β0 ∧ β0 ≤ β ∧ IsSigma1EmbA β0 ∅ β ∅ π₀ ∧
      reductTower β0 (k + 1) = (τ, A0) ∧
      (∀ x ∈ jensen τ, x ∈ jensen β0 ∧ π₀ x = π x) ∧
      (∀ j ≤ k, IsSigma1EmbA (reductTower β0 j).1 (reductTower β0 j).2
        (reductTower β j).1 (reductTower β j).2 π₀) ∧
      ∀ j ≤ k, mapOrdList π₀ (reductParam (reductTower β0 j).1 (reductTower β0 j).2) =
        reductParam (reductTower β j).1 (reductTower β j).2 := by
  set ρk := (reductTower β k).1; set Ak := (reductTower β k).2
  obtain ⟨τk, A0k, πk, p0k, hτk_pos, _, hA0k_am, hπk, hAgreeK, hRedOrd, _, hParamK,
    hMapK, hRedPred, _⟩ :=
    exists_upward_extension_reduct (reductTower_pos hβ k) (reductTower_amenable hβ k)
      (reductTower_hasParam hβ k) hρ'pos hρ'le hA'eq hA'am hτ hA0sub hπ
  obtain ⟨β0, π₀, hβ0pos, hβ0le, hπ₀, hTowK, hAgree0, hEmb0, hMap0⟩ :=
    exists_iterated_upward_extension_full hβ k hτk_pos hA0k_am.1 hπk
  refine ⟨β0, π₀, hβ0pos, hβ0le, hπ₀,
    by rw [reductTower_succ, hTowK, hRedOrd, hRedPred],
    fun x hxτ ↦ let ⟨hxτk, hπkx⟩ := hAgreeK x hxτ; let ⟨hxβ0, hπ₀x⟩ := hAgree0 x hxτk;
      ⟨hxβ0, hπ₀x.trans hπkx⟩, ?_, ?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [hTowK]
      refine ⟨fun x hx ↦ (hAgree0 x hx).2 ▸ hπk.1 x hx, fun m φ xs hxs ↦ ?_⟩
      have hEqComp : π₀ ∘ xs = πk ∘ xs := funext fun i ↦ (hAgree0 (xs i) (hxs i)).2
      rw [hEqComp]; exact hπk.2 m φ xs hxs
    · exact hEmb0 j hlt
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [hTowK, hParamK]
      have hCon : mapOrdList π₀ p0k = mapOrdList πk p0k := mapOrdList_congr fun o ho ↦
        (hAgree0 o.toZFSet (toZFSet_mem_jensen_iff.mpr
          (reductParam_lt τk A0k o (hParamK.symm ▸ ho)))).2
      rw [hCon, hMapK]
    · exact hMap0 j hlt

end ZFSet
