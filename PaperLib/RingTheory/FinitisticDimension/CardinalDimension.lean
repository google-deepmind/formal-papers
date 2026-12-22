module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.SetTheory.Cardinal.Aleph

import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Cardinal Homological Dimension Theorems of Kuratowski and Goblot

This module establishes Kuratowski's free-set theorem and Goblot's cardinal-controlled vanishing
and projective-dimension theorems for directed systems of projective modules in Lean with standard
axioms, relating
index-set cardinalities to `CategoryTheory.HasProjectiveDimensionLE` in `ModuleCat R`.

## Main declarations

* `Cardinal.exists_free_finset_of_aleph_le_mk`: Kuratowski's free-set theorem for `ℵ_{n+1}`.
* `Order.BarSimplex`, `Order.barFace`, `Order.barFace_def`, `Order.barFace_apply`,
  `Order.BarCochain`, `Order.barCoboundary`, `Order.barCoboundary_def`,
  `Order.barCoboundary_barCoboundary`, `Order.goblot_bar_cohomology_vanishing`,
  `Order.goblot_bar_cohomology_vanishing_of_surjective`: Goblot's bar-cochain vanishing theorems
  (degrees `≥ m + 2`, and `≥ m + 1` under surjective transitions).
* `ModuleCat.hasProjectiveDimensionLE_succ_of_directed_projective`,
  `ModuleCat.hasProjectiveDimensionLE_of_directed_projective_split`: Goblot's projective-dimension
  bounds for directed colimits of projective modules.
-/

@[expose] public section

open CategoryTheory Limits Cardinal
open scoped Ordinal

/-! ### 1. Kuratowski's Free-Set Theorem -/

section Kuratowski

universe u

private lemma card_finset_subtype_le_aleph {I : Type u} {S : Set I} {m : ℕ}
    (hS : #S ≤ ℵ_ (m : Ordinal.{u})) : #(Finset S) ≤ ℵ_ (m : Ordinal.{u}) := by
  by_cases hinf : Infinite S
  · rwa [Cardinal.mk_finset_of_infinite]
  · rw [not_infinite_iff_finite] at hinf
    exact (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le.trans (Cardinal.aleph0_le_aleph _)

private lemma exists_closed_subset_le_aleph {I : Type u} {n : ℕ}
    (hI : ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) ≤ #I)
    (Φ : {F : Finset I // F.card = n + 1} → Finset I) :
    ∃ S : Set I, #S = ℵ_ (n : Ordinal.{u}) ∧ ∀ (F : Finset I) (hF : F.card = n + 1),
      (↑F : Set I) ⊆ S → (↑(Φ ⟨F, hF⟩) : Set I) ⊆ S := by
  classical
  obtain ⟨f⟩ : #(ω_ (n : Ordinal.{u})).ToType ≤ #I := by
    rw [Cardinal.mk_toType, Ordinal.card_omega]
    exact (Cardinal.aleph_le_aleph.mpr (by exact_mod_cast Nat.le_succ n)).trans hI
  let S₀ : Set I := Set.range f
  have hS₀ : #S₀ = ℵ_ (n : Ordinal.{u}) := by
    rw [Cardinal.mk_range_eq f f.injective, Cardinal.mk_toType, Ordinal.card_omega]
  let seq : ℕ → Set I := Nat.rec S₀ fun _ T ↦
    T ∪ ⋃ (F : Finset I) (hF : F.card = n + 1) (_ : (↑F : Set I) ⊆ T), (↑(Φ ⟨F, hF⟩) : Set I)
  have hseq_card (k : ℕ) : #↥(seq k) ≤ ℵ_ (n : Ordinal.{u}) := by
    induction k with
    | zero => exact hS₀.le
    | succ k ih =>
      refine (Cardinal.mk_union_le _ _).trans ((add_le_add ih ?_).trans
        (by rw [Cardinal.add_eq_self (Cardinal.aleph0_le_aleph _)]))
      let embk : ↥(seq k) ↪ I := Function.Embedding.subtype (· ∈ seq k)
      let g (G : Finset ↥(seq k)) : Set I :=
        if hG : (G.map embk).card = n + 1 then (↑(Φ ⟨G.map embk, hG⟩) : Set I) else ∅
      have hsub : (⋃ (F : Finset I) (hF : F.card = n + 1) (_ : (↑F : Set I) ⊆ seq k),
          (↑(Φ ⟨F, hF⟩) : Set I)) ⊆ ⋃ G : Finset ↥(seq k), g G := fun x hx ↦ by
        simp only [Set.mem_iUnion] at hx ⊢; rcases hx with ⟨F, hF, hFS, hxF⟩
        let G : Finset ↥(seq k) := F.preimage Subtype.val Subtype.val_injective.injOn
        have hGeq : G.map embk = F := by
          ext y; simp only [Finset.mem_map, G, Finset.mem_preimage, embk,
            Function.Embedding.coe_subtype]
          exact ⟨by rintro ⟨⟨_, _⟩, hy, rfl⟩; exact hy, fun hy ↦ ⟨⟨y, hFS hy⟩, hy, rfl⟩⟩
        exact ⟨G, by simp only [g, hGeq, hF, dite_true]; exact hxF⟩
      have hsup : (⨆ G : Finset ↥(seq k), #↥(g G)) ≤ ℵ_ (n : Ordinal.{u}) := ciSup_le' fun G ↦ by
        have hfinG : (g G).Finite := by
          dsimp only [g]; split_ifs; exacts [Finset.finite_toSet _, Set.finite_empty]
        exact (Cardinal.mk_lt_aleph0_iff.mpr hfinG.to_subtype).le.trans (Cardinal.aleph0_le_aleph _)
      exact (Cardinal.mk_le_mk_of_subset hsub).trans ((Cardinal.mk_iUnion_le g).trans
        ((mul_le_mul' (card_finset_subtype_le_aleph ih) hsup).trans
          (by rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)])))
  refine ⟨⋃ k : ℕ, seq k, le_antisymm ?_
    (hS₀ ▸ Cardinal.mk_le_mk_of_subset (Set.subset_iUnion seq 0)), fun F hF hFS y hy ↦ ?_⟩
  · have hu := Cardinal.mk_iUnion_le_lift seq
    rw [Cardinal.lift_uzero] at hu
    have hnat : Cardinal.lift.{u, 0} #ℕ ≤ ℵ_ (n : Ordinal.{u}) := by simp
    have hsup : (⨆ k : ℕ, Cardinal.lift.{0, u} #↥(seq k)) ≤ ℵ_ (n : Ordinal.{u}) :=
      ciSup_le' fun k ↦ by simpa using hseq_card k
    exact hu.trans ((mul_le_mul' hnat hsup).trans
      (by rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)]))
  · choose idx hidx using fun x (hx : x ∈ F) ↦ Set.mem_iUnion.mp (hFS hx)
    have hmono : Monotone seq := monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
    let K : ℕ := F.attach.sup fun z ↦ idx z.val z.property
    have hFK : (↑F : Set I) ⊆ seq K := fun x hx ↦
      hmono (Finset.le_sup (f :=
        fun z : {z // z ∈ F} ↦ idx z.val z.property) (Finset.mem_attach F ⟨x, hx⟩))
        (hidx x hx)
    exact Set.mem_iUnion.mpr ⟨K + 1, Set.mem_union_right _
      (Set.mem_iUnion.mpr ⟨F, Set.mem_iUnion.mpr ⟨hF, Set.mem_iUnion.mpr ⟨hFK, hy⟩⟩⟩)⟩

/-- **Kuratowski's Free-Set Theorem**: for any `n : ℕ`, any type `I` with `ℵ_{n+1} ≤ #I`, and any
map `Φ` assigning a finite subset of `I` to each `(n + 1)`-element subset of `I`, there exists an
`(n + 2)`-element subset `A : Finset I` that is free for `Φ`, meaning `a ∉ Φ (A \ {a})` for every
`a ∈ A`. -/
theorem Cardinal.exists_free_finset_of_aleph_le_mk {I : Type u} [DecidableEq I] (n : ℕ)
    (hI : ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) ≤ #I)
    (Φ : {F : Finset I // F.card = n + 1} → Finset I) :
    ∃ A : Finset I, ∃ hA : A.card = n + 2,
      ∀ a (ha : a ∈ A), a ∉ Φ ⟨A.erase a, by rw [Finset.card_erase_of_mem ha, hA]; rfl⟩ := by
  induction n generalizing I with
  | zero =>
    obtain ⟨S, hScard, hSclosed⟩ := exists_closed_subset_le_aleph hI Φ
    have ⟨b, hb⟩ : ∃ b : I, b ∉ S := by
      by_contra h; push Not at h
      have hlt : #S < #I := hScard ▸ lt_of_lt_of_le
        (Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast Nat.zero_lt_one)) hI
      exact lt_irrefl _ (by rwa [Set.eq_univ_iff_forall.mpr h, Cardinal.mk_univ] at hlt)
    have hinf : Infinite S := by
      rw [← Cardinal.aleph0_le_mk_iff, hScard]; exact Cardinal.aleph0_le_aleph 0
    have ⟨a, haS, haNot⟩ : (S \ (↑(Φ ⟨{b}, Finset.card_singleton b⟩) : Set I)).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hinf.not_finite ((Finset.finite_toSet _).subset hempty).to_subtype
    have hab : a ≠ b := fun h ↦ hb (h ▸ haS)
    refine ⟨{a, b}, Finset.card_pair hab, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · intro hmem; rw [show (⟨({x, b} : Finset I).erase x, _⟩ : {F : Finset I // F.card = 1}) =
          ⟨{b}, Finset.card_singleton b⟩ from Subtype.ext (by ext z; simp; aesop)] at hmem
      exact haNot (Finset.mem_coe.mpr hmem)
    · obtain rfl := Finset.mem_singleton.mp hxb; intro hmem
      rw [show (⟨({a, x} : Finset I).erase x, _⟩ : {F : Finset I // F.card = 1}) =
          ⟨{a}, Finset.card_singleton a⟩ from Subtype.ext (by ext z; simp; aesop)] at hmem
      exact hb (hSclosed {a} (Finset.card_singleton a) (by simpa using haS)
        (Finset.mem_coe.mpr hmem))
  | succ n ih =>
    obtain ⟨S, hScard, hSclosed⟩ := exists_closed_subset_le_aleph hI Φ
    have ⟨b, hb⟩ : ∃ b : I, b ∉ S := by
      by_contra h; push Not at h
      have hlt : #S < #I := hScard ▸ lt_of_lt_of_le
        (Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast Nat.lt_succ_self (n + 1))) hI
      exact lt_irrefl _ (by rwa [Set.eq_univ_iff_forall.mpr h, Cardinal.mk_univ] at hlt)
    let emb : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
    have hbnot (E : Finset S) : b ∉ E.map emb := fun hmem ↦ by
      rcases Finset.mem_map.mp hmem with ⟨⟨_, hx⟩, _, rfl⟩; exact hb hx
    let Ψ : {E : Finset S // E.card = n + 1} → Finset S := fun ⟨E, hE⟩ ↦
      (Φ ⟨insert b (E.map emb), by
        rw [Finset.card_insert_of_notMem (hbnot E), Finset.card_map, hE]⟩).preimage
        Subtype.val Subtype.val_injective.injOn
    obtain ⟨B, hBcard, hBfree⟩ := ih hScard.ge Ψ
    let A : Finset I := insert b (B.map emb)
    have hAcard : A.card = n + 3 := by
      rw [Finset.card_insert_of_notMem (hbnot B), Finset.card_map, hBcard]
    refine ⟨A, hAcard, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · intro hmem; rw [show (⟨A.erase x, _⟩ : {F : Finset I // F.card = n + 2}) =
          ⟨B.map emb, by rw [Finset.card_map, hBcard]⟩ from
          Subtype.ext (Finset.erase_insert (hbnot B))] at hmem
      exact hb (hSclosed (B.map emb) (by rw [Finset.card_map, hBcard])
        (fun z hz ↦ by rcases Finset.mem_map.mp hz with ⟨⟨_, hw⟩, _, rfl⟩; exact hw)
        (Finset.mem_coe.mpr hmem))
    · rcases Finset.mem_map.mp hxB with ⟨⟨y, hyS⟩, hyB, rfl⟩
      have hne_yb : y ≠ b := fun h ↦ hb (h ▸ hyS)
      have herase : A.erase y = insert b ((B.erase ⟨y, hyS⟩).map emb) := by
        ext z; simp only [A, Finset.mem_erase, Finset.mem_insert, Finset.mem_map, emb,
          Function.Embedding.coeFn_mk]
        exact ⟨by rintro ⟨hzy, rfl | ⟨⟨w, hw⟩, hwB, rfl⟩⟩; exacts [Or.inl rfl,
            Or.inr ⟨⟨w, hw⟩, ⟨fun h ↦ hzy (congrArg Subtype.val h), hwB⟩, rfl⟩],
          by rintro (rfl | ⟨⟨w, hw⟩, ⟨hwne, hwB⟩, rfl⟩); exacts [⟨hne_yb.symm, Or.inl rfl⟩,
            ⟨fun h ↦ hwne (Subtype.ext h), Or.inr ⟨⟨w, hw⟩, hwB, rfl⟩⟩]⟩
      intro hmem; apply hBfree ⟨y, hyS⟩ hyB
      have hBec : (B.erase ⟨y, hyS⟩).card = n + 1 := by
        rw [Finset.card_erase_of_mem hyB, hBcard]; rfl
      rw [show Ψ ⟨B.erase ⟨y, hyS⟩, hBec⟩ = _ from rfl, Finset.mem_preimage,
        show (⟨insert b ((B.erase ⟨y, hyS⟩).map emb), _⟩ : {F : Finset I // F.card = n + 2}) =
          ⟨A.erase (emb ⟨y, hyS⟩), _⟩ from Subtype.ext herase.symm]
      exact hmem

end Kuratowski

/-! ### 2. Goblot's Bar-Cochain Vanishing Theorem and Directed-Colimit Bounds -/

section GoblotBar

universe u v

namespace Order

/-- A `p`-simplex in a preorder `I` is a monotone chain `Fin (p + 1) →o I`. -/
abbrev BarSimplex (I : Type u) [Preorder I] (p : ℕ) : Type u := Fin (p + 1) →o I

/-- The `j`-th face map deleting index `j : Fin (p + 2)` from a `(p + 1)`-simplex. -/
def barFace {I : Type u} [Preorder I] {p : ℕ} (j : Fin (p + 2))
    (σ : BarSimplex I (p + 1)) : BarSimplex I p :=
  σ.comp ⟨Fin.succAbove j, (Fin.strictMono_succAbove j).monotone⟩

/-- Definitional expansion of `Order.barFace`. -/
lemma barFace_def {I : Type u} [Preorder I] {p : ℕ} (j : Fin (p + 2))
    (σ : BarSimplex I (p + 1)) :
    barFace j σ = σ.comp ⟨Fin.succAbove j, (Fin.strictMono_succAbove j).monotone⟩ := rfl

/-- Pointwise evaluation of `Order.barFace`. -/
@[simp, grind =]
lemma barFace_apply {I : Type u} [Preorder I] {p : ℕ} (j : Fin (p + 2))
    (σ : BarSimplex I (p + 1)) (k : Fin (p + 1)) : barFace j σ k = σ (j.succAbove k) := rfl

private lemma barFace_barFace {I : Type u} [Preorder I] {p : ℕ}
    (i j : Fin (p + 2)) (hij : i ≤ j) (σ : BarSimplex I (p + 2)) :
    barFace i (barFace j.succ σ) = barFace j (barFace i.castSucc σ) := by
  ext k; simp only [barFace_apply]; congr 1; apply Fin.ext
  by_cases h1 : k.castSucc < i
  · have h2 : k.castSucc < j := lt_of_lt_of_le h1 hij
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] at h2 ⊢; omega),
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] at h1 ⊢; omega)]
  · push Not at h1; rw [Fin.succAbove_of_le_castSucc _ _ h1]
    by_cases h2 : k.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ h2,
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] at h2 ⊢; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] at h1 ⊢; omega)]; rfl
    · push Not at h2
      rw [Fin.succAbove_of_le_castSucc _ _ h2,
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] at h2 ⊢; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] at h1 ⊢; omega)]

private def barCone {I : Type u} [Preorder I] {q : ℕ} (σ : BarSimplex I q) (t : I)
    (hσ : σ (Fin.last q) ≤ t) : BarSimplex I (q + 1) :=
  let coneFun : Fin (q + 2) → I := Fin.cases (σ 0) fun k ↦ Fin.lastCases t (fun j ↦ σ j.succ) k
  ⟨coneFun, fun a b hab ↦ by
    have hle_t (k : Fin (q + 1)) : σ k ≤ t := (σ.monotone (Fin.le_last k)).trans hσ
    have hcf_last : coneFun (Fin.last q).succ = t := by
      dsimp only [coneFun]; rw [Fin.cases_succ, Fin.lastCases_last]
    have hcf_succ (j : Fin q) : coneFun j.castSucc.succ = σ j.succ := by
      dsimp only [coneFun]; rw [Fin.cases_succ, Fin.lastCases_castSucc]
    refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
    · refine Fin.cases (fun _ ↦ le_rfl) (fun b' _ ↦ Fin.lastCases ?_ (fun j ↦ ?_) b') b hab
      · rw [hcf_last]; exact hle_t 0
      · rw [hcf_succ]; exact σ.monotone (Fin.zero_le j.succ)
    · refine Fin.cases (fun h ↦ absurd h (not_le.mpr (Fin.succ_pos a'))) (fun b' h ↦ ?_) b hab
      refine Fin.lastCases (fun b' h'' ↦ Fin.lastCases (fun _ ↦ le_rfl)
        (fun j h''' ↦ absurd h''' (not_le.mpr j.castSucc_lt_last)) b' h'')
        (fun i b' h'' ↦ Fin.lastCases (fun _ ↦ by rw [hcf_succ, hcf_last]; exact hle_t i.succ)
          (fun j h''' ↦ by
            rw [hcf_succ, hcf_succ]
            exact σ.monotone (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mp h''')))
          b' h'') a' b' (Fin.succ_le_succ_iff.mp h)⟩

private lemma barCone_castSucc {I : Type u} [Preorder I] {q : ℕ} (σ : BarSimplex I q) (t : I)
    (hσ : σ (Fin.last q) ≤ t) (k : Fin (q + 1)) : (barCone σ t hσ).toFun k.castSucc = σ.toFun k :=
  Fin.cases rfl (fun k' ↦ by
    change Fin.cases (σ 0) (fun m ↦ Fin.lastCases t (fun j ↦ σ j.succ) m) k'.succ.castSucc =
      σ k'.succ
    rw [Fin.castSucc_succ, Fin.cases_succ, Fin.lastCases_castSucc]) k

private lemma barCone_zero {I : Type u} [Preorder I] {q : ℕ} (σ : BarSimplex I q) (t : I)
    (hσ : σ (Fin.last q) ≤ t) : barCone σ t hσ 0 = σ 0 := rfl

private lemma barCone_one {I : Type u} [Preorder I] {q : ℕ} (σ : BarSimplex I (q + 1)) (t : I)
    (hσ : σ (Fin.last (q + 1)) ≤ t) : barCone σ t hσ 1 = σ 1 := barCone_castSucc σ t hσ 1

private lemma barCone_last {I : Type u} [Preorder I] {q : ℕ} (σ : BarSimplex I q) (t : I)
    (hσ : σ (Fin.last q) ≤ t) : (barCone σ t hσ).toFun (Fin.last (q + 1)) = t := by
  change Fin.cases (σ 0) (fun m ↦ Fin.lastCases t (fun j ↦ σ j.succ) m) (Fin.last (q + 1)) = t
  rw [show Fin.last (q + 1) = (Fin.last q).succ from Fin.ext rfl, Fin.cases_succ,
    Fin.lastCases_last]

private lemma barFace_last_barCone {I : Type u} [Preorder I] {q : ℕ} (σ : BarSimplex I (q + 1))
    (t : I) (hσ : σ (Fin.last (q + 1)) ≤ t) : barFace (Fin.last (q + 2)) (barCone σ t hσ) = σ :=
  OrderHom.ext _ _ <| funext fun k ↦ by
    change (barCone σ t hσ).toFun ((Fin.last (q + 2)).succAbove k) = σ.toFun k
    rw [Fin.succAbove_last, barCone_castSucc]

private lemma barMono {I : Type u} [Preorder I] {p : ℕ} (σ : BarSimplex I p)
    {a b : Fin (p + 1)} (h : a ≤ b) : σ a ≤ σ b := σ.monotone h

private lemma barFace_castSucc_barCone {I : Type u} [Preorder I] {q : ℕ} (j : Fin (q + 2))
    (σ : BarSimplex I (q + 1)) (t : I) (hσ : σ (Fin.last (q + 1)) ≤ t)
    (hf : barFace j σ (Fin.last q) ≤ t) :
    barFace j.castSucc (barCone σ t hσ) = barCone (barFace j σ) t hf :=
  OrderHom.ext _ _ <| funext fun k ↦ Fin.lastCases
    (by
      change (barCone σ t hσ).toFun (j.castSucc.succAbove (Fin.last (q + 1))) =
        (barCone (barFace j σ) t hf).toFun (Fin.last (q + 1))
      rw [show j.castSucc.succAbove (Fin.last (q + 1)) = Fin.last (q + 2) from
        Fin.ext (by rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl),
        barCone_last, barCone_last])
    (fun k' ↦ by
      change (barCone σ t hσ).toFun (j.castSucc.succAbove k'.castSucc) =
        (barCone (barFace j σ) t hf).toFun k'.castSucc
      rw [show j.castSucc.succAbove k'.castSucc = (j.succAbove k').castSucc from
        Fin.ext (by
          by_cases hkj : k'.castSucc < j
          · rw [Fin.succAbove_of_castSucc_lt _ _ hkj,
              Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hkj)]
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hkj),
              Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.mp hkj)]; rfl),
        barCone_castSucc, barCone_castSucc]; rfl) k

/-- A `p`-cochain on a preorder `I` with values in a contravariant diagram `A` of abelian groups. -/
abbrev BarCochain {I : Type u} [Preorder I] (A : I → Type v) (p : ℕ) : Type max u v :=
  ∀ σ : BarSimplex I p, A (σ 0)

@[simp] lemma barFace_zero_zero {I : Type u} [Preorder I] {p : ℕ} (σ : BarSimplex I (p + 1)) :
    (barFace 0 σ) 0 = σ 1 := rfl

lemma barFace_succ_zero {I : Type u} [Preorder I] {p : ℕ} (j : Fin (p + 1))
    (σ : BarSimplex I (p + 1)) : (barFace j.succ σ) 0 = σ 0 := by
  simp [barFace_apply, Fin.succAbove]

private lemma cast_A_sub {I : Type u} {A : I → Type v} [∀ i, AddCommGroup (A i)] {a b : I}
    (h : a = b) (x y : A a) :
    cast (congrArg A h) (x - y) = cast (congrArg A h) x - cast (congrArg A h) y := by subst h; rfl

private lemma cast_A_zsmul {I : Type u} {A : I → Type v} [∀ i, AddCommGroup (A i)] {a b : I}
    (h : a = b) (n : ℤ) (x : A a) :
    cast (congrArg A h) (n • x) = n • cast (congrArg A h) x := by subst h; rfl

private lemma cast_A_add {I : Type u} {A : I → Type v} [∀ i, AddCommGroup (A i)] {a b : I}
    (h : a = b) (x y : A a) :
    cast (congrArg A h) (x + y) = cast (congrArg A h) x + cast (congrArg A h) y := by subst h; rfl

private lemma cast_A_sum {I : Type u} {A : I → Type v} [∀ i, AddCommGroup (A i)] {a b : I}
    (h : a = b) {ι : Type*} (s : Finset ι) (f : ι → A a) :
    cast (congrArg A h) (∑ i ∈ s, f i) = ∑ i ∈ s, cast (congrArg A h) (f i) := by subst h; rfl

private lemma cast_A_cast {I : Type u} {A : I → Type v} {a b c : I} (h1 : a = b) (h2 : b = c)
    (x : A a) : cast (congrArg A h2) (cast (congrArg A h1) x) =
      cast (congrArg A (h1.trans h2)) x := by subst h1 h2; rfl

private lemma cast_barCochain_eq {I : Type u} [Preorder I] {A : I → Type v} {p : ℕ}
    (c : BarCochain A p) {σ τ : BarSimplex I p} {a : I} (h : σ = τ) (hσ : σ 0 = a) (hτ : τ 0 = a) :
    cast (congrArg A hσ) (c σ) = cast (congrArg A hτ) (c τ) := by subst h; rfl

/-- The bar coboundary `d^p : BarCochain A p → BarCochain A (p + 1)` of a contravariant diagram
`(A, ρ)` of abelian groups over a preorder `I`. -/
def barCoboundary {I : Type u} [Preorder I] {A : I → Type v} [∀ i, AddCommGroup (A i)]
    (ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i) {p : ℕ} (c : BarCochain A p) : BarCochain A (p + 1) :=
  fun σ ↦
    ρ (σ.monotone (Fin.zero_le 1)) (cast (congrArg A (barFace_zero_zero σ)) (c (barFace 0 σ))) +
      ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 1)) •
        cast (congrArg A (barFace_succ_zero j σ)) (c (barFace j.succ σ))

/-- Definitional expansion of `Order.barCoboundary`. -/
lemma barCoboundary_def {I : Type u} [Preorder I] {A : I → Type v} [∀ i, AddCommGroup (A i)]
    (ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i) {p : ℕ} (c : BarCochain A p) (σ : BarSimplex I (p + 1)) :
    barCoboundary ρ c σ =
      ρ (σ.monotone (Fin.zero_le 1)) (cast (congrArg A (barFace_zero_zero σ)) (c (barFace 0 σ))) +
        ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 1)) •
          cast (congrArg A (barFace_succ_zero j σ)) (c (barFace j.succ σ)) := rfl

private lemma barCoboundary_sub {I : Type u} [Preorder I] {A : I → Type v} [∀ i, AddCommGroup (A i)]
    (ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i) {p : ℕ} (c₁ c₂ : BarCochain A p) :
    barCoboundary ρ (c₁ - c₂) = barCoboundary ρ c₁ - barCoboundary ρ c₂ := by
  funext σ; simp only [barCoboundary_def, Pi.sub_apply]
  rw [cast_A_sub (barFace_zero_zero σ), map_sub]
  have hsum : (∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 1)) •
        cast (congrArg A (barFace_succ_zero j σ))
          (c₁ (barFace j.succ σ) - c₂ (barFace j.succ σ))) =
      ∑ j : Fin (p + 1), (((-1 : ℤ) ^ (j.val + 1)) •
        cast (congrArg A (barFace_succ_zero j σ)) (c₁ (barFace j.succ σ)) -
        ((-1 : ℤ) ^ (j.val + 1)) •
        cast (congrArg A (barFace_succ_zero j σ)) (c₂ (barFace j.succ σ))) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [cast_A_sub (barFace_succ_zero j σ), smul_sub]
  rw [hsum, Finset.sum_sub_distrib]; abel

/-- The bar coboundary squares to zero: `d^{p+1} ∘ d^p = 0`. -/
theorem barCoboundary_barCoboundary {I : Type u} [Preorder I] {A : I → Type v}
    [∀ i, AddCommGroup (A i)] {ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i}
    (hρ_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A k),
      ρ hij (ρ hjk x) = ρ (hij.trans hjk) x)
    {p : ℕ} (c : BarCochain A p) : barCoboundary ρ (barCoboundary ρ c) = 0 := by
  funext σ; have h012 : (barFace 0 (barFace 0 σ)) 0 = σ 2 := rfl
  let t00 := ρ (σ.monotone (Fin.zero_le 2)) (cast (congrArg A h012) (c (barFace 0 (barFace 0 σ))))
  let t0s (j : Fin (p + 1)) := ρ (σ.monotone (Fin.zero_le 1))
    (cast (congrArg A ((barFace_succ_zero j (barFace 0 σ)).trans (barFace_zero_zero σ)))
      (c (barFace j.succ (barFace 0 σ))))
  have hterm0 : ρ (σ.monotone (Fin.zero_le 1))
        (cast (congrArg A (barFace_zero_zero σ)) (barCoboundary ρ c (barFace 0 σ))) =
      t00 + ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 1)) • t0s j := by
    have h12 : (barFace 0 σ) 1 = σ 2 := rfl
    have hρ2 : ∀ {b c' : I} (hb : b = σ 1) (hc : c' = σ 2) (h01 : σ 0 ≤ b) (h12' : b ≤ c')
        (u : A c'), ρ (σ.monotone (Fin.zero_le 1)) (cast (congrArg A hb) (ρ h12' u)) =
          ρ (σ.monotone (Fin.zero_le 2)) (cast (congrArg A hc) u) := by
      rintro _ _ rfl rfl h01 h12' u; exact hρ_comp h01 h12' u
    rw [barCoboundary_def, cast_A_add (barFace_zero_zero σ), map_add,
      cast_A_sum (barFace_zero_zero σ), map_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ by
      rw [cast_A_zsmul (barFace_zero_zero σ), map_zsmul,
        cast_A_cast (barFace_succ_zero j (barFace 0 σ)) (barFace_zero_zero σ)])
    rw [hρ2 (barFace_zero_zero σ) h12 (σ.monotone (Fin.zero_le 1))
      ((barFace 0 σ).monotone (Fin.zero_le 1)), cast_A_cast (barFace_zero_zero (barFace 0 σ)) h12]
  let F (i : Fin (p + 2)) (j : Fin (p + 1)) : A (σ 0) := ((-1 : ℤ) ^ (i.val + 1 + (j.val + 1))) •
    cast (congrArg A ((barFace_succ_zero j (barFace i.succ σ)).trans (barFace_succ_zero i σ)))
      (c (barFace j.succ (barFace i.succ σ)))
  let R1 (i : Fin (p + 2)) : A (σ 0) := ((-1 : ℤ) ^ (i.val + 1)) •
    cast (congrArg A (barFace_succ_zero i σ)) (ρ ((barFace i.succ σ).monotone (Fin.zero_le 1))
      (cast (congrArg A (barFace_zero_zero (barFace i.succ σ)))
        (c (barFace 0 (barFace i.succ σ)))))
  have hterm1 : (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i.val + 1)) •
        cast (congrArg A (barFace_succ_zero i σ)) (barCoboundary ρ c (barFace i.succ σ))) =
      (∑ i : Fin (p + 2), R1 i) + ∑ i : Fin (p + 2), ∑ j : Fin (p + 1), F i j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [barCoboundary_def, cast_A_add (barFace_succ_zero i σ), smul_add]; congr 1
    rw [cast_A_sum (barFace_succ_zero i σ), Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [cast_A_zsmul (barFace_succ_zero i σ), ← mul_zsmul, ← pow_add,
        cast_A_cast (barFace_succ_zero j (barFace i.succ σ)) (barFace_succ_zero i σ)]
  have hsplit_rho : ∑ i : Fin (p + 2), R1 i =
      (-1 : ℤ) • t00 + ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 2)) • t0s j := by
    rw [Fin.sum_univ_succ]; refine congrArg₂ (· + ·) (congrArg ((-1 : ℤ) • ·) ?_) ?_
    · have hρ0 : ∀ {a b : I} (ha : a = σ 0) (hb : b = σ 2) (h1 : a ≤ b) (h2 : σ 0 ≤ σ 2)
          (u : A b), cast (congrArg A ha) (ρ h1 u) = ρ h2 (cast (congrArg A hb) u) := by
        rintro _ _ rfl rfl _ _ _; rfl
      have hb1 : (barFace (0 : Fin (p + 2)).succ σ) 1 = σ 2 := rfl
      rw [hρ0 (barFace_succ_zero 0 σ) hb1
          ((barFace (0 : Fin (p + 2)).succ σ).monotone (Fin.zero_le 1))
          (σ.monotone (Fin.zero_le 2)),
        congrArg (ρ (σ.monotone (Fin.zero_le 2)))
          (cast_A_cast (barFace_zero_zero (barFace (0 : Fin (p + 2)).succ σ)) hb1
            (c (barFace 0 (barFace (0 : Fin (p + 2)).succ σ))))]
      exact congrArg (ρ (σ.monotone (Fin.zero_le 2)))
        (cast_barCochain_eq c (barFace_barFace 0 0 le_rfl σ)
          ((barFace_zero_zero (barFace (0 : Fin (p + 2)).succ σ)).trans hb1) h012)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [R1]; simp only [Fin.val_succ]; congr 1
      have hρj : ∀ {a b : I} (ha : a = σ 0) (hb : b = σ 1) (h1 : a ≤ b) (h2 : σ 0 ≤ σ 1)
          (u : A b), cast (congrArg A ha) (ρ h1 u) = ρ h2 (cast (congrArg A hb) u) := by
        rintro _ _ rfl rfl _ _ _; rfl
      have hbj : (barFace j.succ.succ σ) 1 = σ 1 := by
        rw [barFace_apply, Fin.succAbove_of_castSucc_lt _ _
          (show (1 : Fin (p + 2)).castSucc < j.succ.succ by
            rw [Fin.lt_def, Fin.val_castSucc, Fin.val_one, Fin.val_succ, Fin.val_succ]; omega)]; rfl
      rw [hρj (barFace_succ_zero j.succ σ) hbj
          ((barFace j.succ.succ σ).monotone (Fin.zero_le 1)) (σ.monotone (Fin.zero_le 1)),
        congrArg (ρ (σ.monotone (Fin.zero_le 1)))
          (cast_A_cast (barFace_zero_zero (barFace j.succ.succ σ)) hbj
            (c (barFace 0 (barFace j.succ.succ σ))))]
      exact congrArg (ρ (σ.monotone (Fin.zero_le 1)))
        (cast_barCochain_eq c (barFace_barFace 0 j.succ (Fin.zero_le _) σ)
          ((barFace_zero_zero (barFace j.succ.succ σ)).trans hbj)
          ((barFace_succ_zero j (barFace 0 σ)).trans (barFace_zero_zero σ)))
  have hcancel1 : (t00 + ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 1)) • t0s j) +
      ((-1 : ℤ) • t00 + ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 2)) • t0s j) = 0 := by
    have hsum : (∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 1)) • t0s j) +
        ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 2)) • t0s j = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← add_zsmul, show (-1 : ℤ) ^ (j.val + 1) + (-1 : ℤ) ^ (j.val + 2) = 0 by ring, zero_zsmul]
    calc _ = (t00 + (-1 : ℤ) • t00) + ((∑ j, ((-1 : ℤ) ^ (j.val + 1)) • t0s j) +
          ∑ j, ((-1 : ℤ) ^ (j.val + 2)) • t0s j) := by abel
      _ = 0 := by rw [neg_one_zsmul, add_neg_cancel, hsum, add_zero]
  have hdouble : ∑ i : Fin (p + 2), ∑ j : Fin (p + 1), F i j = 0 := by
    have hpair (i j : Fin (p + 1)) (hij : i ≤ j) : F j.succ i + F i.castSucc j = 0 := by
      have hf : barFace i.succ (barFace j.succ.succ σ) =
          barFace j.succ (barFace i.castSucc.succ σ) := by
        simpa only [Fin.castSucc_succ] using barFace_barFace i.succ j.succ
          (Fin.succ_le_succ_iff.mpr hij) σ
      dsimp only [F]
      rw [cast_barCochain_eq c hf
          ((barFace_succ_zero i (barFace j.succ.succ σ)).trans (barFace_succ_zero j.succ σ))
          ((barFace_succ_zero j (barFace i.castSucc.succ σ)).trans
            (barFace_succ_zero i.castSucc σ)),
        ← add_zsmul,
        show j.succ.val + 1 + (i.val + 1) = (i.castSucc.val + 1 + (j.val + 1)) + 1 by simp; omega,
        pow_succ, mul_neg_one, neg_add_cancel, zero_zsmul]
    rw [Finset.sum_sigma' Finset.univ fun _ ↦ Finset.univ]
    let sLe : Finset ((_ : Fin (p + 2)) × Fin (p + 1)) :=
      Finset.univ.filter fun q ↦ q.1 ≤ q.2.castSucc
    let sGt : Finset ((_ : Fin (p + 2)) × Fin (p + 1)) :=
      Finset.univ.filter fun q ↦ ¬ q.1 ≤ q.2.castSucc
    rw [show (Finset.univ.sigma fun _ : Fin (p + 2) ↦ (Finset.univ : Finset (Fin (p + 1)))) =
        Finset.univ from rfl, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : (_ : Fin (p + 2)) × Fin (p + 1) ↦ q.1 ≤ q.2.castSucc)]
    have hbij : ∑ q ∈ sGt, F q.1 q.2 = ∑ q ∈ sLe, -F q.1 q.2 := by
      refine Finset.sum_nbij' (fun q ↦ ⟨q.2.castSucc, ⟨q.1.val - 1, by have := q.1.isLt; omega⟩⟩)
        (fun q ↦ ⟨q.2.succ, ⟨min q.1.val p, by omega⟩⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hq; simp only [sGt, sLe, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, Fin.le_def, Fin.val_castSucc] at hq ⊢; have : b.val < a.val := hq; omega
      · rintro ⟨a, b⟩ hq; simp only [sGt, sLe, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hq ⊢
        change min a.val p < b.val + 1; have := b.isLt; omega
      · rintro ⟨a, b⟩ hq; simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          Fin.lt_def, Fin.val_castSucc] at hq; have := b.isLt; have := a.isLt
        exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))
      · rintro ⟨a, b⟩ hq; simp only [sLe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
          Fin.val_castSucc] at hq; have := b.isLt
        exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext rfl))
      · rintro ⟨a, b⟩ hq; simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          Fin.lt_def, Fin.val_castSucc] at hq
        let a' : Fin (p + 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
        have hsum := hpair b a' (by simp only [Fin.le_def, a']; omega)
        rw [show a'.succ = a from Fin.ext (by dsimp [a']; omega)] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
    change ∑ q ∈ sLe, F q.1 q.2 + ∑ q ∈ sGt, F q.1 q.2 = 0
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  change ρ (σ.monotone (Fin.zero_le 1))
      (cast (congrArg A (barFace_zero_zero σ)) (barCoboundary ρ c (barFace 0 σ))) +
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i.val + 1)) •
        cast (congrArg A (barFace_succ_zero i σ)) (barCoboundary ρ c (barFace i.succ σ)) = 0
  rw [hterm0, hterm1, hsplit_rho, ← add_assoc, hcancel1, zero_add, hdouble]

private lemma bar_cohomology_vanishing_of_top {I : Type u} [Preorder I]
    {A : I → Type v} [∀ i, AddCommGroup (A i)] {ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i}
    {t : I} (ht : ∀ i : I, i ≤ t) {p : ℕ}
    (x : BarCochain A (p + 1)) (hx : barCoboundary ρ x = 0) :
    ∃ y : BarCochain A p, barCoboundary ρ y = x := by
  let cone {q : ℕ} (σ : BarSimplex I q) : BarSimplex I (q + 1) := barCone σ t (ht _)
  let y : BarCochain A p := fun τ ↦
    ((-1 : ℤ) ^ (p + 1)) • cast (congrArg A (barCone_zero τ t (ht _))) (x (cone τ))
  refine ⟨y, funext fun σ ↦ ?_⟩
  have hcone_0 : cone σ 0 = σ 0 := barCone_zero σ t (ht _)
  have hcone_1 : cone σ 1 = σ 1 := barCone_one σ t (ht _)
  have h0 := congrArg (cast (congrArg A hcone_0)) (congrFun hx (cone σ))
  rw [barCoboundary_def, Fin.sum_univ_castSucc, cast_A_add hcone_0, cast_A_add hcone_0,
    cast_A_sum hcone_0] at h0
  change _ = (0 : A (σ 0)) at h0
  have hρeq : ∀ {a b : I} (ha : a = σ 0) (hb : b = σ 1) (h1 : a ≤ b) (h2 : σ 0 ≤ σ 1)
      (u : A b), cast (congrArg A ha) (ρ h1 u) = ρ h2 (cast (congrArg A hb) u) := by
    rintro _ _ rfl rfl _ _ _; rfl
  have ht0 : cast (congrArg A hcone_0) (ρ ((cone σ).monotone (Fin.zero_le 1))
        (cast (congrArg A (barFace_zero_zero (cone σ))) (x (barFace 0 (cone σ))))) =
      ρ (σ.monotone (Fin.zero_le 1)) (cast (congrArg A
        ((barCone_zero (barFace 0 σ) t (ht _)).trans (barFace_zero_zero σ)))
          (x (cone (barFace 0 σ)))) := by
    rw [hρeq hcone_0 hcone_1 ((cone σ).monotone (Fin.zero_le 1)) (σ.monotone (Fin.zero_le 1)),
      cast_A_cast (barFace_zero_zero (cone σ)) hcone_1]
    exact congrArg (ρ (σ.monotone (Fin.zero_le 1)))
      (cast_barCochain_eq x
        (by simpa only [Fin.castSucc_zero] using barFace_castSucc_barCone 0 σ t (ht _) (ht _))
        ((barFace_zero_zero (cone σ)).trans hcone_1)
        ((barCone_zero (barFace 0 σ) t (ht _)).trans (barFace_zero_zero σ)))
  have hts (j : Fin (p + 1)) :
      cast (congrArg A hcone_0) (((-1 : ℤ) ^ (j.castSucc.val + 1)) •
          cast (congrArg A (barFace_succ_zero j.castSucc (cone σ)))
            (x (barFace j.castSucc.succ (cone σ)))) =
        ((-1 : ℤ) ^ (j.val + 1)) • cast (congrArg A
          ((barCone_zero (barFace j.succ σ) t (ht _)).trans (barFace_succ_zero j σ)))
            (x (cone (barFace j.succ σ))) := by
    rw [cast_A_zsmul hcone_0, cast_A_cast (barFace_succ_zero j.castSucc (cone σ)) hcone_0]
    exact congrArg (((-1 : ℤ) ^ (j.val + 1)) • ·) (cast_barCochain_eq x
      (by simpa only [Fin.castSucc_succ] using barFace_castSucc_barCone j.succ σ t (ht _) (ht _))
      ((barFace_succ_zero j.castSucc (cone σ)).trans hcone_0)
      ((barCone_zero (barFace j.succ σ) t (ht _)).trans (barFace_succ_zero j σ)))
  have htlast : cast (congrArg A hcone_0) (((-1 : ℤ) ^ ((Fin.last (p + 1)).val + 1)) •
        cast (congrArg A (barFace_succ_zero (Fin.last (p + 1)) (cone σ)))
          (x (barFace (Fin.last (p + 1)).succ (cone σ)))) = ((-1 : ℤ) ^ (p + 2)) • x σ := by
    rw [cast_A_zsmul hcone_0, cast_A_cast (barFace_succ_zero (Fin.last (p + 1)) (cone σ)) hcone_0,
      Fin.val_last]
    exact congrArg _ (cast_barCochain_eq x
      (by simpa only [Fin.succ_last] using barFace_last_barCone σ t (ht _))
      ((barFace_succ_zero (Fin.last (p + 1)) (cone σ)).trans hcone_0) rfl)
  rw [ht0, htlast] at h0; simp_rw [hts] at h0
  have hmul := congrArg (fun z : A (σ 0) ↦ ((-1 : ℤ) ^ (p + 1)) • z) h0
  simp only [smul_add, Finset.smul_sum, smul_zero, ← mul_zsmul, ← pow_add] at hmul
  have hsign : ((-1 : ℤ) ^ (p + 1 + (p + 2))) • x σ = -(x σ) := by
    rw [show (-1 : ℤ) ^ (p + 1 + (p + 2)) = (-1) ^ (2 * (p + 1) + 1) by ring_nf, pow_succ, pow_mul]
    norm_num
  rw [← add_assoc, hsign, add_neg_eq_zero] at hmul
  rw [barCoboundary_def]; dsimp only [y]
  rw [cast_A_zsmul (barFace_zero_zero σ), map_zsmul, congrArg (ρ (σ.monotone (Fin.zero_le 1)))
    (cast_A_cast (barCone_zero (barFace 0 σ) t (ht _)) (barFace_zero_zero σ)
      (x (cone (barFace 0 σ))))]
  have hsum : (∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 1)) •
        cast (congrArg A (barFace_succ_zero j σ))
          (((-1 : ℤ) ^ (p + 1)) • cast (congrArg A (barCone_zero (barFace j.succ σ) t (ht _)))
            (x (cone (barFace j.succ σ))))) =
      ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (p + 1 + (j.val + 1))) •
        cast (congrArg A
          ((barCone_zero (barFace j.succ σ) t (ht _)).trans (barFace_succ_zero j σ)))
            (x (cone (barFace j.succ σ))) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [cast_A_zsmul (barFace_succ_zero j σ), ← mul_zsmul, ← pow_add, add_comm (j.val + 1),
        cast_A_cast (barCone_zero (barFace j.succ σ) t (ht _)) (barFace_succ_zero j σ)]
  rw [hsum]
  exact hmul

private def barRestrict {I : Type u} [Preorder I] {A : I → Type v} {S T : Set I} (hST : S ⊆ T)
    {p : ℕ} (c : BarCochain (fun x : T ↦ A x.val) p) : BarCochain (fun x : S ↦ A x.val) p :=
  fun σ ↦ c ⟨fun k ↦ ⟨(σ k).val, hST (σ k).property⟩, fun _ _ h ↦ σ.monotone h⟩

private noncomputable def barExtendZero {I : Type u} [Preorder I]
    {A : I → Type v} [∀ i, AddCommGroup (A i)] {S T : Set I} {p : ℕ}
    (c : BarCochain (fun x : S ↦ A x.val) p) : BarCochain (fun x : T ↦ A x.val) p := by
  classical
  exact fun σ ↦ if h : ∀ k : Fin (p + 1), (σ k).val ∈ S then
    c ⟨fun k ↦ ⟨(σ k).val, h k⟩, fun _ _ hab ↦ σ.monotone hab⟩ else 0

private lemma barRestrict_barExtendZero {I : Type u} [Preorder I]
    {A : I → Type v} [∀ i, AddCommGroup (A i)] {S T : Set I} (hST : S ⊆ T) {p : ℕ}
    (c : BarCochain (fun x : S ↦ A x.val) p) :
    barRestrict hST (barExtendZero (T := T) c) = c := by
  classical
  funext σ
  change (if h : ∀ k : Fin (p + 1), (σ k).val ∈ S then
      c ⟨fun k ↦ ⟨(σ k).val, h k⟩, fun _ _ hab ↦ σ.monotone hab⟩ else 0) = c σ
  split_ifs with h; exacts [rfl, absurd (fun k ↦ (σ k).property) h]

private lemma bar_cohomology_vanishing_of_smooth_union {I : Type u} [Preorder I]
    {A : I → Type v} [∀ i, AddCommGroup (A i)] {ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i}
    (hρ_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A k),
      ρ hij (ρ hjk x) = ρ (hij.trans hjk) x)
    {κ : Ordinal.{u}} (S : Ordinal.{u} → Set I) (hS_mono : Monotone S)
    (hS_lim : ∀ ⦃α : Ordinal.{u}⦄, α < κ → Order.IsSuccLimit α → S α = ⋃ β < α, S β)
    (hS_cover : ∀ i : I, ∃ α < κ, i ∈ S α) {p : ℕ}
    (hHp : ∀ α < κ, ∀ z : BarCochain (fun x : S α ↦ A x.val) (p + 1),
      barCoboundary (I := S α) (A := fun x : S α ↦ A x.val) (fun _ _ h ↦ ρ h) z = 0 →
      ∃ w, barCoboundary (I := S α) (A := fun x : S α ↦ A x.val) (fun _ _ h ↦ ρ h) w = z)
    (hHp1 : ∀ α < κ, ∀ z : BarCochain (fun x : S α ↦ A x.val) (p + 2),
      barCoboundary (I := S α) (A := fun x : S α ↦ A x.val) (fun _ _ h ↦ ρ h) z = 0 →
      ∃ w, barCoboundary (I := S α) (A := fun x : S α ↦ A x.val) (fun _ _ h ↦ ρ h) w = z)
    (x : BarCochain A (p + 2)) (hx : barCoboundary ρ x = 0) :
    ∃ y : BarCochain A (p + 1), barCoboundary ρ y = x := by
  classical
  let ρS (α : Ordinal.{u}) : ∀ ⦃a b : S α⦄, a ≤ b → A b.val →+ A a.val := fun _ _ h ↦ ρ h
  let xS (α : Ordinal.{u}) : BarCochain (fun z : S α ↦ A z.val) (p + 2) :=
    fun σ ↦ x ⟨fun k ↦ (σ k).val, fun _ _ h ↦ σ.monotone h⟩
  have hxS (α : Ordinal.{u}) : barCoboundary (ρS α) (xS α) = 0 := funext fun σ ↦
    congrFun hx ⟨fun k ↦ (σ k).val, fun _ _ h ↦ σ.monotone h⟩
  let liftSucc (α : Ordinal.{u}) (hα1 : α + 1 < κ)
      (yα : BarCochain (fun z : S α ↦ A z.val) (p + 1)) (hyα : barCoboundary (ρS α) yα = xS α) :
      { y1 : BarCochain (fun z : S (α + 1) ↦ A z.val) (p + 1) //
        barCoboundary (ρS (α + 1)) y1 = xS (α + 1) ∧
        barRestrict (hS_mono (Order.le_succ α)) y1 = yα } := by
    let y' := (hHp1 (α + 1) hα1 (xS (α + 1)) (hxS (α + 1))).choose
    have hy' : barCoboundary (ρS (α + 1)) y' = xS (α + 1) :=
      (hHp1 (α + 1) hα1 (xS (α + 1)) (hxS (α + 1))).choose_spec
    have hdiff : barCoboundary (ρS α) (barRestrict (hS_mono (Order.le_succ α)) y' - yα) = 0 := by
      rw [barCoboundary_sub]
      have hbr : barCoboundary (ρS α) (barRestrict (hS_mono (Order.le_succ α)) y') =
          barRestrict (hS_mono (Order.le_succ α)) (barCoboundary (ρS (α + 1)) y') := rfl
      rw [hbr, hy', hyα]; funext _; exact sub_self _
    let w := (hHp α ((Order.lt_succ α).trans hα1) _ hdiff).choose
    have hw : barCoboundary (ρS α) w = barRestrict (hS_mono (Order.le_succ α)) y' - yα :=
      (hHp α ((Order.lt_succ α).trans hα1) _ hdiff).choose_spec
    let wtilde := barExtendZero (T := S (α + 1)) w
    refine ⟨y' - barCoboundary (ρS (α + 1)) wtilde, ?_, funext fun σ ↦ ?_⟩
    · rw [barCoboundary_sub,
        barCoboundary_barCoboundary (ρ := ρS (α + 1)) (fun _ _ _ hij hjk v ↦ hρ_comp hij hjk v),
        sub_zero, hy']
    · have hbr : barRestrict (hS_mono (Order.le_succ α)) (barCoboundary (ρS (α + 1)) wtilde) =
          barCoboundary (ρS α) w :=
        congrArg (barCoboundary (ρS α)) (barRestrict_barExtendZero (hS_mono (Order.le_succ α)) w)
      change barRestrict (hS_mono (Order.le_succ α)) y' σ -
        barRestrict (hS_mono (Order.le_succ α)) (barCoboundary (ρS (α + 1)) wtilde) σ = yα σ
      rw [hbr, hw]; simp [Pi.sub_apply]
  have hsimplex_lim {α : Ordinal.{u}} (hα : α < κ) (hlim : Order.IsSuccLimit α) {q : ℕ}
      (σ : BarSimplex (S α) q) : ∃ β < α, ∀ k : Fin (q + 1), (σ k).val ∈ S β := by
    choose β hβ hmemβ using fun k : Fin (q + 1) ↦ by
      simpa only [Set.mem_iUnion, exists_prop] using (hS_lim hα hlim ▸ (σ k).property :
        (σ k).val ∈ ⋃ β < α, S β)
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin (q + 1))))
      Finset.univ_nonempty β
    exact ⟨Finset.univ.sup β, hk.symm ▸ hβ k, fun j ↦
      hS_mono (Finset.le_sup (f := β) (Finset.mem_univ j)) (hmemβ j)⟩
  let Y (α : Ordinal.{u}) : BarCochain (fun z : S α ↦ A z.val) (p + 1) :=
    Ordinal.limitRecOn α
      (if h0 : (0 : Ordinal.{u}) < κ then (hHp1 0 h0 (xS 0) (hxS 0)).choose else 0)
      (fun β yβ ↦ if hβ1 : β + 1 < κ then
        if hyβ : barCoboundary (ρS β) yβ = xS β then (liftSucc β hβ1 yβ hyβ).val else 0 else 0)
      (fun α hlim f ↦ if hα : α < κ then fun σ ↦
        f (hsimplex_lim hα hlim σ).choose (hsimplex_lim hα hlim σ).choose_spec.1
          ⟨fun k ↦ ⟨(σ k).val, (hsimplex_lim hα hlim σ).choose_spec.2 k⟩, fun _ _ h ↦ σ.monotone h⟩
        else 0)
  have hY (α : Ordinal.{u}) : α < κ → barCoboundary (ρS α) (Y α) = xS α ∧
      ∀ β, ∀ hβα : β ≤ α, barRestrict (hS_mono hβα) (Y α) = Y β := by
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro h0; have hY0 : Y 0 = (hHp1 0 h0 (xS 0) (hxS 0)).choose := by
        dsimp only [Y]; rw [Ordinal.limitRecOn_zero]; simp only [h0, dite_true]
      exact ⟨hY0 ▸ (hHp1 0 h0 (xS 0) (hxS 0)).choose_spec,
        fun β hβ0 ↦ by obtain rfl := nonpos_iff_eq_zero.mp hβ0; rfl⟩
    | add_one β ih =>
      intro hβ1; obtain ⟨hdβ, hcompβ⟩ := ih ((Order.lt_succ β).trans hβ1)
      have hYβ1 : Y (β + 1) = (liftSucc β hβ1 (Y β) hdβ).val := by
        dsimp only [Y]; rw [Ordinal.limitRecOn_add_one]
        change (if h : β + 1 < κ then
          if hy : barCoboundary (ρS β) (Y β) = xS β then (liftSucc β h (Y β) hy).val else 0
          else 0) = _; simp only [hβ1, hdβ, dite_true]; rfl
      refine ⟨hYβ1 ▸ (liftSucc β hβ1 (Y β) hdβ).property.1, fun γ hγ ↦ ?_⟩
      rcases eq_or_lt_of_le hγ with rfl | hγlt
      · rfl
      · have hγle : γ ≤ β := Order.le_of_lt_succ hγlt
        funext σ; rw [hYβ1]
        exact (congrFun (liftSucc β hβ1 (Y β) hdβ).property.2 ⟨fun k ↦ ⟨(σ k).val,
          hS_mono hγle (σ k).property⟩,
          fun _ _ h ↦ σ.monotone h⟩).trans (congrFun (hcompβ γ hγle) σ)
    | limit α hlim ih =>
      intro hα
      have hcompat_lt (β : Ordinal.{u}) (hβα : β < α) :
          barRestrict (hS_mono hβα.le) (Y α) = Y β := by
        funext σ
        let σ_in : BarSimplex (S α) (p + 1) :=
          ⟨fun k ↦ ⟨(σ k).val, hS_mono hβα.le (σ k).property⟩, fun _ _ h ↦ σ.monotone h⟩
        have hYα : Y α σ_in = Y (hsimplex_lim hα hlim σ_in).choose
            ⟨fun k ↦ ⟨(σ k).val, (hsimplex_lim hα hlim σ_in).choose_spec.2 k⟩,
              fun _ _ h ↦ σ.monotone h⟩ := by
          dsimp only [Y]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]; simp only [hα, dite_true]; rfl
        change Y α σ_in = Y β σ; rw [hYα]
        set β' := (hsimplex_lim hα hlim σ_in).choose
        have hβ'α : β' < α := (hsimplex_lim hα hlim σ_in).choose_spec.1
        rcases le_total β β' with hle | hle
        · exact congrFun ((ih β' hβ'α (hβ'α.trans hα)).2 β hle) σ
        · exact (congrFun ((ih β hβα (hβα.trans hα)).2 β' hle)
            ⟨fun k ↦ ⟨(σ k).val, (hsimplex_lim hα hlim σ_in).choose_spec.2 k⟩,
              fun _ _ h ↦ σ.monotone h⟩).symm
      refine ⟨funext fun σ ↦ ?_, fun β hβα ↦
        (eq_or_lt_of_le hβα).elim (fun h ↦ by subst h; rfl) (hcompat_lt β)⟩
      obtain ⟨β, hβα, hmem⟩ := hsimplex_lim hα hlim σ
      change barCoboundary (ρS β) (barRestrict (hS_mono hβα.le) (Y α))
        ⟨fun k ↦ ⟨(σ k).val, hmem k⟩, fun _ _ h ↦ σ.monotone h⟩ = xS α σ
      rw [hcompat_lt β hβα, (ih β hβα (hβα.trans hα)).1]; rfl
  have hsimplex_I {q : ℕ} (σ : BarSimplex I q) : ∃ α < κ, ∀ k : Fin (q + 1), σ k ∈ S α := by
    choose α hα hmemα using fun k ↦ hS_cover (σ k)
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin _)))
      Finset.univ_nonempty α
    exact ⟨Finset.univ.sup α, hk.symm ▸ hα k, fun j ↦
      hS_mono (Finset.le_sup (f := α) (Finset.mem_univ j)) (hmemα j)⟩
  let y : BarCochain A (p + 1) := fun σ ↦ Y (hsimplex_I σ).choose
    ⟨fun k ↦ ⟨σ k, (hsimplex_I σ).choose_spec.2 k⟩, fun _ _ h ↦ σ.monotone h⟩
  have hy_eq (α : Ordinal.{u}) (hα : α < κ) (σ : BarSimplex I (p + 1)) (hmem : ∀ k, σ k ∈ S α) :
      y σ = Y α ⟨fun k ↦ ⟨σ k, hmem k⟩, fun _ _ h ↦ σ.monotone h⟩ := by
    set α' := (hsimplex_I σ).choose; have hα' : α' < κ := (hsimplex_I σ).choose_spec.1
    rcases le_total α α' with hle | hle
    · exact congrFun ((hY α' hα').2 α hle) ⟨fun k ↦ ⟨σ k, hmem k⟩, fun _ _ h ↦ σ.monotone h⟩
    · exact (congrFun ((hY α hα).2 α' hle)
        ⟨fun k ↦ ⟨σ k, (hsimplex_I σ).choose_spec.2 k⟩, fun _ _ h ↦ σ.monotone h⟩).symm
  refine ⟨y, funext fun σ ↦ ?_⟩
  obtain ⟨α, hα, hmem⟩ := hsimplex_I σ
  let σα : BarSimplex (S α) (p + 2) := ⟨fun k ↦ ⟨σ k, hmem k⟩, fun _ _ h ↦ σ.monotone h⟩
  have hcb : barCoboundary ρ y σ = barCoboundary (ρS α) (Y α) σα := by
    simp only [barCoboundary_def]; refine congrArg₂ (· + ·) (congrArg _ ?_)
      (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)
    · change cast (congrArg A (barFace_zero_zero σ)) (y (barFace 0 σ)) =
        cast (congrArg (fun z : S α ↦ A z.val) (barFace_zero_zero σα)) (Y α (barFace 0 σα))
      rw [hy_eq α hα (barFace 0 σ) (fun k ↦ hmem _)]; rfl
    · change cast (congrArg A (barFace_succ_zero j σ)) (y (barFace j.succ σ)) =
        cast (congrArg (fun z : S α ↦ A z.val) (barFace_succ_zero j σα)) (Y α (barFace j.succ σα))
      rw [hy_eq α hα (barFace j.succ σ) (fun k ↦ hmem _)]; rfl
  rw [hcb, (hY α hα).1]; rfl

private lemma exists_smooth_directed_filtration {I : Type u} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] (m : ℕ) (hI : #I ≤ ℵ_ ((m + 1 : ℕ) : Ordinal.{u})) :
    ∃ S : Ordinal.{u} → Set I, (∀ α, (S α).Nonempty) ∧ (∀ α, DirectedOn (· ≤ ·) (S α)) ∧
      (∀ α < ω_ ((m + 1 : ℕ) : Ordinal.{u}), #↥(S α) ≤ ℵ_ (m : Ordinal.{u})) ∧ Monotone S ∧
      (∀ ⦃α : Ordinal.{u}⦄, Order.IsSuccLimit α → S α = ⋃ β < α, S β) ∧
      (∀ i : I, ∃ α < ω_ ((m + 1 : ℕ) : Ordinal.{u}), i ∈ S α) := by
  classical
  let κ : Ordinal.{u} := ω_ ((m + 1 : ℕ) : Ordinal.{u})
  have ⟨e, he⟩ : ∃ e : κ.ToType → I, Function.Surjective e := by
    obtain ⟨f⟩ : #I ≤ #κ.ToType := by rwa [Cardinal.mk_toType, Ordinal.card_omega]
    exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
  choose ub hub1 hub2 using fun x y : I ↦ exists_ge_ge x y
  let dirIter (T : Set I) : ℕ → Set I :=
    Nat.rec T fun _ U ↦ U ∪ (fun p : U × U ↦ ub p.1.val p.2.val) '' Set.univ
  let dirCl (T : Set I) : Set I := ⋃ n : ℕ, dirIter T n
  have hsub_dirCl (T : Set I) : T ⊆ dirCl T := Set.subset_iUnion (dirIter T) 0
  have hdir_dirCl (T : Set I) : DirectedOn (· ≤ ·) (dirCl T) := fun x hx y hy ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨n₁, hx₁⟩; rcases Set.mem_iUnion.mp hy with ⟨n₂, hy₂⟩
    have hmono : Monotone (dirIter T) := monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
    exact ⟨ub x y, Set.mem_iUnion.mpr ⟨max n₁ n₂ + 1, Set.mem_union_right _
      ⟨(⟨x, hmono (le_max_left _ _) hx₁⟩, ⟨y, hmono (le_max_right _ _) hy₂⟩),
        Set.mem_univ _, rfl⟩⟩, hub1 x y, hub2 x y⟩
  have hcard_dirCl (T : Set I) (hT : #↥T ≤ ℵ_ (m : Ordinal.{u})) :
      #↥(dirCl T) ≤ ℵ_ (m : Ordinal.{u}) := by
    have hstep (n : ℕ) : #↥(dirIter T n) ≤ ℵ_ (m : Ordinal.{u}) := by
      induction n with
      | zero => exact hT
      | succ n ih =>
        refine (Cardinal.mk_union_le _ _).trans ((add_le_add ih ?_).trans
          (by rw [Cardinal.add_eq_self (Cardinal.aleph0_le_aleph _)]))
        refine Cardinal.mk_image_le.trans ?_
        rw [Cardinal.mk_univ, Cardinal.mk_prod, Cardinal.lift_id]
        exact (mul_le_mul' ih ih).trans (by rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)])
    have hu := Cardinal.mk_iUnion_le_lift (dirIter T)
    rw [Cardinal.lift_uzero] at hu
    have hnat : Cardinal.lift.{u, 0} #ℕ ≤ ℵ_ (m : Ordinal.{u}) := by simp
    have hsup : (⨆ n : ℕ, Cardinal.lift.{0, u} #↥(dirIter T n)) ≤ ℵ_ (m : Ordinal.{u}) :=
      ciSup_le' fun n ↦ by simpa using hstep n
    exact hu.trans ((mul_le_mul' hnat hsup).trans
      (by rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)]))
  let i₀ : I := Classical.arbitrary I
  let S (α : Ordinal.{u}) : Set I := Ordinal.limitRecOn α (dirCl {i₀})
    (fun β U ↦ if hβ : β < κ then dirCl (U ∪ {e (Ordinal.ToType.mk ⟨β, hβ⟩)}) else U)
    (fun α _ f ↦ ⋃ (β : Ordinal.{u}) (hβ : β < α), f β hβ)
  have hS_mono : Monotone S := fun α β hab ↦ by
    induction β using Ordinal.limitRecOn generalizing α with
    | zero => rw [nonpos_iff_eq_zero.mp hab]
    | add_one β ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Set.Subset.rfl
      · refine (ih α (Order.le_of_lt_succ hlt)).trans ?_
        dsimp only [S]; rw [Ordinal.limitRecOn_add_one]; split_ifs
        exacts [Set.subset_union_left.trans (hsub_dirCl _), Set.Subset.rfl]
    | limit β hlim _ =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Set.Subset.rfl
      · dsimp only [S]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
        exact Set.subset_iUnion₂ (s := fun γ (_ : γ < β) ↦ S γ) α hlt
  have hS_ne (α : Ordinal.{u}) : (S α).Nonempty :=
    ⟨i₀, hS_mono (show (0 : Ordinal.{u}) ≤ α from bot_le)
      (by dsimp only [S]; rw [Ordinal.limitRecOn_zero]; exact hsub_dirCl _ (Set.mem_singleton i₀))⟩
  have hS_dir (α : Ordinal.{u}) : DirectedOn (· ≤ ·) (S α) := by
    induction α using Ordinal.limitRecOn with
    | zero => dsimp only [S]; rw [Ordinal.limitRecOn_zero]; exact hdir_dirCl _
    | add_one β ih =>
      dsimp only [S]; rw [Ordinal.limitRecOn_add_one]; split_ifs; exacts [hdir_dirCl _, ih]
    | limit α hlim ih =>
      intro x hx y hy; dsimp only [S] at hx hy ⊢; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim] at *
      simp only [Set.mem_iUnion] at hx hy ⊢; rcases hx with ⟨β₁, hβ₁, hx₁⟩
      rcases hy with ⟨β₂, hβ₂, hy₂⟩
      obtain ⟨z, hz, hxz, hyz⟩ := ih (max β₁ β₂) (max_lt hβ₁ hβ₂) x
        (hS_mono (le_max_left _ _) hx₁) y (hS_mono (le_max_right _ _) hy₂)
      exact ⟨z, ⟨max β₁ β₂, max_lt hβ₁ hβ₂, hz⟩, hxz, hyz⟩
  have hS_card (α : Ordinal.{u}) : α < κ → #↥(S α) ≤ ℵ_ (m : Ordinal.{u}) := by
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro _; dsimp only [S]; rw [Ordinal.limitRecOn_zero]
      exact hcard_dirCl _ (by simp [Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph _)])
    | add_one β ih =>
      intro hβ1; have hβ : β < κ := (Order.lt_succ β).trans hβ1
      dsimp only [S]; rw [Ordinal.limitRecOn_add_one]; simp only [hβ, dite_true]
      have h1 : #↥({e (Ordinal.ToType.mk ⟨β, hβ⟩)} : Set I) ≤ ℵ_ (m : Ordinal.{u}) := by
        simp [Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph _)]
      exact hcard_dirCl _ ((Cardinal.mk_union_le _ _).trans ((add_le_add (ih hβ) h1).trans
        (by rw [Cardinal.add_eq_self (Cardinal.aleph0_le_aleph _)])))
    | limit α hlim ih =>
      intro hα; dsimp only [S]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
      have hα_card : #α.ToType ≤ ℵ_ (m : Ordinal.{u}) := by
        rwa [Cardinal.mk_toType, Ordinal.card_le_aleph_iff]
      have hsub : (⋃ (β : Ordinal.{u}) (_ : β < α), S β) =
          ⋃ x : α.ToType, S (Ordinal.ToType.toOrd x).val := by
        ext z; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨β, hβ, hz⟩ ↦ ⟨Ordinal.ToType.mk ⟨β, hβ⟩, by simpa using hz⟩,
          fun ⟨x, hx⟩ ↦ ⟨(Ordinal.ToType.toOrd x).val, (Ordinal.ToType.toOrd x).property, hx⟩⟩
      rw [hsub]; exact (Cardinal.mk_iUnion_le _).trans ((mul_le_mul' hα_card
        (ciSup_le' fun x ↦ ih _ (Ordinal.ToType.toOrd x).property
          ((Ordinal.ToType.toOrd x).property.trans hα))).trans
        (by rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)]))
  refine ⟨S, hS_ne, hS_dir, hS_card, hS_mono,
    fun α hlim ↦ by dsimp only [S]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim], fun i ↦ ?_⟩
  obtain ⟨x, rfl⟩ := he i; have hβ : (Ordinal.ToType.toOrd x).val < κ :=
    (Ordinal.ToType.toOrd x).property
  refine ⟨(Ordinal.ToType.toOrd x).val + 1, (Cardinal.isSuccLimit_omega _).add_one_lt hβ, ?_⟩
  dsimp only [S]; rw [Ordinal.limitRecOn_add_one]; simp only [hβ, dite_true]
  refine hsub_dirCl _ (Set.mem_union_right _ ?_)
  change e x = e (Ordinal.ToType.mk (Ordinal.ToType.toOrd x)); rw [OrderIso.apply_symm_apply]

private lemma goblot_induction (d : ℕ)
    (P : ∀ {I : Type u} [Preorder I] {A : I → Type v} [∀ i, AddCommGroup (A i)],
      (∀ ⦃i j : I⦄, i ≤ j → A j →+ A i) → Prop)
    (hP_sub : ∀ {I : Type u} [Preorder I] {A : I → Type v} [∀ i, AddCommGroup (A i)]
      {ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i} (S : Set I),
      P ρ → P (I := S) (A := fun x : S ↦ A x.val) (fun _ _ h ↦ ρ h))
    (h0 : ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I],
      #I ≤ ℵ_ (0 : Ordinal.{u}) → ∀ {A : I → Type v} [∀ i, AddCommGroup (A i)]
        {ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i},
        (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A k),
          ρ hij (ρ hjk x) = ρ (hij.trans hjk) x) → P ρ → ∀ {p : ℕ}, d ≤ p →
        ∀ x : BarCochain A (p + 1), barCoboundary ρ x = 0 →
        ∃ y : BarCochain A p, barCoboundary ρ y = x)
    {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (m : ℕ)
    (hI : #I ≤ ℵ_ (m : Ordinal.{u})) {A : I → Type v} [∀ i, AddCommGroup (A i)]
    {ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i}
    (hρ_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A k),
      ρ hij (ρ hjk x) = ρ (hij.trans hjk) x)
    (hP : P ρ) {p : ℕ} (hk : m + d ≤ p)
    (x : BarCochain A (p + 1)) (hx : barCoboundary ρ x = 0) :
    ∃ y : BarCochain A p, barCoboundary ρ y = x := by
  induction m generalizing I p with
  | zero => exact h0 hI hρ_comp hP (by omega) x hx
  | succ m ih =>
    rcases p with _ | q
    · omega
    · obtain ⟨S, hS_ne, hS_dir, hS_card, hS_mono, hS_lim, hS_cover⟩ :=
        exists_smooth_directed_filtration m hI
      have hstage (α : Ordinal.{u}) (hα : α < ω_ ((m + 1 : ℕ) : Ordinal.{u})) {r : ℕ}
          (hr : m + d ≤ r) (z : BarCochain (fun x : S α ↦ A x.val) (r + 1))
          (hz : barCoboundary (I := S α) (A := fun x : S α ↦ A x.val) (fun _ _ h ↦ ρ h) z = 0) :
          ∃ w, barCoboundary (I := S α) (A := fun x : S α ↦ A x.val) (fun _ _ h ↦ ρ h) w = z := by
        have : Nonempty (S α) := (hS_ne α).to_subtype
        have : IsDirectedOrder (S α) := ⟨fun a b ↦ by
          obtain ⟨c, hc, hac, hbc⟩ :=
            hS_dir α a.val a.property b.val b.property; exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
        exact ih (hS_card α hα) (fun _ _ _ hij hjk v ↦ hρ_comp hij hjk v) (hP_sub (S α) hP) hr z hz
      exact bar_cohomology_vanishing_of_smooth_union hρ_comp S hS_mono (fun _ _ hlim ↦ hS_lim hlim)
        hS_cover (fun α hα ↦ hstage α hα (by omega)) (fun α hα ↦ hstage α hα (by omega)) x hx

private lemma exists_cofinal_seq_of_card_le_aleph0 {I : Type u} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] (hI : #I ≤ ℵ_ (0 : Ordinal.{u})) :
    ∃ c : ℕ → I, Monotone c ∧ ∀ i : I, ∃ n : ℕ, i ≤ c n := by
  have : Countable I := Cardinal.mk_le_aleph0_iff.mp (by simpa using hI)
  obtain ⟨f, hf⟩ := exists_surjective_nat I
  choose ub hub1 hub2 using fun a b : I ↦ exists_ge_ge a b
  let c : ℕ → I := Nat.rec (f 0) fun n cur ↦ ub cur (f (n + 1))
  refine ⟨c, monotone_nat_of_le_succ fun n ↦ hub1 (c n) (f (n + 1)), fun i ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hf i
  exact ⟨n, by cases n with | zero => exact le_rfl | succ n => exact hub2 (c n) (f (n + 1))⟩

/-- **Goblot's Vanishing Theorem (1970)**: for a directed preorder `I` with `#I ≤ ℵ_m` (`m : ℕ`)
and a contravariant diagram `(A, ρ)` of abelian groups over `I`, the bar-cochain cohomology
vanishes in all degrees `k ≥ m + 2`. -/
theorem goblot_bar_cohomology_vanishing {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (m : ℕ) (hI : #I ≤ ℵ_ (m : Ordinal.{u})) {A : I → Type v} [∀ i, AddCommGroup (A i)]
    {ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i}
    (hρ_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A k),
      ρ hij (ρ hjk x) = ρ (hij.trans hjk) x)
    {p : ℕ} (hk : m + 2 ≤ p + 1)
    (x : BarCochain A (p + 1)) (hx : barCoboundary ρ x = 0) :
    ∃ y : BarCochain A p, barCoboundary ρ y = x := by
  refine goblot_induction 1 (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun {J} _ _ _ hJ0 {B} _ {ρB} hρB _ {r} hr xB hxB ↦ ?_) m hI hρ_comp trivial (by omega) x hx
  rcases r with _ | q
  · omega
  · obtain ⟨c, hc_mono, hc_cof⟩ := exists_cofinal_seq_of_card_le_aleph0 hJ0
    let S (α : Ordinal.{u}) : Set J := if hα : α < (ω : Ordinal.{u})
      then {i : J | i ≤ c ((Ordinal.lt_omega0.mp hα).choose)} else Set.univ
    have hS_eq (n : ℕ) : S (n : Ordinal.{u}) = {i : J | i ≤ c n} := by
      have hn : (n : Ordinal.{u}) < ω := Ordinal.natCast_lt_omega0 n
      dsimp only [S]; simp only [hn, dite_true]
      rw [Nat.cast_injective (Ordinal.lt_omega0.mp hn).choose_spec.symm]
    have hS_mono : Monotone S := fun α β hab ↦ by
      by_cases hβ : β < ω
      · obtain ⟨m₁, rfl⟩ := Ordinal.lt_omega0.mp (lt_of_le_of_lt hab hβ)
        obtain ⟨m₂, rfl⟩ := Ordinal.lt_omega0.mp hβ
        rw [hS_eq m₁, hS_eq m₂]; exact fun i hi ↦ hi.trans (hc_mono (Nat.cast_le.mp hab))
      · dsimp only [S]; simp only [hβ, dite_false]; exact Set.subset_univ _
    have hS_top (α : Ordinal.{u}) (hα : α < ω) : ∃ t : S α, ∀ z : S α, z ≤ t := by
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      exact ⟨⟨c n, by rw [hS_eq]; exact le_rfl⟩, fun z ↦ show z.val ∈ {i : J | i ≤ c n} from
        hS_eq n ▸ z.property⟩
    exact bar_cohomology_vanishing_of_smooth_union (κ := ω) hρB S hS_mono
      (fun α hα hlim ↦ by
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact absurd (Ordinal.natCast_lt_of_isSuccLimit hlim n) (lt_irrefl _))
      (fun i ↦ by
        obtain ⟨n, hn⟩ := hc_cof i; exact ⟨n, Ordinal.natCast_lt_omega0 n, by rw [hS_eq]; exact hn⟩)
      (fun α hα z hz ↦ bar_cohomology_vanishing_of_top (hS_top α hα).choose_spec z hz)
      (fun α hα z hz ↦ bar_cohomology_vanishing_of_top (hS_top α hα).choose_spec z hz) xB hxB

/-- **Goblot's Surjective-Transition Vanishing Theorem (1970)**: if additionally every transition
map `ρ hij : A j →+ A i` is surjective, then the bar-cochain cohomology vanishes already in all
degrees `k ≥ m + 1`. -/
theorem goblot_bar_cohomology_vanishing_of_surjective {I : Type u} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] (m : ℕ) (hI : #I ≤ ℵ_ (m : Ordinal.{u})) {A : I → Type v} [∀ i, AddCommGroup (A i)]
    {ρ : ∀ ⦃i j : I⦄, i ≤ j → A j →+ A i}
    (hρ_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A k),
      ρ hij (ρ hjk x) = ρ (hij.trans hjk) x)
    (hρ_surj : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Surjective (ρ hij))
    {p : ℕ} (hk : m + 1 ≤ p + 1)
    (x : BarCochain A (p + 1)) (hx : barCoboundary ρ x = 0) :
    ∃ y : BarCochain A p, barCoboundary ρ y = x := by
  refine goblot_induction 0 (fun ρ ↦ ∀ ⦃i j⦄ (hij : i ≤ j), Function.Surjective (ρ hij))
    (fun _ h _ _ hij ↦ h hij) (fun {J} _ _ _ hJ0 {B} _ {ρB} hρB hsurj {r} _ xB hxB ↦ ?_)
    m hI hρ_comp hρ_surj (by omega) x hx
  rcases r with _ | q
  · obtain ⟨c, hc_mono, hc_cof⟩ := exists_cofinal_seq_of_card_le_aleph0 hJ0
    let s1 {i j : J} (h : i ≤ j) : BarSimplex J 1 :=
      ⟨fun k ↦ match k with | ⟨0, _⟩ => i | ⟨1, _⟩ => j,
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    let s2 {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) : BarSimplex J 2 :=
      ⟨fun t ↦ match t with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k,
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [hij.trans hjk]⟩
    have hcoc ⦃i j k : J⦄ (hij : i ≤ j) (hjk : j ≤ k) :
        ρB hij (xB (s1 hjk)) - xB (s1 (hij.trans hjk)) + xB (s1 hij) = 0 := by
      have hraw := congrFun hxB (s2 hij hjk); rw [barCoboundary_def, Fin.sum_univ_two] at hraw
      change ρB hij (cast (congrArg B (barFace_zero_zero (s2 hij hjk)))
          (xB (barFace 0 (s2 hij hjk)))) +
        ((-1 : ℤ) ^ (0 + 1) • cast (congrArg B (barFace_succ_zero 0 (s2 hij hjk)))
            (xB (barFace 1 (s2 hij hjk))) +
          (-1 : ℤ) ^ (1 + 1) • cast (congrArg B (barFace_succ_zero 1 (s2 hij hjk)))
            (xB (barFace 2 (s2 hij hjk)))) = 0 at hraw
      rw [cast_barCochain_eq xB
            (show barFace 0 (s2 hij hjk) = s1 hjk by ext t; fin_cases t <;> rfl)
            (barFace_zero_zero (s2 hij hjk)) rfl,
          cast_barCochain_eq xB
            (show barFace 1 (s2 hij hjk) = s1 (hij.trans hjk) by ext t; fin_cases t <;> rfl)
            (barFace_succ_zero 0 (s2 hij hjk)) rfl,
          cast_barCochain_eq xB
            (show barFace 2 (s2 hij hjk) = s1 hij by ext t; fin_cases t <;> rfl)
            (barFace_succ_zero 1 (s2 hij hjk)) rfl] at hraw
      simpa [sub_eq_add_neg, add_assoc] using hraw
    have hρ_id {i : J} (z : B i) : ρB le_rfl z = z := by
      obtain ⟨w, rfl⟩ := hsurj (le_rfl (a := i)) z; rw [hρB le_rfl le_rfl w]
    let a : ∀ n : ℕ, B (c n) := Nat.rec 0 fun n cur ↦
      (hsurj (hc_mono (Nat.le_succ n)) (cur + xB (s1 (hc_mono (Nat.le_succ n))))).choose
    have ha_le ⦃k l : ℕ⦄ (hkl : k ≤ l) : ρB (hc_mono hkl) (a l) - a k = xB (s1 (hc_mono hkl)) := by
      induction l, hkl using Nat.le_induction with
      | base =>
        have h0 := hcoc (le_rfl (a := c k)) le_rfl; rw [hρ_id, sub_self, zero_add] at h0
        rw [hρ_id, sub_self, h0]
      | succ l hkl ih =>
        rw [← hρB (hc_mono hkl) (hc_mono (Nat.le_succ l)),
          (hsurj (hc_mono (Nat.le_succ l)) (a l + xB (s1 (hc_mono (Nat.le_succ l))))).choose_spec,
          map_add, eq_add_of_sub_eq' ih, add_assoc, add_sub_cancel_left]
        have hc := hcoc (hc_mono hkl) (hc_mono (Nat.le_succ l))
        exact eq_of_sub_eq_zero (by rw [← hc]; abel)
    let y0 (i : J) : B i :=
      ρB (hc_cof i).choose_spec (a (hc_cof i).choose) - xB (s1 (hc_cof i).choose_spec)
    have hy0_eq (i : J) (n : ℕ) (hi : i ≤ c n) : y0 i = ρB hi (a n) - xB (s1 hi) := by
      have hstep_eq (k l : ℕ) (hk : i ≤ c k) (hl : i ≤ c l) (hkl : k ≤ l) :
          ρB hk (a k) - xB (s1 hk) = ρB hl (a l) - xB (s1 hl) := by
        rw [← hρB hk (hc_mono hkl), ← sub_eq_zero]
        have h1 : ρB hk (a k) - xB (s1 hk) - (ρB hk (ρB (hc_mono hkl) (a l)) - xB (s1 hl)) =
            xB (s1 hl) - xB (s1 hk) - ρB hk (ρB (hc_mono hkl) (a l) - a k) := by rw [map_sub]; abel
        rw [h1, ha_le hkl]
        have hc' : -(ρB hk (xB (s1 (hc_mono hkl))) - xB (s1 hl) + xB (s1 hk)) = 0 := by
          rw [hcoc hk (hc_mono hkl), neg_zero]
        rw [← hc']; abel
      rcases le_total (hc_cof i).choose n with hle | hle
      exacts [hstep_eq _ _ (hc_cof i).choose_spec hi hle,
        (hstep_eq _ _ hi (hc_cof i).choose_spec hle).symm]
    refine ⟨fun σ ↦ y0 (σ 0), funext fun σ ↦ ?_⟩
    obtain ⟨n, hn⟩ := hc_cof (σ 1); have h01 : σ 0 ≤ σ 1 := σ.monotone (Fin.zero_le 1)
    have h0n : σ 0 ≤ c n := h01.trans hn; rw [barCoboundary_def, Fin.sum_univ_one]
    have hterm : ((-1 : ℤ) ^ ((0 : Fin 1).val + 1)) •
        cast (congrArg B (barFace_succ_zero 0 σ)) (y0 ((barFace 1 σ) 0)) = -(y0 (σ 0)) := by
      simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul]; rfl
    change ρB h01 (y0 (σ 1)) + ((-1 : ℤ) ^ ((0 : Fin 1).val + 1)) •
      cast (congrArg B (barFace_succ_zero 0 σ)) (y0 ((barFace 1 σ) 0)) = xB σ
    have hxσ : xB (s1 h01) = xB σ :=
      cast_barCochain_eq xB (show s1 h01 = σ by ext k; fin_cases k <;> rfl) rfl rfl
    rw [hterm, hy0_eq (σ 1) n hn, hy0_eq (σ 0) n h0n, map_sub, hρB h01 hn, ← hxσ]
    have hc' : -(ρB h01 (xB (s1 hn)) - xB (s1 h0n) + xB (s1 h01)) = 0 := by
      rw [hcoc h01 hn, neg_zero]
    exact eq_of_sub_eq_zero (by rw [← hc']; abel)
  · exact goblot_bar_cohomology_vanishing 0 hJ0 hρB (by omega) xB hxB

end Order

end GoblotBar

section GoblotModule

open DirectSum

universe u v w

private def castLinear {R : Type w} [Semiring R] {I : Type u} {P : I → Type v}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] {a b : I} (h : a = b) : P a →ₗ[R] P b where
  toFun x := cast (congrArg P h) x
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

private def precompHom {R : Type w} [Ring R] {M₁ M₂ N : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N] [Module R N]
    (g : M₁ →ₗ[R] M₂) : (M₂ →ₗ[R] N) →+ (M₁ →ₗ[R] N) :=
  AddMonoidHom.mk' (fun ψ ↦ ψ.comp g) fun _ _ ↦ LinearMap.add_comp _ _ _

private lemma exists_finset_ub {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {α : Type*} (s : Finset α) (g : α → I) : ∃ t : I, ∀ a ∈ s, g a ≤ t := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Classical.arbitrary I, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨t₀, ht₀⟩ := ih; obtain ⟨t, hat, htt⟩ := exists_ge_ge (g a) t₀
    exact ⟨t, fun b hb ↦ (Finset.mem_insert.mp hb).elim (· ▸ hat) fun hbs ↦ (ht₀ b hbs).trans htt⟩

private noncomputable abbrev barChainMod (I : Type u) [Preorder I]
    (P : I → Type v) [∀ i, AddCommGroup (P i)] (p : ℕ) : Type max u v :=
  ⨁ σ : Order.BarSimplex I p, P (σ 0)

private instance instDecidableEqBarSimplex {I : Type u} [Preorder I] [DecidableEq I] (p : ℕ) :
    DecidableEq (Order.BarSimplex I p) :=
  fun σ τ ↦ decidable_of_iff ((σ : Fin (p + 1) → I) = τ) OrderHom.ext_iff.symm

private noncomputable def barDiff {R : Type w} [Ring R] {I : Type u} [Preorder I] [DecidableEq I]
    {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) (p : ℕ) :
    barChainMod I P (p + 1) →ₗ[R] barChainMod I P p :=
  DirectSum.toModule R _ _ fun σ ↦
    (DirectSum.lof R (Order.BarSimplex I p) (fun τ ↦ P (τ 0)) (Order.barFace 0 σ)).comp
        ((castLinear (Order.barFace_zero_zero σ).symm).comp
          (f (σ 0) (σ 1) (Order.barMono σ (Fin.zero_le 1)))) +
      ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j.val + 1)) •
        (DirectSum.lof R (Order.BarSimplex I p) (fun τ ↦ P (τ 0)) (Order.barFace j.succ σ)).comp
          (castLinear (Order.barFace_succ_zero j σ).symm)

private noncomputable def barAug {R : Type w} [Ring R] {I : Type u} [Preorder I] [DecidableEq I]
    {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) :
    barChainMod I P 0 →ₗ[R] Module.DirectLimit P f :=
  DirectSum.toModule R _ _ fun σ ↦ Module.DirectLimit.of R I P f (σ 0)

private lemma barCochain_comp_barDiff {R : Type w} [Ring R] {I : Type u} [Preorder I]
    [DecidableEq I] {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) {N : Type*} [AddCommGroup N] [Module R N]
    {p : ℕ} (φ : barChainMod I P p →ₗ[R] N) :
    (fun σ : Order.BarSimplex I (p + 1) ↦
        (φ.comp (barDiff f p)).comp
          (DirectSum.lof R (Order.BarSimplex I (p + 1)) (fun τ ↦ P (τ 0)) σ)) =
      Order.barCoboundary (I := I) (A := fun i ↦ P i →ₗ[R] N) (fun i j hij ↦ precompHom (f i j hij))
        (fun τ ↦ φ.comp (DirectSum.lof R (Order.BarSimplex I p) (fun η ↦ P (η 0)) τ)) := by
  funext σ; apply LinearMap.ext; intro x
  simp only [barDiff, Order.barCoboundary_def, precompHom, AddMonoidHom.mk'_apply,
    LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_add, map_sum, map_zsmul]
  have hcast : ∀ {a b : I} (h : a = b) (ψ : P a →ₗ[R] N) (u : P b),
      (cast (congrArg (fun i ↦ P i →ₗ[R] N) h) ψ) u = ψ (castLinear (R := R) h.symm u) := by
    rintro _ _ rfl _ _; rfl
  refine congrArg₂ (· + ·)
    (hcast (Order.barFace_zero_zero σ)
      (φ.comp (DirectSum.lof R (Order.BarSimplex I p) (fun η ↦ P (η 0)) (Order.barFace 0 σ)))
      (f (σ 0) (σ 1) (Order.barMono σ (Fin.zero_le 1)) x)).symm
    (Finset.sum_congr rfl fun j _ ↦ congrArg (((-1 : ℤ) ^ (j.val + 1)) • ·)
      (hcast (Order.barFace_succ_zero j σ)
        (φ.comp (DirectSum.lof R (Order.BarSimplex I p) (fun η ↦ P (η 0))
          (Order.barFace j.succ σ))) x).symm)

private lemma barDiff_comp_barDiff {R : Type w} [Ring R] {I : Type u} [Preorder I] [DecidableEq I]
    {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) [DirectedSystem P (f · · ·)] (p : ℕ) :
    (barDiff f p).comp (barDiff f (p + 1)) = 0 := by
  apply DirectSum.linearMap_ext; intro σ
  have h1 := barCochain_comp_barDiff f (LinearMap.id : barChainMod I P p →ₗ[R] barChainMod I P p)
  have h2 := barCochain_comp_barDiff f (barDiff f p)
  simp only [LinearMap.id_comp] at h1 h2
  have hsq := Order.barCoboundary_barCoboundary (I := I)
    (A := fun i ↦ P i →ₗ[R] barChainMod I P p) (ρ := fun i j hij ↦ precompHom (f i j hij))
    (fun _ _ _ _ _ _ ↦ by ext; simp [precompHom, DirectedSystem.map_map' (f := f)])
    (fun τ ↦ DirectSum.lof R (Order.BarSimplex I p) (fun η ↦ P (η 0)) τ)
  rw [h1, hsq] at h2; simpa using congrFun h2 σ

private lemma barAug_surjective {R : Type w} [Ring R] {I : Type u} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] [DecidableEq I] {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) : Function.Surjective (barAug f) := by
  intro z; obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
  exact ⟨DirectSum.lof R (Order.BarSimplex I 0) (fun τ ↦ P (τ 0))
    ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩ x, by simp [barAug]; rfl⟩

private lemma barDiff_zero_lof {R : Type w} [Ring R] {I : Type u} [Preorder I] [DecidableEq I]
    {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) (σ : Order.BarSimplex I 1) (x : P (σ 0)) :
    barDiff f 0 (DirectSum.lof R (Order.BarSimplex I 1) (fun τ ↦ P (τ 0)) σ x) =
      DirectSum.lof R (Order.BarSimplex I 0) (fun τ ↦ P (τ 0)) (Order.barFace 0 σ)
          (castLinear (R := R) (Order.barFace_zero_zero σ).symm
            (f (σ 0) (σ 1) (Order.barMono σ (Fin.zero_le 1)) x)) -
        DirectSum.lof R (Order.BarSimplex I 0) (fun τ ↦ P (τ 0)) (Order.barFace 1 σ)
          (castLinear (R := R) (Order.barFace_succ_zero 0 σ).symm x) := by
  simp only [barDiff, DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.comp_apply,
    Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, Fin.last_zero, Fin.val_zero, pow_one,
    neg_one_zsmul, LinearMap.neg_apply, sub_eq_add_neg]; rfl

private lemma barExact_aug {R : Type w} [Ring R] {I : Type u} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] [DecidableEq I] {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) [DirectedSystem P (f · · ·)] :
    Function.Exact (barDiff f 0) (barAug f) := by
  classical
  rw [LinearMap.exact_iff]; refine le_antisymm ?_ ?_
  · intro z hz; rw [LinearMap.mem_ker] at hz; let s := z.support
    obtain ⟨t, ht⟩ := exists_finset_ub s fun σ ↦ σ 0
    have hsum : Module.DirectLimit.of R I P f t
        (∑ σ ∈ s.attach, f (σ.val 0) t (ht σ.val σ.property) (z σ.val)) = 0 := by
      rw [map_sum]; simp_rw [Module.DirectLimit.of_f]
      rw [Finset.sum_attach s fun σ ↦ Module.DirectLimit.of R I P f (σ 0) (z σ)]
      have happ := congrArg (barAug f) (DirectSum.sum_support_of z)
      simp only [map_sum, ← DirectSum.lof_eq_of R, barAug, DirectSum.toModule_lof] at happ
      exact happ.trans hz
    obtain ⟨t', htt', hkill⟩ := Module.DirectLimit.of.zero_exact hsum
    let pt (j : I) : Order.BarSimplex I 0 := ⟨fun _ ↦ j, fun _ _ _ ↦ le_rfl⟩
    let pσ (σ : {σ // σ ∈ s}) : Order.BarSimplex I 1 :=
      ⟨fun k ↦ match k with | ⟨0, _⟩ => σ.val 0 | ⟨1, _⟩ => t',
        fun a b hab ↦
          by fin_cases a <;> fin_cases b <;> simp_all [(ht σ.val σ.property).trans htt']⟩
    refine ⟨-∑ σ ∈ s.attach, DirectSum.lof R (Order.BarSimplex I 1) (fun τ ↦ P (τ 0))
      (pσ σ) (z σ.val), ?_⟩
    rw [map_neg, map_sum]; simp_rw [barDiff_zero_lof]
    have hterm1 (σ : {σ // σ ∈ s}) :
        DirectSum.lof R (Order.BarSimplex I 0) (fun τ ↦ P (τ 0)) (Order.barFace 0 (pσ σ))
          (castLinear (R := R) (Order.barFace_zero_zero (pσ σ)).symm
            (f (pσ σ 0) (pσ σ 1) (Order.barMono (pσ σ) (Fin.zero_le 1)) (z σ.val))) =
        DirectSum.lof R (Order.BarSimplex I 0) (fun τ ↦ P (τ 0)) (pt t')
          (f t t' htt' (f (σ.val 0) t (ht σ.val σ.property) (z σ.val))) := by
      have hds : f (pσ σ 0) (pσ σ 1) (Order.barMono (pσ σ) (Fin.zero_le 1)) (z σ.val) =
          f t t' htt' (f (σ.val 0) t (ht σ.val σ.property) (z σ.val)) :=
        (DirectedSystem.map_map' f (ht σ.val σ.property) htt' (z σ.val)).symm
      rw [hds]
      have hv : ∀ {τ : Order.BarSimplex I 0} (hτ : τ = pt t') (h0 : τ 0 = t'),
          DirectSum.lof R (Order.BarSimplex I 0) (fun η ↦ P (η 0)) τ
            (castLinear (R :=
              R) h0.symm (f t t' htt' (f (σ.val 0) t (ht σ.val σ.property) (z σ.val)))) =
          DirectSum.lof R (Order.BarSimplex I 0) (fun η ↦ P (η 0)) (pt t')
            (f t t' htt' (f (σ.val 0) t (ht σ.val σ.property) (z σ.val))) := by rintro _ rfl _; rfl
      exact hv (by ext k; fin_cases k; rfl) (Order.barFace_zero_zero _)
    have hterm2 (σ : {σ // σ ∈ s}) :
        DirectSum.lof R (Order.BarSimplex I 0) (fun τ ↦ P (τ 0)) (Order.barFace 1 (pσ σ))
          (castLinear (R := R) (Order.barFace_succ_zero 0 (pσ σ)).symm (z σ.val)) =
        DirectSum.of (fun τ : Order.BarSimplex I 0 ↦ P (τ 0)) σ.val (z σ.val) := by
      rw [DirectSum.lof_eq_of]
      have hv : ∀ {τ : Order.BarSimplex I 0} (hτ : τ = σ.val) (h0 : τ 0 = σ.val 0),
          DirectSum.of (fun η : Order.BarSimplex I 0 ↦ P (η 0)) τ
            (castLinear (R := R) h0.symm (z σ.val)) =
          DirectSum.of (fun η : Order.BarSimplex I 0 ↦ P (η 0)) σ.val (z σ.val) := by
        rintro _ rfl _; rfl
      exact hv (by ext k; fin_cases k; rfl) (Order.barFace_succ_zero 0 _)
    rw [Finset.sum_sub_distrib]; simp_rw [hterm1, hterm2, ← map_sum, hkill, map_zero, zero_sub,
      neg_neg]
    exact (Finset.sum_attach s fun σ ↦ DirectSum.of (fun τ ↦ P (τ 0)) σ (z σ)).trans
      (DirectSum.sum_support_of z)
  · rw [LinearMap.range_le_ker_iff]
    apply DirectSum.linearMap_ext; intro σ; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [barDiff_zero_lof, map_sub]; simp only [barAug, DirectSum.toModule_lof]
    have hv0 : ∀ {a : I} (ha : a = σ 1), Module.DirectLimit.of R I P f a
        (castLinear (R := R) ha.symm (f (σ 0) (σ 1) (Order.barMono σ (Fin.zero_le 1)) x)) =
        Module.DirectLimit.of R I P f (σ 1)
          (f (σ 0) (σ 1) (Order.barMono σ (Fin.zero_le 1)) x) := by rintro _ rfl; rfl
    have hv2 : ∀ {a : I} (ha : a = σ 0), Module.DirectLimit.of R I P f a
        (castLinear (R := R) ha.symm x) = Module.DirectLimit.of R I P f (σ 0) x := by
      rintro _ rfl; rfl
    rw [(hv0 (Order.barFace_zero_zero σ)).trans Module.DirectLimit.of_f,
      hv2 (show (Order.barFace 1 σ) 0 = σ 0 from Order.barFace_succ_zero 0 σ), sub_self]

private lemma barExact_diff {R : Type w} [Ring R] {I : Type u} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] [DecidableEq I] {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) [DirectedSystem P (f · · ·)] (p : ℕ) :
    Function.Exact (barDiff f (p + 1)) (barDiff f p) := by
  classical
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (barDiff_comp_barDiff f p))
  intro z hz; rw [LinearMap.mem_ker] at hz
  obtain ⟨t, ht⟩ := exists_finset_ub z.support fun σ ↦ σ (Fin.last (p + 1))
  let K {q : ℕ} : barChainMod I P q →ₗ[R] barChainMod I P (q + 1) :=
    DirectSum.toModule R _ _ fun σ ↦ if hσ : σ (Fin.last q) ≤ t then ((-1 : ℤ) ^ (q + 1)) •
      (DirectSum.lof R (Order.BarSimplex I (q + 1)) (fun τ ↦ P (τ 0)) (Order.barCone σ t hσ)).comp
        (castLinear (R := R) (Order.barCone_zero σ t hσ).symm) else 0
  have hhom (σ : Order.BarSimplex I (p + 1)) (hσ : σ (Fin.last (p + 1)) ≤ t) (x : P (σ 0)) :
      barDiff f (p + 1) (K (DirectSum.lof R _ (fun τ ↦ P (τ 0)) σ x)) +
        K (barDiff f p (DirectSum.lof R _ (fun τ ↦ P (τ 0)) σ x)) =
        DirectSum.lof R _ (fun τ ↦ P (τ 0)) σ x := by
    have hKσ : K (DirectSum.lof R _ (fun τ ↦ P (τ 0)) σ x) = ((-1 : ℤ) ^ (p + 2)) •
        DirectSum.lof R _ (fun τ ↦ P (τ 0)) (Order.barCone σ t hσ)
          (castLinear (R := R) (Order.barCone_zero σ t hσ).symm x) := by simp [K, hσ]
    rw [hKσ, map_zsmul]
    simp only [barDiff, DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_zsmul, smul_add,
      Finset.smul_sum, ← mul_zsmul, ← pow_add]
    rw [Fin.sum_univ_castSucc]
    have hlof_eq : ∀ {q : ℕ} {τ₁ τ₂ : Order.BarSimplex I q} (_ : τ₁ = τ₂) {a : I}
        (h₁ : a = τ₁ 0) (h₂ : a = τ₂ 0) (u : P a),
        DirectSum.lof R (Order.BarSimplex I q) (fun η ↦ P (η 0)) τ₁ (castLinear (R := R) h₁ u) =
          DirectSum.lof R (Order.BarSimplex I q) (fun η ↦ P (η 0)) τ₂
            (castLinear (R := R) h₂ u) := by rintro _ _ _ rfl _ rfl _ _; rfl
    have hcc : ∀ {a b c : I} (h₁ : b = a) (h₂ : c = b) (u : P c),
        castLinear (R := R) h₁ (castLinear (R := R) h₂ u) =
          castLinear (R := R) (h₂.trans h₁) u := by rintro _ _ _ rfl rfl _; rfl
    have ht_last : ((-1 : ℤ) ^ (p + 2 + ((Fin.last (p + 1)).val + 1))) •
        (DirectSum.lof R (Order.BarSimplex I (p + 1)) (fun τ ↦ P (τ 0))
          (Order.barFace (Fin.last (p + 1)).succ (Order.barCone σ t hσ)))
          (castLinear (R := R)
            (Order.barFace_succ_zero (Fin.last (p + 1)) (Order.barCone σ t hσ)).symm
            (castLinear (R := R) (Order.barCone_zero σ t hσ).symm x)) =
        DirectSum.lof R (Order.BarSimplex I (p + 1)) (fun τ ↦ P (τ 0)) σ x := by
      have hp : (-1 : ℤ) ^ (p + 2 + ((Fin.last (p + 1)).val + 1)) = 1 := by
        rw [Fin.val_last, show p + 2 + (p + 1 + 1) = 2 * (p + 2) by omega, pow_mul]; norm_num
      rw [hp, one_zsmul, hcc]
      exact hlof_eq (by simpa only [Fin.succ_last] using Order.barFace_last_barCone σ t hσ) _ rfl x
    have ht_0 : ((-1 : ℤ) ^ (p + 2)) •
        (DirectSum.lof R (Order.BarSimplex I (p + 1)) (fun τ ↦ P (τ 0))
          (Order.barFace 0 (Order.barCone σ t hσ)))
          (castLinear (R := R) (Order.barFace_zero_zero (Order.barCone σ t hσ)).symm
            (f (Order.barCone σ t hσ 0) (Order.barCone σ t hσ 1)
              (Order.barMono (Order.barCone σ t hσ) (Fin.zero_le 1))
              (castLinear (R := R) (Order.barCone_zero σ t hσ).symm x))) +
        K ((DirectSum.lof R (Order.BarSimplex I p) (fun τ ↦ P (τ 0)) (Order.barFace 0 σ))
          (castLinear (R := R) (Order.barFace_zero_zero σ).symm
            (f (σ 0) (σ 1) (Order.barMono σ (Fin.zero_le 1)) x))) = 0 := by
      have hf0_le : Order.barFace 0 σ (Fin.last p) ≤ t := (Order.barMono σ (Fin.le_last _)).trans hσ
      simp only [K, DirectSum.toModule_lof, hf0_le, dite_true, LinearMap.smul_apply,
        LinearMap.comp_apply]
      have hfeq : ∀ {a₀ a₁ : I} (h₀ : a₀ = σ 0) (h₁ : a₁ = σ 1) (h01 : a₀ ≤ a₁) (u : P (σ 0)),
          f a₀ a₁ h01 (castLinear (R := R) h₀.symm u) =
            castLinear (R := R) h₁.symm (f (σ 0) (σ 1) (Order.barMono σ (Fin.zero_le 1)) u) := by
        rintro _ _ rfl rfl _ _; rfl
      rw [hfeq (Order.barCone_zero σ t hσ) (Order.barCone_one σ t hσ)
          (Order.barMono (Order.barCone σ t hσ) (Fin.zero_le 1)) x, hcc, hcc]
      have hl0 := hlof_eq (by simpa only [Fin.castSucc_zero] using
          Order.barFace_castSucc_barCone 0 σ t hσ hf0_le)
        ((Order.barCone_one σ t hσ).symm.trans
          (Order.barFace_zero_zero (Order.barCone σ t hσ)).symm)
        ((Order.barFace_zero_zero σ).symm.trans (Order.barCone_zero _ t hf0_le).symm)
        (f (σ 0) (σ 1) (Order.barMono σ (Fin.zero_le 1)) x)
      rw [hl0, ← add_zsmul, show (-1 : ℤ) ^ (p + 2) + (-1 : ℤ) ^ (p + 1) = 0 by ring, zero_zsmul]
    have ht_j (j : Fin (p + 1)) : ((-1 : ℤ) ^ (p + 2 + (j.castSucc.val + 1))) •
        (DirectSum.lof R (Order.BarSimplex I (p + 1)) (fun τ ↦ P (τ 0))
          (Order.barFace j.castSucc.succ (Order.barCone σ t hσ)))
          (castLinear (R := R) (Order.barFace_succ_zero j.castSucc (Order.barCone σ t hσ)).symm
            (castLinear (R := R) (Order.barCone_zero σ t hσ).symm x)) +
        ((-1 : ℤ) ^ (j.val + 1)) •
          K ((DirectSum.lof R (Order.BarSimplex I p) (fun τ ↦ P (τ 0)) (Order.barFace j.succ σ))
            (castLinear (R := R) (Order.barFace_succ_zero j σ).symm x)) = 0 := by
      have hfj_le : Order.barFace j.succ σ (Fin.last p) ≤ t :=
        (Order.barMono σ (Fin.le_last _)).trans hσ
      simp only [K, DirectSum.toModule_lof, hfj_le, dite_true, LinearMap.smul_apply,
        LinearMap.comp_apply, ← mul_zsmul, ← pow_add]
      rw [hcc, hcc, hlof_eq (by simpa only [Fin.castSucc_succ] using
          Order.barFace_castSucc_barCone j.succ σ t hσ hfj_le) _
          ((Order.barFace_succ_zero j σ).symm.trans (Order.barCone_zero _ t hfj_le).symm) x,
        ← add_zsmul, show (-1 : ℤ) ^ (p + 2 + (j.castSucc.val + 1)) + (-1 : ℤ) ^ (j.val + 1 + (p +
          1)) =
          0 by simp only [Fin.val_castSucc]; ring, zero_zsmul]
    rw [ht_last]
    have hrearr : ∀ (a₀ b₀ x₀ : barChainMod I P (p + 1))
        (a b : Fin (p + 1) → barChainMod I P (p + 1)),
        a₀ + b₀ = 0 → (∀ j, a j + b j = 0) →
        (a₀ + ((∑ j, a j) + x₀)) + (b₀ + ∑ j, b j) = x₀ := by
      intro a₀ b₀ x₀ a b h0 hj
      calc (a₀ + ((∑ j, a j) + x₀)) + (b₀ + ∑ j, b j)
          = (a₀ + b₀) + ∑ j, (a j + b j) + x₀ := by rw [Finset.sum_add_distrib]; abel
        _ = x₀ := by rw [h0, Finset.sum_eq_zero fun j _ ↦ hj j, add_zero, zero_add]
    exact hrearr _ _ _ _ _ ht_0 ht_j
  refine ⟨K z, ?_⟩
  have hsupp := DirectSum.sum_support_of z
  have hsum : barDiff f (p + 1) (K z) + K (barDiff f p z) = z := by
    conv_lhs => rw [← hsupp]
    rw [← Finset.sum_attach z.support fun σ ↦ DirectSum.of (fun τ ↦ P (τ 0)) σ (z σ)]
    simp only [← DirectSum.lof_eq_of R, map_sum, ← Finset.sum_add_distrib]
    have hstep (σ : {σ // σ ∈ z.support}) :
        barDiff f (p + 1) (K (DirectSum.lof R _ (fun τ ↦ P (τ 0)) σ.val (z σ.val))) +
          K (barDiff f p (DirectSum.lof R _ (fun τ ↦ P (τ 0)) σ.val (z σ.val))) =
          DirectSum.of (fun τ ↦ P (τ 0)) σ.val (z σ.val) := by
      rw [hhom σ.val (ht σ.val σ.property) (z σ.val), DirectSum.lof_eq_of]
    rw [Finset.sum_congr rfl fun σ _ ↦ hstep σ,
      Finset.sum_attach z.support fun σ ↦ DirectSum.of (fun τ ↦ P (τ 0)) σ (z σ)]
    exact hsupp
  rwa [hz, map_zero, add_zero] at hsum

private lemma projective_of_surjective_ker_eq_range_barDiff {R : Type w} [Ring R]
    {I : Type u} [Preorder I] [DecidableEq I]
    {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Projective R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) [DirectedSystem P (f · · ·)] (r : ℕ)
    (hvan : ∀ (N : Type max u v) [AddCommGroup N] [Module R N]
      (x : Order.BarCochain (fun i ↦ P i →ₗ[R] N) (r + 1)),
      Order.barCoboundary (fun i j hij ↦ precompHom (f i j hij)) x = 0 →
      ∃ y : Order.BarCochain (fun i ↦ P i →ₗ[R] N) r,
        Order.barCoboundary (fun i j hij ↦ precompHom (f i j hij)) y = x)
    {Q : Type max u v} [AddCommGroup Q] [Module R Q]
    (g : barChainMod I P r →ₗ[R] Q) (hg : Function.Surjective g)
    (hex : LinearMap.ker g = LinearMap.range (barDiff f r)) : Module.Projective R Q := by
  let N := LinearMap.range (barDiff f r)
  let π : barChainMod I P (r + 1) →ₗ[R] N := (barDiff f r).rangeRestrict
  have hπ_comp : π.comp (barDiff f (r + 1)) = 0 :=
    LinearMap.ext fun z ↦ Subtype.ext (LinearMap.congr_fun (barDiff_comp_barDiff f r) z)
  obtain ⟨y, hy⟩ := hvan N (fun σ ↦ π.comp (DirectSum.lof R _ (fun τ ↦ P (τ 0)) σ))
    (by rw [← barCochain_comp_barDiff f π, hπ_comp]; funext _; exact LinearMap.zero_comp _)
  let φ : barChainMod I P r →ₗ[R] N := DirectSum.toModule R _ _ y
  have hφd : φ.comp (barDiff f r) = π := by
    apply DirectSum.linearMap_ext; intro σ
    have h := congrFun (barCochain_comp_barDiff f φ) σ
    rwa [show (fun τ ↦ φ.comp (DirectSum.lof R _ (fun η ↦ P (η 0)) τ)) = y from
      funext fun τ ↦ LinearMap.ext fun x ↦ by simp [φ], hy] at h
  have hφ : φ.comp N.subtype = LinearMap.id :=
    LinearMap.ext fun ⟨_, ⟨z, rfl⟩⟩ ↦ LinearMap.congr_fun hφd z
  let pMap : barChainMod I P r →ₗ[R] barChainMod I P r := LinearMap.id - N.subtype.comp φ
  have hker : LinearMap.ker g ≤ LinearMap.ker pMap := fun w hw ↦ LinearMap.mem_ker.mpr <| by
    have hwN : w ∈ N := by change w ∈ LinearMap.range (barDiff f r); rwa [← hex]
    have hz : (φ w : barChainMod I P r) = w :=
      congrArg Subtype.val (LinearMap.congr_fun hφ ⟨w, hwN⟩)
    simp [pMap, hz]
  let eqv := g.quotKerEquivOfSurjective hg
  let s : Q →ₗ[R] barChainMod I P r := (LinearMap.ker g).liftQ pMap hker ∘ₗ eqv.symm.toLinearMap
  refine Module.Projective.of_split s g (LinearMap.ext fun w ↦ ?_)
  obtain ⟨z, rfl⟩ := hg w
  have hq : eqv.symm (g z) = Submodule.Quotient.mk z := eqv.injective (by simp [eqv])
  simp only [s, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply, pMap,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have h0 : g (N.subtype (φ z)) = 0 := LinearMap.mem_ker.mp (by rw [hex]; exact (φ z).property)
  rw [h0, sub_zero]

private lemma hasProjectiveDimensionLE_directLimit_of_bar_vanishing {R : Type w} [Ring R]
    {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] [DecidableEq I]
    {P : I → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Projective R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) [DirectedSystem P (f · · ·)] (r : ℕ)
    (hvan : ∀ (N : Type max u v) [AddCommGroup N] [Module R N]
      (x : Order.BarCochain (fun i ↦ P i →ₗ[R] N) (r + 1)),
      Order.barCoboundary (fun i j hij ↦ precompHom (f i j hij)) x = 0 →
      ∃ y : Order.BarCochain (fun i ↦ P i →ₗ[R] N) r,
        Order.barCoboundary (fun i j hij ↦ precompHom (f i j hij)) y = x) :
    HasProjectiveDimensionLE (ModuleCat.of R (Module.DirectLimit P f)) r := by
  rcases r with _ | k
  · have : Module.Projective R (Module.DirectLimit P f) :=
      projective_of_surjective_ker_eq_range_barDiff f 0 hvan (barAug f) (barAug_surjective f)
        (LinearMap.exact_iff.mp (barExact_aug f))
    have : Projective (ModuleCat.of R (Module.DirectLimit P f)) :=
      ModuleCat.projective_of_categoryTheory_projective _
    rwa [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
  · have hker_eq : LinearMap.ker (barDiff f k).rangeRestrict =
        LinearMap.range (barDiff f (k + 1)) := by
      ext z; change (barDiff f k).rangeRestrict z = 0 ↔ _
      rw [Subtype.ext_iff]; change barDiff f k z = 0 ↔ _
      rw [← LinearMap.mem_ker, LinearMap.exact_iff.mp (barExact_diff f k)]
    have hproj : Module.Projective R (LinearMap.range (barDiff f k)) :=
      projective_of_surjective_ker_eq_range_barDiff f (k + 1) hvan (barDiff f k).rangeRestrict
        (LinearMap.surjective_rangeRestrict _) hker_eq
    exact (TauCeti.projective_range_iff_hasProjectiveDimensionLE k
      (barAug_surjective f) (barExact_aug f) (barExact_diff f)).mp hproj

/-- **Goblot's Projective Dimension Bound for Directed Colimits**: for any ring `R`, any nonempty
directed preorder `I` with `#I ≤ ℵ_m` (`m : ℕ`), and any directed system `(P_i)_{i ∈ I}` of
projective `R`-modules, `Module.DirectLimit P f` has projective dimension at most `m + 1`. -/
theorem ModuleCat.hasProjectiveDimensionLE_succ_of_directed_projective {R : Type w} [Ring R]
    {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] [DecidableEq I]
    (m : ℕ) (hI : #I ≤ ℵ_ (m : Ordinal.{u}))
    (P : I → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Projective R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) [DirectedSystem P (f · · ·)] :
    HasProjectiveDimensionLE (ModuleCat.of R (Module.DirectLimit P f)) (m + 1) :=
  hasProjectiveDimensionLE_directLimit_of_bar_vanishing f (m + 1) fun _ _ _ x hx ↦
    Order.goblot_bar_cohomology_vanishing m hI
      (fun _ _ _ _ _ _ ↦ by ext; simp [precompHom, DirectedSystem.map_map' (f := f)]) le_rfl x hx

/-- **Goblot's Split-Transition Projective Dimension Bound**: if every transition map `f i j hij`
in a directed system `(P_i)_{i ∈ I}` of projective `R`-modules with `#I ≤ ℵ_m` admits an `R`-linear
left inverse, then `Module.DirectLimit P f` has projective dimension at most `m`. -/
theorem ModuleCat.hasProjectiveDimensionLE_of_directed_projective_split {R : Type w} [Ring R]
    {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] [DecidableEq I]
    (m : ℕ) (hI : #I ≤ ℵ_ (m : Ordinal.{u}))
    (P : I → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Projective R (P i)]
    (f : ∀ i j, i ≤ j → P i →ₗ[R] P j) [DirectedSystem P (f · · ·)]
    (hsplit : ∀ ⦃i j : I⦄ (hij : i ≤ j), ∃ g : P j →ₗ[R] P i, g.comp (f i j hij) = LinearMap.id) :
    HasProjectiveDimensionLE (ModuleCat.of R (Module.DirectLimit P f)) m :=
  hasProjectiveDimensionLE_directLimit_of_bar_vanishing f m fun _ _ _ x hx ↦
    Order.goblot_bar_cohomology_vanishing_of_surjective m hI
      (fun _ _ _ _ _ _ ↦ by ext; simp [precompHom, DirectedSystem.map_map' (f := f)])
      (fun i j hij ψ ↦ by
        obtain ⟨g, hg⟩ := hsplit hij
        exact ⟨ψ.comp g, LinearMap.ext fun z ↦ by
          simpa [precompHom] using congrArg ψ (LinearMap.congr_fun hg z)⟩)
      le_rfl x hx

end GoblotModule
