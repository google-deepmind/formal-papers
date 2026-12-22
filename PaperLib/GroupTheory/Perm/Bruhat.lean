module

public import PaperLib.GroupTheory.Perm.BruhatTableau.Basic
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Algebra.Module.BigOperators

/-!
# Type-A Strong Bruhat Order, Gale Dominance, Tableau Criterion, and Bruhat Möbius Inversion

Combinatorial and order-theoretic infrastructure for strong Bruhat order on finite Coxeter groups
and the type-$A_{n-1}$ symmetric group `TauCeti.permCoxeterSystem n`:

1. **Longest element and Bruhat symmetries**: `Fin.revPerm` is the unique longest element of
   `TauCeti.permCoxeterSystem n` of length $\binom{n}{2}$, giving the reversal involutions
   $w \mapsto w w_0$, $w \mapsto w_0 w$ and the automorphisms $w \mapsto w_0 w w_0$ and
   $w \mapsto w_0 w^{-1} w_0$.
2. **Gale dominance and componentwise meet**: `Finset.GaleLe` on equicardinal finite subsets of a
   linear order, its monotonicity under strictly monotone maps, upper/lower threshold-count
   characterizations, and the exact Gale meet `Finset.galeInf`.
3. **Word tableaux and the Ehresmann–Björner–Brenti tableau criterion**: `Function.WordTableauLe`
   on length-$n$ words, transposition characterizations of reflections and `BruhatStep` in
   `TauCeti.permCoxeterSystem n`, equivalence between strong Bruhat order, `Function.WordTableauLe`,
   and the upper/lower rank-matrix inequalities, plus `DecidableRel` on `Equiv.Perm (Fin n)`.
4. **Eulerian alternating sum and Bruhat Möbius inversion**: for any finite Coxeter system,
   $\sum_{v \in [w, u]} (-1)^{\ell(v) - \ell(w)} = \delta_{w, u}$, equal even/odd length counts
   on nontrivial Bruhat intervals, and Bruhat Möbius inversion over additive abelian groups and
   commutative rings, specialized to `TauCeti.permCoxeterSystem n`.

## Main declarations

- `CoxeterSystem.IsLongest.bruhatLE_conj_iff`, `CoxeterSystem.IsLongest.bruhatLE_conj_inv_iff`,
  `Equiv.Perm.length_revPerm`, `Equiv.Perm.isLongest_revPerm`, `Equiv.Perm.bruhatLE_revPerm`,
  `Equiv.Perm.bruhatLE_mul_revPerm_iff`, `Equiv.Perm.bruhatLE_revPerm_mul_iff`,
  `Equiv.Perm.bruhatLE_conj_revPerm_iff`, `Equiv.Perm.bruhatLE_revPerm_mul_inv_mul_revPerm_iff`.
- `Finset.GaleLe`, `Finset.GaleLe.refl`, `Finset.GaleLe.trans`, `Finset.GaleLe.antisymm`,
  `Finset.galeLe_image_iff_of_strictMono`, `Finset.galeLe_map_orderEmbedding_iff`,
  `Finset.galeLe_iff_card_filter_ge`, `Finset.galeLe_iff_card_filter_le`,
  `Finset.galeInf`, `Finset.card_galeInf`, `Finset.orderEmbOfFin_galeInf`,
  `Finset.galeInf_galeLe_left`, `Finset.galeInf_galeLe_right`, `Finset.galeLe_galeInf`,
  `Finset.galeLe_galeInf_iff`.
- `Function.prefixImage`, `Function.WordTableauLe`, `Function.WordTableauLe.antisymm_of_injective`,
  `Function.wordTableauLe_iff_rank_le_of_injective`,
  `Function.wordTableauLe_iff_rank_ge_of_injective`, `Function.wordTableauLe_comp_strictMono_iff`.
- `Equiv.Perm.isReflection_permCoxeterSystem_iff`, `Equiv.Perm.length_mul_swap_gt_iff`,
  `Equiv.Perm.bruhatStep_permCoxeterSystem_iff`,
  `Equiv.Perm.bruhatStep_permCoxeterSystem_iff_left`,
  `Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le`,
  `Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_ge`,
  `Equiv.Perm.bruhatLE_permCoxeterSystem_iff_wordTableauLe`, `Equiv.Perm.instDecidableRelBruhatLE`.
- `CoxeterSystem.sum_neg_one_pow_length_bruhatInterval`,
  `CoxeterSystem.sum_neg_one_pow_length_sub_bruhatInterval`,
  `CoxeterSystem.sum_neg_one_pow_length_sub_top_bruhatInterval`,
  `CoxeterSystem.sum_neg_one_pow_length_sub_bruhatInterval_of_ne`,
  `CoxeterSystem.card_bruhatInterval_even_eq_odd`, `CoxeterSystem.bruhatMobius_iff`,
  `CoxeterSystem.bruhatMobius_ring_iff`,
  `Equiv.Perm.sum_neg_one_pow_length_sub_bruhatInterval_perm`,
  `Equiv.Perm.bruhatMobius_perm_iff`, `Equiv.Perm.bruhatMobius_perm_ring_iff`.
- `Finset.galeLe_pair_witness`, `Finset.not_galeLe_incomparable_witness`,
  `Finset.not_galeLe_card_ne_witness`, `Finset.galeInf_pair_witness`,
  `Function.wordTableauLe_finThree_witness`, `Function.not_wordTableauLe_finThree_witness`.
-/

@[expose] public section

open TauCeti

/-! ### Section 1: Longest Element and Bruhat Order Symmetries -/

namespace CoxeterSystem.IsLongest

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {u v w₀ : W}

/-- Conjugation by a longest element is an order automorphism of strong Bruhat order. -/
theorem bruhatLE_conj_iff (h : cs.IsLongest w₀) :
    cs.BruhatLE (w₀ * u * w₀) (w₀ * v * w₀) ↔ cs.BruhatLE u v := by
  rw [h.bruhatLE_mul_iff, h.bruhatLE_mul_left_iff]

/-- Conjugation by a longest element composed with inversion, $u \mapsto w_0 u^{-1} w_0$, is an
order automorphism of strong Bruhat order. -/
theorem bruhatLE_conj_inv_iff (h : cs.IsLongest w₀) :
    cs.BruhatLE (w₀ * u⁻¹ * w₀) (w₀ * v⁻¹ * w₀) ↔ cs.BruhatLE u v := by
  rw [h.bruhatLE_conj_iff, cs.bruhatLE_inv_iff]

end CoxeterSystem.IsLongest

namespace Equiv.Perm

/-- The Coxeter length of `Fin.revPerm` in `TauCeti.permCoxeterSystem n` is $\binom{n}{2}$. -/
theorem length_revPerm (n : ℕ) :
    (permCoxeterSystem n).length (Fin.revPerm : Perm (Fin n)) = n.choose 2 := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  have h : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
    Finset.filter_congr fun _ _ ↦ by simp
  rw [h, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The order-reversing involution `Fin.revPerm` is the unique longest element of
`TauCeti.permCoxeterSystem n`. -/
theorem isLongest_revPerm (n : ℕ) :
    (permCoxeterSystem n).IsLongest (Fin.revPerm : Perm (Fin n)) := by
  rw [CoxeterSystem.isLongest_iff]
  intro u
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion,
    length_revPerm]
  let e : Fin n × Fin n ≃ Fin n × Fin n :=
    { toFun := fun p ↦ (Fin.rev p.2, Fin.rev p.1)
      invFun := fun p ↦ (Fin.rev p.2, Fin.rev p.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hreidx :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ (u * (Fin.revPerm : Perm (Fin n))) p.2 <
            (u * (Fin.revPerm : Perm (Fin n))) p.1).card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.1 < u p.2).card :=
    Finset.card_bij (fun p _ ↦ e p)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_apply, Fin.revPerm_apply] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hp.1, hp.2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨e q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hq.1, by
          simpa [e, mul_apply] using hq.2⟩, e.left_inv q⟩)
  rw [hreidx]
  have hdisj : _root_.Disjoint
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.1 < u p.2)
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.2 < u p.1) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁.2 h₂.2
  have hunion :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.1 < u p.2) ∪
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.2 < u p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
      (lt_or_gt_of_ne (u.injective.ne h.ne)).elim (fun hlt ↦ Or.inl ⟨h, hlt⟩)
        (fun hgt ↦ Or.inr ⟨h, hgt⟩)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Fintype.card_product_filter_lt,
    Fintype.card_fin]

/-- Conjugation by `Fin.revPerm` preserves strong Bruhat order on `Equiv.Perm (Fin n)`. -/
theorem bruhatLE_conj_revPerm_iff {n : ℕ} {u v : Perm (Fin n)} :
    (permCoxeterSystem n).BruhatLE (Fin.revPerm * u * Fin.revPerm)
        (Fin.revPerm * v * Fin.revPerm) ↔
      (permCoxeterSystem n).BruhatLE u v :=
  (isLongest_revPerm n).bruhatLE_conj_iff

/-- The dual involution $u \mapsto w_0 u^{-1} w_0$ preserves strong Bruhat order on
`Equiv.Perm (Fin n)`. -/
theorem bruhatLE_revPerm_mul_inv_mul_revPerm_iff {n : ℕ} {u v : Perm (Fin n)} :
    (permCoxeterSystem n).BruhatLE (Fin.revPerm * u⁻¹ * Fin.revPerm)
        (Fin.revPerm * v⁻¹ * Fin.revPerm) ↔
      (permCoxeterSystem n).BruhatLE u v :=
  (isLongest_revPerm n).bruhatLE_conj_inv_iff

end Equiv.Perm

/-! ### Section 2: Gale Dominance Order and Componentwise Meet -/

namespace Finset

section GaleOrder

variable {α : Type*} [LinearOrder α]

/-- **Gale order** on equicardinal finite subsets of a linear order: $A \le_{\mathrm{Gale}} B$
when $|A| = |B|$ and the $i$-th smallest element of $A$ is at most the $i$-th smallest element of
$B$ for every index $i$. -/
def GaleLe (A B : Finset α) : Prop :=
  ∃ h : A.card = B.card, ∀ i : Fin A.card, A.orderEmbOfFin rfl i ≤ B.orderEmbOfFin h.symm i

theorem galeLe_iff (A B : Finset α) :
    A.GaleLe B ↔
      ∃ h : A.card = B.card, ∀ i : Fin A.card, A.orderEmbOfFin rfl i ≤ B.orderEmbOfFin h.symm i :=
  Iff.rfl

private theorem orderEmbOfFin_cast {s : Finset α} {k l : ℕ} (hk : s.card = k) (hl : s.card = l)
    (hkl : k = l) (i : Fin k) :
    s.orderEmbOfFin hl (i.cast hkl) = s.orderEmbOfFin hk i :=
  (orderEmbOfFin_eq_orderEmbOfFin_iff (h := hl) (h' := hk)).mpr rfl

/-- Characterization of `Finset.GaleLe` using any common cardinality proof `k`. -/
theorem galeLe_iff_orderEmbOfFin {A B : Finset α} {k : ℕ} (hA : A.card = k) (hB : B.card = k) :
    A.GaleLe B ↔ ∀ i : Fin k, A.orderEmbOfFin hA i ≤ B.orderEmbOfFin hB i :=
  ⟨fun ⟨hAB, hle⟩ i ↦ by
      simpa only [orderEmbOfFin_cast hA rfl hA.symm i, orderEmbOfFin_cast hB hAB.symm hA.symm i]
        using hle (i.cast hA.symm),
    fun hle ↦ ⟨hA.trans hB.symm, fun i ↦ by
      simpa only [orderEmbOfFin_cast rfl hA hA i,
        orderEmbOfFin_cast (hA.trans hB.symm).symm hB hA i] using hle (i.cast hA)⟩⟩

theorem GaleLe.card_eq {A B : Finset α} (h : A.GaleLe B) : A.card = B.card := h.1

theorem GaleLe.orderEmbOfFin_le {A B : Finset α} (h : A.GaleLe B) (i : Fin A.card) :
    A.orderEmbOfFin rfl i ≤ B.orderEmbOfFin h.card_eq.symm i := h.2 i

@[refl]
theorem GaleLe.refl (A : Finset α) : A.GaleLe A := ⟨rfl, fun _ ↦ le_rfl⟩

@[trans]
theorem GaleLe.trans {A B C : Finset α} (hAB : A.GaleLe B) (hBC : B.GaleLe C) : A.GaleLe C := by
  have hAC : A.card = C.card := hAB.card_eq.trans hBC.card_eq
  rw [galeLe_iff_orderEmbOfFin rfl hAC.symm]
  intro i
  calc
    A.orderEmbOfFin rfl i ≤ B.orderEmbOfFin hAB.card_eq.symm i := hAB.orderEmbOfFin_le i
    _ = B.orderEmbOfFin rfl (i.cast hAB.card_eq) :=
      (orderEmbOfFin_cast hAB.card_eq.symm rfl hAB.card_eq i).symm
    _ ≤ C.orderEmbOfFin hBC.card_eq.symm (i.cast hAB.card_eq) :=
      hBC.orderEmbOfFin_le (i.cast hAB.card_eq)
    _ = C.orderEmbOfFin hAC.symm i := orderEmbOfFin_cast hAC.symm hBC.card_eq.symm hAB.card_eq i

theorem GaleLe.antisymm {A B : Finset α} (hAB : A.GaleLe B) (hBA : B.GaleLe A) : A = B := by
  rw [← image_orderEmbOfFin_univ A rfl, ← image_orderEmbOfFin_univ B hAB.card_eq.symm]
  exact image_congr fun i _ ↦ le_antisymm (hAB.orderEmbOfFin_le i)
    ((galeLe_iff_orderEmbOfFin hAB.card_eq.symm rfl).mp hBA i)

/-- Mapping equicardinal finsets by a strictly monotone function preserves and reflects Gale
order. -/
theorem galeLe_image_iff_of_strictMono {β : Type*} [LinearOrder β] {f : α → β} (hf : StrictMono f)
    (A B : Finset α) :
    (A.image f).GaleLe (B.image f) ↔ A.GaleLe B := by
  have hcardA := card_image_of_injective A hf.injective
  have hcardB := card_image_of_injective B hf.injective
  have hemb : ∀ (s : Finset α) {k : ℕ} (hs : s.card = k),
      ⇑((s.image f).orderEmbOfFin ((card_image_of_injective s hf.injective).trans hs)) =
        fun i ↦ f (s.orderEmbOfFin hs i) := fun s _ hs ↦
    (orderEmbOfFin_unique ((card_image_of_injective s hf.injective).trans hs)
      (fun i ↦ mem_image_of_mem f (orderEmbOfFin_mem s hs i))
      (hf.comp (s.orderEmbOfFin hs).strictMono)).symm
  constructor
  · intro h
    have hcard : A.card = B.card := by rw [← hcardA, ← hcardB]; exact h.card_eq
    rw [galeLe_iff_orderEmbOfFin rfl hcard.symm]
    intro i
    have hi := (galeLe_iff_orderEmbOfFin hcardA (hcardB.trans hcard.symm)).mp h i
    rw [hemb A rfl, hemb B hcard.symm] at hi
    exact hf.le_iff_le.mp hi
  · intro h
    rw [galeLe_iff_orderEmbOfFin hcardA (hcardB.trans h.card_eq.symm)]
    intro i
    rw [hemb A rfl, hemb B h.card_eq.symm]
    exact hf.monotone (h.orderEmbOfFin_le i)

theorem GaleLe.image_of_strictMono {β : Type*} [LinearOrder β] {f : α → β} (hf : StrictMono f)
    {A B : Finset α} (h : A.GaleLe B) :
    (A.image f).GaleLe (B.image f) :=
  (galeLe_image_iff_of_strictMono hf A B).mpr h

/-- Mapping finsets along an `OrderEmbedding` preserves and reflects Gale order. -/
theorem galeLe_map_orderEmbedding_iff {β : Type*} [LinearOrder β] (f : α ↪o β) (A B : Finset α) :
    (A.map f.toEmbedding).GaleLe (B.map f.toEmbedding) ↔ A.GaleLe B := by
  simpa [map_eq_image] using galeLe_image_iff_of_strictMono f.strictMono A B

private theorem card_filter_orderEmbOfFin {s : Finset α} {k : ℕ} (hs : s.card = k)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = (Finset.univ.filter fun i : Fin k ↦ p (s.orderEmbOfFin hs i)).card := by
  have h : s.filter p =
      (Finset.univ.filter fun i : Fin k ↦ p (s.orderEmbOfFin hs i)).image (s.orderEmbOfFin hs) := by
    ext a; simp only [mem_filter, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨ha, hpa⟩ ↦ let ⟨i, _, hi⟩ := mem_image.mp (image_orderEmbOfFin_univ s hs ▸ ha)
        ⟨i, hi ▸ hpa, hi⟩,
      fun ⟨i, hpi, hi⟩ ↦ ⟨hi ▸ orderEmbOfFin_mem s hs i, hi ▸ hpi⟩⟩
  rw [h, card_image_of_injective _ (s.orderEmbOfFin hs).injective]

private theorem card_filter_ge_val (k m : ℕ) (hm : m ≤ k) :
    (Finset.univ.filter fun j : Fin k ↦ m ≤ j.val).card = k - m := by
  have hcompl := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun j : Fin k ↦ m ≤ j.val)
  simp only [not_le, card_univ, Fintype.card_fin] at hcompl
  have hlt : (Finset.univ.filter fun j : Fin k ↦ j.val < m).card = m := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hm]
  omega

private theorem le_orderEmbOfFin_iff_card_filter_ge {s : Finset α} {k : ℕ} (hs : s.card = k)
    (i : Fin k) (x : α) :
    x ≤ s.orderEmbOfFin hs i ↔ k - i.val ≤ (s.filter (x ≤ ·)).card := by
  rw [card_filter_orderEmbOfFin hs]
  constructor
  · intro hxi
    refine (card_filter_ge_val k i.val i.isLt.le) ▸ card_le_card fun j hj ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact hxi.trans ((s.orderEmbOfFin hs).monotone hj)
  · intro hcard
    by_contra hlt; push Not at hlt
    have hle := card_le_card (s := Finset.univ.filter fun j : Fin k ↦ x ≤ s.orderEmbOfFin hs j)
      (t := Finset.univ.filter fun j : Fin k ↦ i.val + 1 ≤ j.val) fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact (s.orderEmbOfFin hs).lt_iff_lt.mp (lt_of_lt_of_le hlt hj)
    rw [card_filter_ge_val k (i.val + 1) i.isLt] at hle
    have := i.isLt; omega

private theorem orderEmbOfFin_le_iff_card_filter_le {s : Finset α} {k : ℕ} (hs : s.card = k)
    (i : Fin k) (x : α) :
    s.orderEmbOfFin hs i ≤ x ↔ i.val + 1 ≤ (s.filter (· ≤ x)).card := by
  rw [card_filter_orderEmbOfFin hs]
  constructor
  · intro hix
    have hcard : (Finset.univ.filter fun j : Fin k ↦ j.val < i.val + 1).card = i.val + 1 := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right i.isLt]
    refine hcard ▸ card_le_card fun j hj ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ((s.orderEmbOfFin hs).monotone (Fin.le_def.mpr (by omega))).trans hix
  · intro hcard
    by_contra hlt; push Not at hlt
    have hle := card_le_card (s := Finset.univ.filter fun j : Fin k ↦ s.orderEmbOfFin hs j ≤ x)
      (t := Finset.univ.filter fun j : Fin k ↦ j.val < i.val) fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact (s.orderEmbOfFin hs).lt_iff_lt.mp (lt_of_le_of_lt hj hlt)
    rw [Fin.card_filter_val_lt, Nat.min_eq_right i.isLt.le] at hle
    omega

/-- **Upper threshold-count characterization of Gale order**: $A \le_{\mathrm{Gale}} B$ if and only
if $|A| = |B|$ and $|\{a \in A \mid x \le a\}| \le |\{b \in B \mid x \le b\}|$ for every $x$. -/
theorem galeLe_iff_card_filter_ge (A B : Finset α) :
    A.GaleLe B ↔ A.card = B.card ∧ ∀ x : α, (A.filter (x ≤ ·)).card ≤ (B.filter (x ≤ ·)).card :=
  ⟨fun h ↦ ⟨h.card_eq, fun x ↦ by
      rw [card_filter_orderEmbOfFin (s := A) rfl, card_filter_orderEmbOfFin (s := B) h.card_eq.symm]
      exact card_le_card fun i hi ↦ by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.trans (h.orderEmbOfFin_le i)⟩,
    fun ⟨hcard, hle⟩ ↦ ⟨hcard, fun i ↦ (le_orderEmbOfFin_iff_card_filter_ge hcard.symm i _).mpr <|
      ((le_orderEmbOfFin_iff_card_filter_ge rfl i _).mp le_rfl).trans (hle _)⟩⟩

/-- **Lower threshold-count characterization of Gale order**: $A \le_{\mathrm{Gale}} B$ if and only
if $|A| = |B|$ and $|\{b \in B \mid b \le x\}| \le |\{a \in A \mid a \le x\}|$ for every $x$. -/
theorem galeLe_iff_card_filter_le (A B : Finset α) :
    A.GaleLe B ↔ A.card = B.card ∧ ∀ x : α, (B.filter (· ≤ x)).card ≤ (A.filter (· ≤ x)).card :=
  ⟨fun h ↦ ⟨h.card_eq, fun x ↦ by
      rw [card_filter_orderEmbOfFin (s := B) h.card_eq.symm, card_filter_orderEmbOfFin (s := A) rfl]
      exact card_le_card fun i hi ↦ by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact (h.orderEmbOfFin_le i).trans hi⟩,
    fun ⟨hcard, hle⟩ ↦ ⟨hcard, fun i ↦ (orderEmbOfFin_le_iff_card_filter_le rfl i _).mpr <|
      ((orderEmbOfFin_le_iff_card_filter_le hcard.symm i _).mp le_rfl).trans (hle _)⟩⟩

/-- The **componentwise Gale meet** of two finsets $A, B$ in a linear order: the finset of
componentwise minima $\min(a_i, b_i)$ over $i < \min(|A|, |B|)$. For $|A| = |B|$, this is the
exact greatest lower bound of $A$ and $B$ in Gale order. -/
def galeInf (A B : Finset α) : Finset α :=
  (Finset.univ : Finset (Fin (min A.card B.card))).image fun i ↦
    min (A.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
        (B.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)

theorem galeInf_def (A B : Finset α) :
    A.galeInf B = (Finset.univ : Finset (Fin (min A.card B.card))).image fun i ↦
      min (A.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
          (B.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) := rfl

private theorem strictMono_galeInfFun (A B : Finset α) :
    StrictMono fun i : Fin (min A.card B.card) ↦
      min (A.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
          (B.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) := fun _ _ hij ↦
  lt_min ((min_le_left _ _).trans_lt ((A.orderEmbOfFin rfl).strictMono hij))
    ((min_le_right _ _).trans_lt ((B.orderEmbOfFin rfl).strictMono hij))

/-- The componentwise Gale meet has cardinality $\min(|A|, |B|)$. -/
@[simp]
theorem card_galeInf (A B : Finset α) : (A.galeInf B).card = min A.card B.card := by
  rw [galeInf, card_image_of_injective _ (strictMono_galeInfFun A B).injective, card_univ,
    Fintype.card_fin]

theorem card_galeInf_of_card_eq {A B : Finset α} (h : A.card = B.card) :
    (A.galeInf B).card = A.card := by
  rw [card_galeInf, h, min_self]

/-- For equicardinal finsets $A, B$, the $i$-th sorted element of `A.galeInf B` is
$\min(a_i, b_i)$. -/
theorem orderEmbOfFin_galeInf {A B : Finset α} (h : A.card = B.card) (i : Fin A.card) :
    (A.galeInf B).orderEmbOfFin (card_galeInf_of_card_eq h) i =
      min (A.orderEmbOfFin rfl i) (B.orderEmbOfFin h.symm i) := by
  have hfun :
      (fun j : Fin A.card ↦ min (A.orderEmbOfFin rfl j) (B.orderEmbOfFin h.symm j)) =
        (A.galeInf B).orderEmbOfFin (card_galeInf_of_card_eq h) :=
    orderEmbOfFin_unique (card_galeInf_of_card_eq h)
      (fun j ↦ mem_image.mpr ⟨⟨j.val, by omega⟩, mem_univ _,
        congrArg₂ min rfl (orderEmbOfFin_cast h.symm rfl h j)⟩)
      (fun _ _ hj ↦ lt_min ((min_le_left _ _).trans_lt ((A.orderEmbOfFin rfl).strictMono hj))
        ((min_le_right _ _).trans_lt ((B.orderEmbOfFin h.symm).strictMono hj)))
  exact (congrFun hfun i).symm

/-- `Finset.galeInf` is commutative. -/
theorem galeInf_comm (A B : Finset α) : A.galeInf B = B.galeInf A := by
  ext x; simp only [galeInf, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, (min_comm A.card B.card) ▸ i.isLt⟩, (min_comm _ _).trans hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨⟨i.val, (min_comm B.card A.card) ▸ i.isLt⟩, (min_comm _ _).trans hi⟩⟩

/-- `Finset.galeInf` is idempotent. -/
@[simp]
theorem galeInf_self (A : Finset α) : A.galeInf A = A := by
  ext x; simp only [galeInf, min_self, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦
      hi ▸ orderEmbOfFin_mem A rfl ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩,
    fun hx ↦ let ⟨i, _, hi⟩ := mem_image.mp (image_orderEmbOfFin_univ A rfl ▸ hx)
      ⟨⟨i.val, by simp⟩, hi⟩⟩

/-- For equicardinal finsets, `A.galeInf B` lies below `A` in Gale order. -/
theorem galeInf_galeLe_left {A B : Finset α} (h : A.card = B.card) : (A.galeInf B).GaleLe A :=
  (galeLe_iff_orderEmbOfFin (card_galeInf_of_card_eq h) rfl).mpr fun i ↦ by
    rw [orderEmbOfFin_galeInf h i]; exact min_le_left _ _

/-- For equicardinal finsets, `A.galeInf B` lies below `B` in Gale order. -/
theorem galeInf_galeLe_right {A B : Finset α} (h : A.card = B.card) : (A.galeInf B).GaleLe B := by
  rw [galeInf_comm]; exact galeInf_galeLe_left h.symm

/-- Universal lower-bound property of `Finset.galeInf`: any common Gale lower bound of $A$ and $B$
lies below `A.galeInf B`. -/
theorem galeLe_galeInf {A B C : Finset α} (hCA : C.GaleLe A) (hCB : C.GaleLe B) :
    C.GaleLe (A.galeInf B) := by
  have hAB : A.card = B.card := hCA.card_eq.symm.trans hCB.card_eq
  rw [galeLe_iff_orderEmbOfFin hCA.card_eq (card_galeInf_of_card_eq hAB)]
  intro i; rw [orderEmbOfFin_galeInf hAB i]
  exact le_min ((galeLe_iff_orderEmbOfFin hCA.card_eq rfl).mp hCA i)
    ((galeLe_iff_orderEmbOfFin hCA.card_eq hAB.symm).mp hCB i)

/-- **Exact meet characterization of `Finset.galeInf`** on equicardinal finsets. -/
theorem galeLe_galeInf_iff {A B C : Finset α} (h : A.card = B.card) :
    C.GaleLe (A.galeInf B) ↔ C.GaleLe A ∧ C.GaleLe B :=
  ⟨fun hC ↦ ⟨hC.trans (galeInf_galeLe_left h), hC.trans (galeInf_galeLe_right h)⟩,
    fun ⟨hCA, hCB⟩ ↦ galeLe_galeInf hCA hCB⟩

/-- Positive witness for `Finset.GaleLe` on `ℕ`: $\{0, 2\} \le_{\mathrm{Gale}} \{1, 3\}$. -/
theorem galeLe_pair_witness : ({0, 2} : Finset ℕ).GaleLe {1, 3} := by
  rw [galeLe_iff_card_filter_ge]
  refine ⟨by decide, fun x ↦ ?_⟩
  match x with
  | 0 | 1 | 2 | 3 => decide
  | n + 4 =>
    have h₁ : ({0, 2} : Finset ℕ).filter (n + 4 ≤ ·) = ∅ :=
      filter_eq_empty_iff.mpr fun a ha ↦ by simp only [mem_insert, mem_singleton] at ha; omega
    rw [h₁, card_empty]; exact Nat.zero_le _

/-- Negative witness for `Finset.GaleLe` on `ℕ`: the equal-sized finsets $\{0, 3\}$ and $\{1, 2\}$
are incomparable, so $\{0, 3\} \not\le_{\mathrm{Gale}} \{1, 2\}$. -/
theorem not_galeLe_incomparable_witness : ¬ ({0, 3} : Finset ℕ).GaleLe {1, 2} := fun h ↦
  absurd (((galeLe_iff_card_filter_ge _ _).mp h).2 3) (by decide)

/-- Negative witness for `Finset.GaleLe` on `ℕ`: finsets of different cardinalities are never
Gale-comparable. -/
theorem not_galeLe_card_ne_witness : ¬ ({0} : Finset ℕ).GaleLe {0, 1} := fun h ↦
  absurd h.card_eq (by decide)

/-- Concrete witness for `Finset.galeInf`: the Gale meet of $\{0, 3\}$ and $\{1, 2\}$ is
$\{0, 2\}$. -/
theorem galeInf_pair_witness : ({0, 3} : Finset ℕ).galeInf {1, 2} = {0, 2} := by
  have hcard : ({0, 3} : Finset ℕ).card = ({1, 2} : Finset ℕ).card := by decide
  have h03 : ({0, 3} : Finset ℕ).card = 2 := by decide
  have h12 : ({1, 2} : Finset ℕ).card = 2 := by decide
  have h02 : ({0, 2} : Finset ℕ).card = 2 := by decide
  have hemb : ∀ (a b : ℕ) (hab : a < b) (h : ({a, b} : Finset ℕ).card = 2),
      ⇑(({a, b} : Finset ℕ).orderEmbOfFin h) = ![a, b] := fun a b hab h ↦
    (orderEmbOfFin_unique h (fun i ↦ by fin_cases i <;> simp)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)).symm
  have e03 := hemb 0 3 (by decide) h03
  have e12 := hemb 1 2 (by decide) h12
  have e02 := hemb 0 2 (by decide) h02
  refine GaleLe.antisymm ?_ (galeLe_galeInf
    ((galeLe_iff_orderEmbOfFin h02 h03).mpr fun i ↦ by rw [e02, e03]; fin_cases i <;> decide)
    ((galeLe_iff_orderEmbOfFin h02 h12).mpr fun i ↦ by rw [e02, e12]; fin_cases i <;> decide))
  rw [galeLe_iff_orderEmbOfFin ((card_galeInf_of_card_eq hcard).trans h03) h02]
  intro i
  have hcast :
      (({0, 3} : Finset ℕ).galeInf {1, 2}).orderEmbOfFin
          ((card_galeInf_of_card_eq hcard).trans h03) i =
        (({0, 3} : Finset ℕ).galeInf {1, 2}).orderEmbOfFin
          (card_galeInf_of_card_eq hcard) (i.cast h03.symm) :=
    (orderEmbOfFin_eq_orderEmbOfFin_iff
      (h := (card_galeInf_of_card_eq hcard).trans h03)
      (h' := card_galeInf_of_card_eq hcard)).mpr rfl
  rw [hcast, orderEmbOfFin_galeInf hcard, orderEmbOfFin_cast h03 rfl h03.symm i,
    orderEmbOfFin_cast h12 hcard.symm h03.symm i, e03, e12, e02]
  fin_cases i <;> decide

end GaleOrder

end Finset

/-! ### Section 3: Word Tableaux and the Ehresmann–Björner–Brenti Tableau Criterion -/

namespace Function

section WordTableau

variable {n : ℕ} {α : Type*}

/-- The image of the length-$j$ prefix $\{i \in \mathrm{Fin}\,n \mid i < j\}$ under a word
$u : \mathrm{Fin}\,n \to \alpha$. -/
def prefixImage [DecidableEq α] (u : Fin n → α) (j : ℕ) : Finset α :=
  (Finset.univ.filter fun i : Fin n ↦ i.val < j).image u

theorem prefixImage_def [DecidableEq α] (u : Fin n → α) (j : ℕ) :
    prefixImage u j = (Finset.univ.filter fun i : Fin n ↦ i.val < j).image u := rfl

@[simp]
theorem mem_prefixImage [DecidableEq α] {u : Fin n → α} {j : ℕ} {a : α} :
    a ∈ prefixImage u j ↔ ∃ i : Fin n, i.val < j ∧ u i = a := by
  simp [prefixImage]

@[simp]
theorem prefixImage_zero [DecidableEq α] (u : Fin n → α) :
    prefixImage u 0 = ∅ := by
  ext a; simp

theorem card_prefixImage_of_injective [DecidableEq α] {u : Fin n → α} (hu : Function.Injective u)
    (j : ℕ) :
    (prefixImage u j).card = min j n := by
  rw [prefixImage, Finset.card_image_of_injective _ hu, Fin.card_filter_val_lt, Nat.min_comm]

/-- **Prefix-tableau dominance order** on length-$n$ words in a linear order $\alpha$: for every
prefix length $j \le n$, the prefix image $\{u(i) \mid i < j\}$ lies below $\{v(i) \mid i < j\}$ in
Gale order. -/
def WordTableauLe [LinearOrder α] (u v : Fin n → α) : Prop :=
  ∀ j : ℕ, j ≤ n → (prefixImage u j).GaleLe (prefixImage v j)

theorem wordTableauLe_iff [LinearOrder α] (u v : Fin n → α) :
    WordTableauLe u v ↔ ∀ j : ℕ, j ≤ n → (prefixImage u j).GaleLe (prefixImage v j) := Iff.rfl

@[refl]
theorem WordTableauLe.refl [LinearOrder α] (u : Fin n → α) : WordTableauLe u u :=
  fun _ _ ↦ Finset.GaleLe.refl _

@[trans]
theorem WordTableauLe.trans [LinearOrder α] {u v w : Fin n → α}
    (huv : WordTableauLe u v) (hvw : WordTableauLe v w) : WordTableauLe u w :=
  fun j hj ↦ (huv j hj).trans (hvw j hj)

/-- Prefix-tableau dominance is antisymmetric whenever the lower word is injective. -/
theorem WordTableauLe.antisymm_of_injective [LinearOrder α] {u v : Fin n → α}
    (hu : Function.Injective u) (huv : WordTableauLe u v) (hvu : WordTableauLe v u) : u = v := by
  funext k
  have hsucc := (huv (k.val + 1) k.isLt).antisymm (hvu (k.val + 1) k.isLt)
  have hprev := (huv k.val k.isLt.le).antisymm (hvu k.val k.isLt.le)
  obtain ⟨i, hi, hiv⟩ := mem_prefixImage.mp
    (hsucc ▸ mem_prefixImage.mpr ⟨k, Nat.lt_succ_self _, rfl⟩)
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
  · obtain ⟨j, hj, hju⟩ := mem_prefixImage.mp (hprev ▸ mem_prefixImage.mpr ⟨i, hilt, hiv⟩)
    have := hu hju; omega
  · exact hiv.symm.trans (congrArg v (Fin.ext hieq))

/-- Composing words with a strictly monotone map preserves and reflects `WordTableauLe`. -/
theorem wordTableauLe_comp_strictMono_iff {β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (u v : Fin n → α) :
    WordTableauLe (f ∘ u) (f ∘ v) ↔ WordTableauLe u v := by
  have hcomp : ∀ (w : Fin n → α) (j : ℕ), prefixImage (f ∘ w) j = (prefixImage w j).image f :=
    fun w j ↦ by simp [prefixImage, Finset.image_image]
  exact ⟨fun h j hj ↦ (Finset.galeLe_image_iff_of_strictMono hf _ _).mp
      (by simpa only [← hcomp] using h j hj),
    fun h j hj ↦ by rw [hcomp, hcomp]; exact (h j hj).image_of_strictMono hf⟩

private theorem card_prefixImage_filter_of_injective [LinearOrder α] {u : Fin n → α}
    (hu : Function.Injective u) (a : Fin n) (p : α → Prop) [DecidablePred p] :
    ((prefixImage u (a.val + 1)).filter p).card =
      (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ p (u i)).card := by
  have h : (prefixImage u (a.val + 1)).filter p =
      (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ p (u i)).image u := by
    ext y
    simp only [Finset.mem_filter, mem_prefixImage, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hi, hiu⟩, hpy⟩ ↦ ⟨i, ⟨Fin.le_def.mpr (Nat.lt_succ_iff.mp hi), hiu ▸ hpy⟩, hiu⟩,
      fun ⟨i, ⟨hia, hpi⟩, hiu⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le (Fin.le_def.mp hia), hiu⟩, hiu ▸ hpi⟩⟩
  rw [h, Finset.card_image_of_injective _ hu]

/-- Upper rank-matrix characterization of `Function.WordTableauLe` on injective words. -/
theorem wordTableauLe_iff_rank_le_of_injective [LinearOrder α] {u v : Fin n → α}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    WordTableauLe u v ↔
      ∀ (a : Fin n) (x : α),
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ x ≤ u i).card ≤
          (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ x ≤ v i).card :=
  ⟨fun h a x ↦ by
      have hg := (Finset.galeLe_iff_card_filter_ge _ _).mp (h (a.val + 1) a.isLt)
      simpa only [card_prefixImage_filter_of_injective hu,
        card_prefixImage_filter_of_injective hv] using hg.2 x,
    fun h j hj ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa only [prefixImage_zero] using Finset.GaleLe.refl _
      · let a : Fin n := ⟨j - 1, by omega⟩
        have ha : a.val + 1 = j := by simp only [a]; omega
        rw [Finset.galeLe_iff_card_filter_ge]
        refine ⟨by rw [card_prefixImage_of_injective hu, card_prefixImage_of_injective hv],
          fun x ↦ ?_⟩
        rw [← ha, card_prefixImage_filter_of_injective hu, card_prefixImage_filter_of_injective hv]
        exact h a x⟩

/-- Lower rank-matrix characterization of `Function.WordTableauLe` on injective words. -/
theorem wordTableauLe_iff_rank_ge_of_injective [LinearOrder α] {u v : Fin n → α}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    WordTableauLe u v ↔
      ∀ (a : Fin n) (x : α),
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ v i ≤ x).card ≤
          (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ u i ≤ x).card :=
  ⟨fun h a x ↦ by
      have hg := (Finset.galeLe_iff_card_filter_le _ _).mp (h (a.val + 1) a.isLt)
      simpa only [card_prefixImage_filter_of_injective hu,
        card_prefixImage_filter_of_injective hv] using hg.2 x,
    fun h j hj ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa only [prefixImage_zero] using Finset.GaleLe.refl _
      · let a : Fin n := ⟨j - 1, by omega⟩
        have ha : a.val + 1 = j := by simp only [a]; omega
        rw [Finset.galeLe_iff_card_filter_le]
        refine ⟨by rw [card_prefixImage_of_injective hu, card_prefixImage_of_injective hv],
          fun x ↦ ?_⟩
        rw [← ha, card_prefixImage_filter_of_injective hu, card_prefixImage_filter_of_injective hv]
        exact h a x⟩

/-- Positive witness for `Function.WordTableauLe` on `Fin 3 → Fin 3`: the identity lies below the
adjacent transposition `(0 1)`. -/
theorem wordTableauLe_finThree_witness :
    WordTableauLe ((1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)
      ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) := by
  rw [wordTableauLe_iff_rank_le_of_injective (1 : Equiv.Perm (Fin 3)).injective
    (Equiv.swap (0 : Fin 3) 1).injective]
  decide

/-- Negative witness for `Function.WordTableauLe` on `Fin 3 → Fin 3`: the transpositions `(0 1)`
and `(1 2)` are incomparable in tableau order. -/
theorem not_wordTableauLe_finThree_witness :
    ¬ WordTableauLe ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)
      ((Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) := by
  rw [wordTableauLe_iff_rank_le_of_injective (Equiv.swap (0 : Fin 3) 1).injective
    (Equiv.swap (1 : Fin 3) 2).injective]
  decide

end WordTableau

end Function

namespace Equiv.Perm

open TauCeti.BraidGroup

private theorem length_lt_length_mul_swap_of_lt {n : ℕ} {w : Perm (Fin n)} {a b : Fin n}
    (hab : a < b) (hwab : w a < w b) :
    (permCoxeterSystem n).length w < (permCoxeterSystem n).length (w * Equiv.swap a b) := by
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion]
  set w' : Perm (Fin n) := w * Equiv.swap a b
  let invW := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1
  let invW' := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w' p.2 < w' p.1
  let f : Fin n × Fin n → Fin n × Fin n := fun p ↦
    if p.1 < a ∧ p.2 = a then (p.1, b)
    else if p.1 < a ∧ p.2 = b then (p.1, a)
    else if p.1 = a ∧ b < p.2 then (b, p.2)
    else if p.1 = b ∧ b < p.2 then (a, p.2)
    else p
  have hf_invol : Function.Involutive f := fun ⟨p, q⟩ ↦ by
    dsimp only [f]; split_ifs <;> simp_all [lt_asymm hab, hab.ne']
  have hwa' : w' a = w b := by simp [w']
  have hwb' : w' b = w a := by simp [w']
  have hw_other : ∀ x, x ≠ a → x ≠ b → w' x = w x := fun x hxa hxb ↦ by
    simp [w', Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hf_sub : invW.image f ⊆ invW' := by
    intro x hx
    obtain ⟨⟨p, q⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    simp only [invW, invW', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hpq, hwpq⟩
    dsimp only [f]
    split_ifs with h1 h2 h3 h4
    · exact ⟨h1.1.trans hab, by
        rw [hwb', hw_other p h1.1.ne (h1.1.trans hab).ne, ← h1.2]; exact hwpq⟩
    · exact ⟨h2.1, by rw [hwa', hw_other p h2.1.ne (h2.1.trans hab).ne, ← h2.2]; exact hwpq⟩
    · exact ⟨h3.2, by rw [hwb', hw_other q (hab.trans h3.2).ne' h3.2.ne', ← h3.1]; exact hwpq⟩
    · exact ⟨hab.trans h4.2, by
        rw [hwa', hw_other q (hab.trans h4.2).ne' h4.2.ne', ← h4.1]; exact hwpq⟩
    · refine ⟨hpq, ?_⟩
      by_cases hpa : p = a
      · subst hpa
        by_cases hqb : q = b
        · subst hqb; exact absurd hwpq (lt_asymm hwab)
        · rw [hwa', hw_other q hpq.ne' hqb]; exact hwpq.trans hwab
      · by_cases hpb : p = b
        · subst hpb; exact absurd ⟨rfl, hpq⟩ h4
        · by_cases hqa : q = a
          · subst hqa; exact absurd ⟨hpq, rfl⟩ h1
          · by_cases hqb : q = b
            · subst hqb; rw [hwb', hw_other p hpa hpb]; exact hwab.trans hwpq
            · rw [hw_other p hpa hpb, hw_other q hqa hqb]; exact hwpq
  have hab_mem : (a, b) ∈ invW' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, by rw [hwa', hwb']; exact hwab⟩
  have hab_notmem : (a, b) ∉ invW.image f := fun hmem ↦ by
    obtain ⟨r, hr, hfr⟩ := Finset.mem_image.mp hmem
    have hfab : f (a, b) = (a, b) := by dsimp only [f]; simp [hab.ne, hab.ne']
    have hrab : r = (a, b) := by rw [← hf_invol r, hfr, hfab]
    subst hrab; exact lt_asymm hwab (Finset.mem_filter.mp hr).2.2
  rw [← Finset.card_image_of_injective invW hf_invol.injective]
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hf_sub, fun h ↦ hab_notmem (h ▸ hab_mem)⟩)

/-- Right multiplication by a transposition `(a b)` ($a < b$) increases Coxeter length if and only
if $w(a) < w(b)$. -/
theorem length_mul_swap_gt_iff {n : ℕ} {w : Perm (Fin n)} {a b : Fin n} (hab : a < b) :
    (permCoxeterSystem n).length w < (permCoxeterSystem n).length (w * Equiv.swap a b) ↔
      w a < w b :=
  ⟨fun hlt ↦ (lt_or_gt_of_ne (w.injective.ne hab.ne)).elim id fun h ↦ by
      have hlt' := length_lt_length_mul_swap_of_lt hab (w := w * Equiv.swap a b) (by simpa using h)
      rw [mul_assoc, Equiv.swap_mul_self, mul_one] at hlt'; omega,
    length_lt_length_mul_swap_of_lt hab⟩

/-- **Right transposition characterization of `BruhatStep`** in `TauCeti.permCoxeterSystem n`. -/
theorem bruhatStep_permCoxeterSystem_iff {n : ℕ} {u v : Perm (Fin n)} :
    (permCoxeterSystem n).BruhatStep u v ↔
      ∃ a b : Fin n, a < b ∧ u a < u b ∧ v = u * Equiv.swap a b := by
  rw [(permCoxeterSystem n).bruhatStep_iff]
  constructor
  · rintro ⟨t, ht, rfl, hlt⟩
    obtain ⟨a, b, hab, hswap⟩ := isReflection_permCoxeterSystem_iff.mp (by simpa using ht.conj u⁻¹)
    have htu : t * u = u * Equiv.swap a b := by rw [← hswap]; simp [mul_assoc]
    rw [htu] at hlt
    exact ⟨a, b, hab, (length_mul_swap_gt_iff hab).mp hlt, htu⟩
  · rintro ⟨a, b, hab, huab, rfl⟩
    have ht := isReflection_permCoxeterSystem_iff.mpr ⟨a, b, hab, rfl⟩
    exact ⟨u * Equiv.swap a b * u⁻¹, ht.conj u, by simp [mul_assoc],
      (length_mul_swap_gt_iff hab).mpr huab⟩

/-- **Left transposition characterization of `BruhatStep`** in `TauCeti.permCoxeterSystem n`. -/
theorem bruhatStep_permCoxeterSystem_iff_left {n : ℕ} {u v : Perm (Fin n)} :
    (permCoxeterSystem n).BruhatStep u v ↔
      ∃ i j : Fin n, i < j ∧ u⁻¹ i < u⁻¹ j ∧ v = Equiv.swap i j * u :=
  ⟨fun h ↦ let ⟨i, j, hij, huij, heq⟩ := bruhatStep_permCoxeterSystem_iff.mp h.inv
      ⟨i, j, hij, huij, by simpa [mul_inv_rev, Equiv.swap_inv] using congrArg Inv.inv heq⟩,
    fun ⟨i, j, hij, huij, heq⟩ ↦ by
      subst heq
      have hinv : (permCoxeterSystem n).BruhatStep u⁻¹ (Equiv.swap i j * u)⁻¹ :=
        bruhatStep_permCoxeterSystem_iff.mpr
          ⟨i, j, hij, huij, by simp [mul_inv_rev, Equiv.swap_inv]⟩
      simpa using hinv.inv⟩

private theorem card_rank_mul_swap_eq_of_lt_or_le {n : ℕ} (w : Perm (Fin n)) {p q a : Fin n}
    (hpq : p < q) (ha : a < p ∨ q ≤ a) (b : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ (w * Equiv.swap p q) i).card =
      (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ w i).card := by
  rcases ha with hap | hqa
  · refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ ↦ and_congr_right fun hia ↦ ?_
    rw [mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hia.trans_lt hap).ne (hia.trans_lt (hap.trans hpq)).ne]
  · refine Finset.card_bij (fun i _ ↦ Equiv.swap p q i) ?_
      (fun _ _ _ _ h ↦ (Equiv.swap p q).injective h) ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hia, hbi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hbi⟩
      by_cases hip : i = p
      · subst hip; simpa using hqa
      · by_cases hiq : i = q
        · subst hiq; simpa using hpq.le.trans hqa
        · rw [Equiv.swap_apply_of_ne_of_ne hip hiq]; exact hia
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hja, hbj⟩
      refine ⟨Equiv.swap p q j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by
        simpa [mul_apply] using hbj⟩, Equiv.swap_apply_self p q j⟩
      by_cases hjp : j = p
      · subst hjp; simpa using hqa
      · by_cases hjq : j = q
        · subst hjq; simpa using hpq.le.trans hqa
        · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]; exact hja

private theorem rank_le_of_bruhatStep {n : ℕ} {u v : Perm (Fin n)}
    (h : (permCoxeterSystem n).BruhatStep u v) (a b : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ u i).card ≤
      (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ v i).card := by
  obtain ⟨p, q, hpq, hupq, rfl⟩ := bruhatStep_permCoxeterSystem_iff.mp h
  by_cases hcond : a < p ∨ q ≤ a
  · exact (card_rank_mul_swap_eq_of_lt_or_le u hpq hcond b).symm.le
  · have haq : a < q := not_le.mp (fun hq ↦ hcond (Or.inr hq))
    refine Finset.card_le_card fun i hi ↦ ?_
    rcases (Finset.mem_filter.mp hi).2 with ⟨hia, hbi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, ?_⟩
    rw [mul_apply]
    by_cases hip : i = p
    · subst hip; rw [Equiv.swap_apply_left]; exact hbi.trans hupq.le
    · rw [Equiv.swap_apply_of_ne_of_ne hip (hia.trans_lt haq).ne]; exact hbi

private theorem card_rank_at_point {n : ℕ} (w : Perm (Fin n)) (p b : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≤ p ∧ b ≤ w i).card =
      (Finset.univ.filter fun i : Fin n ↦ i < p ∧ b ≤ w i).card + if b ≤ w p then 1 else 0 := by
  simp only [Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_comm]
  have h1 : (if p ≤ p ∧ b ≤ w p then 1 else 0) = if b ≤ w p then 1 else 0 := by simp
  have h2 : ∑ i ∈ Finset.univ.erase p, (if i ≤ p ∧ b ≤ w i then 1 else 0) =
      ∑ i : Fin n, if i < p ∧ b ≤ w i then 1 else 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    have hp0 : (if p < p ∧ b ≤ w p then 1 else 0) = 0 := by simp
    rw [hp0, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [le_iff_lt_or_eq, (Finset.mem_erase.mp hi).1]
  rw [h1, h2]

private theorem card_rank_at_strandSucc {n : ℕ} (w : Perm (Fin n)) (j : Fin (n - 1)) (b : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≤ strandSucc j ∧ b ≤ w i).card =
      (Finset.univ.filter fun i : Fin n ↦ i < strand j ∧ b ≤ w i).card +
        (if b ≤ w (strand j) then 1 else 0) + (if b ≤ w (strandSucc j) then 1 else 0) := by
  rw [card_rank_at_point w (strandSucc j) b]
  have hlt_eq : (Finset.univ.filter fun i : Fin n ↦ i < strandSucc j ∧ b ≤ w i) =
      (Finset.univ.filter fun i : Fin n ↦ i ≤ strand j ∧ b ≤ w i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
      val_strand, val_strandSucc]
    omega
  rw [hlt_eq, card_rank_at_point w (strand j) b]

private theorem card_rank_mul_transposition_at_strand {n : ℕ} (w : Perm (Fin n)) (j : Fin (n - 1))
    (b : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≤ strand j ∧ b ≤ (w * transposition j) i).card =
      (Finset.univ.filter fun i : Fin n ↦ i < strand j ∧ b ≤ w i).card +
        if b ≤ w (strandSucc j) then 1 else 0 := by
  rw [card_rank_at_point (w * transposition j) (strand j) b, mul_apply,
    transposition_apply_strand]
  refine congrArg (· + if b ≤ w (strandSucc j) then 1 else 0)
    (congrArg Finset.card (Finset.ext fun i ↦ ?_))
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ ↦ and_congr_right fun hip ↦ ?_
  rw [mul_apply, transposition_eq_swap,
    Equiv.swap_apply_of_ne_of_ne hip.ne (hip.trans (Fin.lt_def.mpr (by simp))).ne]

private theorem card_rank_lt_le_of_rank_le {n : ℕ} {u v : Perm (Fin n)}
    (h : ∀ a b : Fin n,
      (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ u i).card ≤
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ v i).card)
    (p b : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < p ∧ b ≤ u i).card ≤
      (Finset.univ.filter fun i : Fin n ↦ i < p ∧ b ≤ v i).card := by
  rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
  · have hemp : (Finset.univ.filter fun i : Fin n ↦ i < p ∧ b ≤ u i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ⟨hlt, _⟩ ↦ by have : i.val < p.val := hlt; omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · let p' : Fin n := ⟨p.val - 1, by omega⟩
    have hfilt : ∀ w : Perm (Fin n),
        (Finset.univ.filter fun i : Fin n ↦ i < p ∧ b ≤ w i) =
          (Finset.univ.filter fun i : Fin n ↦ i ≤ p' ∧ b ≤ w i) := fun w ↦ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, p']
      omega
    rw [hfilt u, hfilt v]; exact h p' b

private theorem rank_step_arith {n : ℕ} {u_lt v_lt : ℕ} {b u₁ u₂ v₁ v₂ : Fin n}
    (hlt : u_lt ≤ v_lt) (hu : u₁ < u₂)
    (hq : u_lt + (if b ≤ u₁ then 1 else 0) + (if b ≤ u₂ then 1 else 0) ≤
          v_lt + (if b ≤ v₁ then 1 else 0) + (if b ≤ v₂ then 1 else 0)) :
    u_lt + (if b ≤ u₁ then 1 else 0) ≤ v_lt + (if b ≤ v₂ then 1 else 0) := by
  by_cases hbu : b ≤ u₁
  · by_cases hbv : b ≤ v₂
    · simp only [hbu, hbv, ite_true]; omega
    · have hbu' : b ≤ u₂ := hbu.trans hu.le
      simp only [hbu, hbu', hbv, ite_true, ite_false] at hq ⊢; split_ifs at hq <;> omega
  · simp only [hbu, ite_false]; split_ifs <;> omega

private theorem bruhatLE_of_rank_le {n : ℕ} {u v : Perm (Fin n)}
    (h : ∀ a b : Fin n,
      (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ u i).card ≤
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ v i).card) :
    (permCoxeterSystem n).BruhatLE u v := by
  suffices H : ∀ k : ℕ, ∀ u v : Perm (Fin n), (permCoxeterSystem n).length v = k →
      (∀ a b : Fin n,
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ u i).card ≤
          (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ v i).card) →
      (permCoxeterSystem n).BruhatLE u v from H _ u v rfl h
  intro k
  induction k with
  | zero =>
    intro u v hv hrank
    obtain rfl : v = 1 := (permCoxeterSystem n).length_eq_zero_iff.mp hv
    have hle : ∀ i : Fin n, (u i : ℕ) ≤ i.val := fun i ↦ by
      by_cases hi : i.val + 1 < n
      · let b : Fin n := ⟨i.val + 1, hi⟩
        have h0 : (Finset.univ.filter fun x : Fin n ↦ x ≤ i ∧ b ≤ (1 : Perm (Fin n)) x).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ ⟨hxi, hbx⟩ ↦ by
            simp only [coe_one, id_eq, Fin.le_def, b] at hxi hbx; omega)
        have hu0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h0 ▸ hrank i b))
        have hnot : ¬ b ≤ u i := fun hbi ↦ by
          have hmem : i ∈ Finset.univ.filter fun x : Fin n ↦ x ≤ i ∧ b ≤ u x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hbi⟩
          simp [hu0] at hmem
        simp only [Fin.le_def, b] at hnot; omega
      · have := (u i).isLt; omega
    obtain rfl : u = 1 := by
      have hsum : ∑ i : Fin n, (u i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
        Equiv.sum_comp u (fun x : Fin n ↦ (x : ℕ))
      ext i; exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum i (Finset.mem_univ i)
    exact (permCoxeterSystem n).bruhatLE_refl 1
  | succ k ih =>
    intro u v hv hrank
    have hvne : v ≠ 1 := fun h1 ↦ by rw [h1, CoxeterSystem.length_one] at hv; omega
    obtain ⟨j, hj⟩ := (permCoxeterSystem n).exists_rightDescent_of_ne_one hvne
    have hvdesc : v (strandSucc j) < v (strand j) := isRightDescent_permCoxeterSystem_iff.mp hj
    have hvslen : (permCoxeterSystem n).length (v * transposition j) = k := by
      have := (permCoxeterSystem n).isRightDescent_iff.mp hj
      rw [permCoxeterSystem_simple] at this; omega
    have hlt_strand : strand j < strandSucc j := Fin.lt_def.mpr (by simp)
    have hother : ∀ (w : Perm (Fin n)) {a : Fin n}, a ≠ strand j → ∀ b : Fin n,
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ (w * transposition j) i).card =
          (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ w i).card := fun w {a} ha b ↦ by
      rw [transposition_eq_swap]
      refine card_rank_mul_swap_eq_of_lt_or_le w hlt_strand ?_ b
      rcases lt_or_gt_of_ne ha with hap | hpa
      · exact Or.inl hap
      · exact Or.inr (Fin.le_def.mpr (by
          have : (strand j).val < a.val := hpa; simp only [val_strand, val_strandSucc] at this ⊢
          omega))
    rcases lt_or_gt_of_ne (u.injective.ne (strand_ne_strandSucc j)) with huasc | hudesc
    · have hrank' : ∀ a b : Fin n,
          (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ u i).card ≤
            (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ (v * transposition j) i).card := by
        intro a b
        by_cases ha : a = strand j
        · subst ha
          rw [card_rank_at_point u (strand j) b, card_rank_mul_transposition_at_strand v j b]
          have hq := hrank (strandSucc j) b
          rw [card_rank_at_strandSucc u j b, card_rank_at_strandSucc v j b] at hq
          exact rank_step_arith (card_rank_lt_le_of_rank_le hrank (strand j) b) huasc hq
        · rw [hother v ha b]; exact hrank a b
      have hstep : (permCoxeterSystem n).BruhatLE (v * transposition j) v := by
        simpa [permCoxeterSystem_simple] using
          ((permCoxeterSystem n).bruhatStep_mul_simple_of_isRightDescent j hj).bruhatLE
      exact (ih u (v * transposition j) hvslen hrank').trans hstep
    · have hrank' : ∀ a b : Fin n,
          (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ (u * transposition j) i).card ≤
            (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ (v * transposition j) i).card := by
        intro a b
        by_cases ha : a = strand j
        · subst ha
          rw [card_rank_mul_transposition_at_strand u j b,
            card_rank_mul_transposition_at_strand v j b]
          have hq := hrank (strandSucc j) b
          rw [card_rank_at_strandSucc u j b, card_rank_at_strandSucc v j b,
            add_right_comm _ (if b ≤ u (strand j) then 1 else 0)] at hq
          exact rank_step_arith (card_rank_lt_le_of_rank_le hrank (strand j) b) hudesc hq
        · rw [hother u ha b, hother v ha b]; exact hrank a b
      have hnotdesc : ¬ (permCoxeterSystem n).IsRightDescent (v * transposition j) j := by
        rw [isRightDescent_permCoxeterSystem_iff, mul_apply, mul_apply, transposition_apply_strand,
          transposition_apply_strandSucc]
        exact not_lt.mpr hvdesc.le
      have hlift := (ih _ _ hvslen hrank').mul_simple_of_not_isRightDescent j hnotdesc
      simpa only [permCoxeterSystem_simple, mul_transposition_mul_self] using hlift

/-- **Upper rank-matrix characterization of strong Bruhat order** on `Equiv.Perm (Fin n)`. -/
theorem bruhatLE_permCoxeterSystem_iff_rank_le {n : ℕ} (u v : Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ a b : Fin n,
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ u i).card ≤
          (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ v i).card :=
  ⟨fun huv ↦ by
      rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at huv
      induction huv with
      | refl => exact fun _ _ ↦ le_rfl
      | tail _ hs ih => exact fun a b ↦ (ih a b).trans (rank_le_of_bruhatStep hs a b),
    bruhatLE_of_rank_le⟩

/-- **Ehresmann–Björner–Brenti Tableau Criterion**: two permutations $u, v \in \mathfrak{S}_n$
satisfy $u \le v$ in strong Bruhat order if and only if $u$ lies below $v$ in prefix-tableau Gale
order. -/
theorem bruhatLE_permCoxeterSystem_iff_wordTableauLe {n : ℕ} (u v : Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔ Function.WordTableauLe (u : Fin n → Fin n) v := by
  rw [bruhatLE_permCoxeterSystem_iff_rank_le,
    Function.wordTableauLe_iff_rank_le_of_injective u.injective v.injective]

/-- **Lower rank-matrix characterization of strong Bruhat order** on `Equiv.Perm (Fin n)`. -/
theorem bruhatLE_permCoxeterSystem_iff_rank_ge {n : ℕ} (u v : Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ a b : Fin n,
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ v i ≤ b).card ≤
          (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ u i ≤ b).card := by
  rw [bruhatLE_permCoxeterSystem_iff_wordTableauLe,
    Function.wordTableauLe_iff_rank_ge_of_injective u.injective v.injective]

/-- Strong Bruhat order on `Equiv.Perm (Fin n)` is decidable via the rank-matrix criterion. -/
instance instDecidableRelBruhatLE (n : ℕ) :
    DecidableRel (permCoxeterSystem n).BruhatLE :=
  fun u v ↦ decidable_of_iff _ (bruhatLE_permCoxeterSystem_iff_rank_le u v).symm

end Equiv.Perm

/-! ### Section 4: Eulerian Alternating Sum and Bruhat Möbius Inversion -/

namespace CoxeterSystem

section BruhatEulerMobius

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem not_isRightDescent_mul_simple_of_isRightDescent {w : W} {i : B}
    (hw : cs.IsRightDescent w i) : ¬ cs.IsRightDescent (w * cs.simple i) i := by
  rw [cs.not_isRightDescent_iff, mul_assoc, cs.simple_mul_simple_self, mul_one]
  have := cs.isRightDescent_iff.mp hw; omega

private theorem isRightDescent_mul_simple_of_not_isRightDescent {w : W} {i : B}
    (hw : ¬ cs.IsRightDescent w i) : cs.IsRightDescent (w * cs.simple i) i := by
  rw [cs.isRightDescent_iff, mul_assoc, cs.simple_mul_simple_self, mul_one]
  exact (cs.not_isRightDescent_iff.mp hw).symm

private theorem neg_one_pow_sub_eq_mul {R : Type*} [CommRing R] {a b : ℕ} (h : a ≤ b) :
    (-1 : R) ^ (b - a) = (-1 : R) ^ a * (-1 : R) ^ b := by
  calc
    (-1 : R) ^ (b - a) = ((-1 : R) ^ a * (-1 : R) ^ a) * (-1 : R) ^ (b - a) := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : R) ^ a * (-1 : R) ^ b := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h]

/-- **Eulerian alternating-sign sum on a closed Bruhat interval**: for any finite Coxeter system
and any $w, u \in W$, $\sum_{v \in [w, u]} (-1)^{\ell(v)}$ equals $(-1)^{\ell(w)}$ when $w = u$
and $0$ otherwise. -/
theorem sum_neg_one_pow_length_bruhatInterval [Fintype W] [DecidableEq W]
    [DecidableRel cs.BruhatLE] {R : Type*} [CommRing R] (w u : W) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
        (-1 : R) ^ cs.length v =
      if w = u then (-1 : R) ^ cs.length w else 0 := by
  classical
  suffices H : ∀ k : ℕ, ∀ w u : W, cs.length u = k →
      ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
          (-1 : R) ^ cs.length v =
        if w = u then (-1 : R) ^ cs.length w else 0 from H _ w u rfl
  intro k
  induction k with
  | zero =>
    intro w u hu
    obtain rfl : u = 1 := cs.length_eq_zero_iff.mp hu
    by_cases hw1 : w = 1
    · subst hw1
      have hfilt : (Finset.univ.filter fun v ↦ cs.BruhatLE 1 v ∧ cs.BruhatLE v 1) = {1} := by
        ext v; simp [cs.bruhatLE_one_iff]
      rw [hfilt, Finset.sum_singleton]; simp
    · have hfilt : (Finset.univ.filter fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v 1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun v _ ⟨hwv, hv1⟩ ↦
          hw1 (cs.bruhatLE_one_iff.mp (cs.bruhatLE_one_iff.mp hv1 ▸ hwv))
      rw [hfilt, Finset.sum_empty]; simp [hw1]
  | succ k ih =>
    intro w u hu
    by_cases hwu_eq : w = u
    · subst hwu_eq
      have hfilt : (Finset.univ.filter fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v w) = {w} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h₁, h₂⟩ ↦ h₂.antisymm h₁,
          fun h ↦ by subst h; exact ⟨cs.bruhatLE_refl _, cs.bruhatLE_refl _⟩⟩
      rw [hfilt, Finset.sum_singleton]; simp
    · simp only [hwu_eq, ↓reduceIte]
      by_cases hwu : cs.BruhatLE w u
      · have hune : u ≠ 1 := fun h1 ↦ by rw [h1, cs.length_one] at hu; omega
        obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hune
        have huslen : cs.length (u * cs.simple i) = k := by
          have := cs.isRightDescent_iff.mp hi; omega
        have hcase1 : ∀ x : W, ¬ cs.IsRightDescent x i →
            ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE x v ∧ cs.BruhatLE v u),
                (-1 : R) ^ cs.length v = 0 := by
          intro x hx
          let I := Finset.univ.filter fun v ↦ cs.BruhatLE x v ∧ cs.BruhatLE v u
          let A := I.filter fun v ↦ ¬ cs.IsRightDescent v i
          let B := I.filter fun v ↦ cs.IsRightDescent v i
          have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
          have hAB_union : A ∪ B = I := by
            ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
          have hsumB : ∑ v ∈ B, (-1 : R) ^ cs.length v =
              ∑ v ∈ A, (-1 : R) ^ cs.length (v * cs.simple i) :=
            (Finset.sum_bij (fun v _ ↦ v * cs.simple i)
              (fun v hv ↦ by
                simp only [A, B, I, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                exact ⟨⟨hv.1.1.bruhatLE_mul_simple hx, hv.1.2.mul_simple_of_isRightDescent i hi⟩,
                  cs.isRightDescent_mul_simple_of_not_isRightDescent hv.2⟩)
              (fun _ _ _ _ h ↦ mul_right_cancel h)
              (fun v hv ↦ by
                simp only [A, B, I, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                exact ⟨v * cs.simple i, ⟨⟨hv.1.1.bruhatLE_mul_simple hx,
                    hv.1.2.mul_simple_of_isRightDescent i hi⟩,
                  cs.not_isRightDescent_mul_simple_of_isRightDescent hv.2⟩,
                  by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]⟩)
              (fun _ _ ↦ rfl)).symm
          change ∑ v ∈ I, (-1 : R) ^ cs.length v = 0
          rw [← hAB_union, Finset.sum_union hAB_disj, hsumB, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          rw [cs.not_isRightDescent_iff.mp (Finset.mem_filter.mp hv).2, pow_succ, mul_neg_one,
            add_neg_cancel]
        by_cases hwi : cs.IsRightDescent w i
        · have hws_le_w : cs.BruhatLE (w * cs.simple i) w :=
            (cs.bruhatStep_mul_simple_of_isRightDescent i hwi).bruhatLE
          have hus_le_u : cs.BruhatLE (u * cs.simple i) u :=
            (cs.bruhatStep_mul_simple_of_isRightDescent i hi).bruhatLE
          have hws_ne_us : w * cs.simple i ≠ u * cs.simple i := fun h ↦ hwu_eq (mul_right_cancel h)
          have hw_ne_us : w ≠ u * cs.simple i := fun h ↦
            cs.not_isRightDescent_mul_simple_of_isRightDescent hi (h ▸ hwi)
          let Iwu := Finset.univ.filter fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u
          let Iwsu := Finset.univ.filter fun v ↦ cs.BruhatLE (w * cs.simple i) v ∧ cs.BruhatLE v u
          let Iwus := Finset.univ.filter fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v (u * cs.simple i)
          let Iwsus := Finset.univ.filter fun v ↦
            cs.BruhatLE (w * cs.simple i) v ∧ cs.BruhatLE v (u * cs.simple i)
          have hsub1 : Iwu ⊆ Iwsu := fun v hv ↦ by
            simp only [Iwu, Iwsu, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact ⟨hws_le_w.trans hv.1, hv.2⟩
          have hsub2 : Iwus ⊆ Iwsus := fun v hv ↦ by
            simp only [Iwus, Iwsus, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact ⟨hws_le_w.trans hv.1, hv.2⟩
          have hsdiff : Iwsu \ Iwu = Iwsus \ Iwus := by
            ext z
            simp only [Iwsu, Iwu, Iwsus, Iwus, Finset.mem_sdiff, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine ⟨fun ⟨⟨hwsz, hzu⟩, hnot⟩ ↦ ?_,
              fun ⟨⟨hwsz, hzus⟩, hnot⟩ ↦
                ⟨⟨hwsz, hzus.trans hus_le_u⟩, fun ⟨hwz, _⟩ ↦ hnot ⟨hwz, hzus⟩⟩⟩
            have hnotwz : ¬ cs.BruhatLE w z := fun hwz ↦ hnot ⟨hwz, hzu⟩
            have hznot : ¬ cs.IsRightDescent z i := fun hzi ↦ hnotwz <| by
              simpa only [mul_assoc, cs.simple_mul_simple_self, mul_one] using
                hwsz.mul_simple_of_isRightDescent i hzi
            exact ⟨⟨hwsz, hzu.bruhatLE_mul_simple hznot⟩, fun ⟨hwz, _⟩ ↦ hnotwz hwz⟩
          have hsum1 := Finset.sum_sdiff hsub1 (f := fun v ↦ (-1 : R) ^ cs.length v)
          have hsum2 := Finset.sum_sdiff hsub2 (f := fun v ↦ (-1 : R) ^ cs.length v)
          have hIwsu := hcase1 (w * cs.simple i)
            (cs.not_isRightDescent_mul_simple_of_isRightDescent hwi)
          have hIwsus : ∑ v ∈ Iwsus, (-1 : R) ^ cs.length v = 0 := by
            simpa only [Iwsus, hws_ne_us, ↓reduceIte] using
              ih (w * cs.simple i) (u * cs.simple i) huslen
          have hIwus : ∑ v ∈ Iwus, (-1 : R) ^ cs.length v = 0 := by
            simpa only [Iwus, hw_ne_us, ↓reduceIte] using ih w (u * cs.simple i) huslen
          rw [hsdiff, hIwsu] at hsum1; rw [hIwsus, hIwus, add_zero] at hsum2
          rwa [hsum2, zero_add] at hsum1
        · exact hcase1 w hwi
      · have hfilt : (Finset.univ.filter fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun _ _ ⟨hwv, hvu⟩ ↦ hwu (hwv.trans hvu)
        rw [hfilt, Finset.sum_empty]

/-- **Normalized Eulerian alternating sum on a closed Bruhat interval**:
$\sum_{v \in [w, u]} (-1)^{\ell(v) - \ell(w)} = \delta_{w, u}$. -/
theorem sum_neg_one_pow_length_sub_bruhatInterval [Fintype W] [DecidableEq W]
    [DecidableRel cs.BruhatLE] {R : Type*} [CommRing R] (w u : W) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
        (-1 : R) ^ (cs.length v - cs.length w) =
      if w = u then 1 else 0 := by
  have hmul :
      ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
          (-1 : R) ^ (cs.length v - cs.length w) =
        (-1 : R) ^ cs.length w *
          ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
            (-1 : R) ^ cs.length v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦
      neg_one_pow_sub_eq_mul (Finset.mem_filter.mp hv).2.1.length_le
  rw [hmul, cs.sum_neg_one_pow_length_bruhatInterval w u]
  split_ifs
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · simp

/-- **Top-normalized Eulerian alternating sum on a closed Bruhat interval**:
$\sum_{v \in [w, u]} (-1)^{\ell(u) - \ell(v)} = \delta_{w, u}$. -/
theorem sum_neg_one_pow_length_sub_top_bruhatInterval [Fintype W] [DecidableEq W]
    [DecidableRel cs.BruhatLE] {R : Type*} [CommRing R] (w u : W) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
        (-1 : R) ^ (cs.length u - cs.length v) =
      if w = u then 1 else 0 := by
  have hmul :
      ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
          (-1 : R) ^ (cs.length u - cs.length v) =
        (-1 : R) ^ cs.length u *
          ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
            (-1 : R) ^ cs.length v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [neg_one_pow_sub_eq_mul (Finset.mem_filter.mp hv).2.2.length_le, mul_comm]
  rw [hmul, cs.sum_neg_one_pow_length_bruhatInterval w u]
  split_ifs with h
  · subst h; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · simp

/-- Vanishing of the Eulerian alternating sum on any off-diagonal closed Bruhat interval. -/
theorem sum_neg_one_pow_length_sub_bruhatInterval_of_ne [Fintype W] [DecidableRel cs.BruhatLE]
    {R : Type*} [CommRing R] {w u : W} (hne : w ≠ u) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
        (-1 : R) ^ (cs.length v - cs.length w) = 0 := by
  classical
  simpa [hne] using cs.sum_neg_one_pow_length_sub_bruhatInterval (R := R) w u

/-- On any nontrivial closed Bruhat interval $[w, u]$ ($w \ne u$) in a finite Coxeter group, the
elements of even length and odd length are equinumerous. -/
theorem card_bruhatInterval_even_eq_odd [Fintype W] [DecidableRel cs.BruhatLE] {w u : W}
    (hne : w ≠ u) :
    (Finset.univ.filter fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u ∧ Even (cs.length v)).card =
      (Finset.univ.filter fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u ∧ Odd (cs.length v)).card := by
  classical
  have hsum : ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
      (-1 : ℤ) ^ cs.length v = 0 := by
    simpa [hne] using cs.sum_neg_one_pow_length_bruhatInterval (R := ℤ) w u
  let I := Finset.univ.filter fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u
  let E := I.filter fun v ↦ Even (cs.length v)
  let O := I.filter fun v ↦ Odd (cs.length v)
  have hdisj : Disjoint E O :=
    Finset.disjoint_filter.mpr fun _ _ he ho ↦ (Nat.not_odd_iff_even.mpr he) ho
  have hunion : E ∪ O = I := by
    ext v; simp only [E, O, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
      (Nat.even_or_odd (cs.length v)).elim (fun he ↦ Or.inl ⟨h, he⟩) (fun ho ↦ Or.inr ⟨h, ho⟩)⟩
  have hE : ∑ v ∈ E, (-1 : ℤ) ^ cs.length v = (E.card : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ Even.neg_one_pow (Finset.mem_filter.mp hv).2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hO : ∑ v ∈ O, (-1 : ℤ) ^ cs.length v = -(O.card : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ Odd.neg_one_pow (Finset.mem_filter.mp hv).2,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hEq : (E.card : ℤ) = (O.card : ℤ) := by
    have : (E.card : ℤ) + -(O.card : ℤ) = 0 := by
      rw [← hE, ← hO, ← Finset.sum_union hdisj, hunion]; exact hsum
    omega
  have hE' : E = Finset.univ.filter fun v ↦
      cs.BruhatLE w v ∧ cs.BruhatLE v u ∧ Even (cs.length v) := by
    ext v; simp [E, I, and_assoc]
  have hO' : O = Finset.univ.filter fun v ↦
      cs.BruhatLE w v ∧ cs.BruhatLE v u ∧ Odd (cs.length v) := by
    ext v; simp [O, I, and_assoc]
  rw [← hE', ← hO']
  exact Int.ofNat.inj hEq

private theorem sum_bruhat_double_exchange [Fintype W] [DecidableRel cs.BruhatLE]
    {A : Type*} [AddCommGroup A] (c : W → W → ℤ) (h : W → A) (w : W) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v),
        ∑ u ∈ Finset.univ.filter (fun u ↦ cs.BruhatLE v u), c v u • h u =
      ∑ u : W, (∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u), c v u) •
        h u := by
  have h1 :
      ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v),
          ∑ u ∈ Finset.univ.filter (fun u ↦ cs.BruhatLE v u), c v u • h u =
        ∑ v : W, ∑ u : W, if cs.BruhatLE w v ∧ cs.BruhatLE v u then c v u • h u else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hwv : cs.BruhatLE w v <;> simp [hwv, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_smul, Finset.sum_filter]

/-- **Bruhat Möbius inversion** over an additive abelian group: for functions $f, g : W \to A$ on
a finite Coxeter group, $f(w) = \sum_{v \ge w} g(v)$ for all $w$ if and only if
$g(w) = \sum_{v \ge w} (-1)^{\ell(v) - \ell(w)} f(v)$ for all $w$. -/
theorem bruhatMobius_iff [Fintype W] [DecidableRel cs.BruhatLE] {A : Type*} [AddCommGroup A]
    (f g : W → A) :
    (∀ w : W, f w = ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v), g v) ↔
      (∀ w : W, g w = ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v),
        ((-1 : ℤ) ^ (cs.length v - cs.length w)) • f v) := by
  classical
  refine ⟨fun hf w ↦ ?_, fun hg w ↦ ?_⟩
  · calc
      g w = ∑ u : W, (∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
          (-1 : ℤ) ^ (cs.length v - cs.length w)) • g u := by
        simp [cs.sum_neg_one_pow_length_sub_bruhatInterval (R := ℤ)]
      _ = ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v),
            ∑ u ∈ Finset.univ.filter (fun u ↦ cs.BruhatLE v u),
              ((-1 : ℤ) ^ (cs.length v - cs.length w)) • g u :=
        (cs.sum_bruhat_double_exchange (fun v _ ↦ (-1 : ℤ) ^ (cs.length v - cs.length w)) g w).symm
      _ = ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v),
            ((-1 : ℤ) ^ (cs.length v - cs.length w)) • f v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hf v, Finset.smul_sum]
  · calc
      f w = ∑ u : W, (∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v ∧ cs.BruhatLE v u),
          (-1 : ℤ) ^ (cs.length u - cs.length v)) • f u := by
        simp [cs.sum_neg_one_pow_length_sub_top_bruhatInterval (R := ℤ)]
      _ = ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v),
            ∑ u ∈ Finset.univ.filter (fun u ↦ cs.BruhatLE v u),
              ((-1 : ℤ) ^ (cs.length u - cs.length v)) • f u :=
        (cs.sum_bruhat_double_exchange (fun v u ↦ (-1 : ℤ) ^ (cs.length u - cs.length v)) f w).symm
      _ = ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v), g v :=
        Finset.sum_congr rfl fun v _ ↦ (hg v).symm

/-- **Bruhat Möbius inversion** over a commutative ring: for functions $f, g : W \to R$ on a finite
Coxeter group, $f(w) = \sum_{v \ge w} g(v)$ for all $w$ if and only if
$g(w) = \sum_{v \ge w} (-1)^{\ell(v) - \ell(w)} f(v)$ for all $w$. -/
theorem bruhatMobius_ring_iff [Fintype W] [DecidableRel cs.BruhatLE] {R : Type*} [CommRing R]
    (f g : W → R) :
    (∀ w : W, f w = ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v), g v) ↔
      (∀ w : W, g w = ∑ v ∈ Finset.univ.filter (fun v ↦ cs.BruhatLE w v),
        (-1 : R) ^ (cs.length v - cs.length w) * f v) := by
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    cs.bruhatMobius_iff f g

end BruhatEulerMobius

end CoxeterSystem

namespace Equiv.Perm

/-- Specialization of the Eulerian alternating-sign identity to `TauCeti.permCoxeterSystem n`. -/
theorem sum_neg_one_pow_length_sub_bruhatInterval_perm {n : ℕ}
    [DecidableRel (permCoxeterSystem n).BruhatLE] {R : Type*} [CommRing R]
    (w u : Perm (Fin n)) :
    ∑ v ∈ Finset.univ.filter (fun v ↦
        (permCoxeterSystem n).BruhatLE w v ∧ (permCoxeterSystem n).BruhatLE v u),
        (-1 : R) ^ ((permCoxeterSystem n).length v - (permCoxeterSystem n).length w) =
      if w = u then 1 else 0 :=
  (permCoxeterSystem n).sum_neg_one_pow_length_sub_bruhatInterval w u

/-- Specialization of additive Bruhat Möbius inversion to `TauCeti.permCoxeterSystem n`. -/
theorem bruhatMobius_perm_iff {n : ℕ} [DecidableRel (permCoxeterSystem n).BruhatLE]
    {A : Type*} [AddCommGroup A] (f g : Perm (Fin n) → A) :
    (∀ w, f w = ∑ v ∈ Finset.univ.filter (fun v ↦ (permCoxeterSystem n).BruhatLE w v), g v) ↔
      (∀ w, g w = ∑ v ∈ Finset.univ.filter (fun v ↦ (permCoxeterSystem n).BruhatLE w v),
        ((-1 : ℤ) ^ ((permCoxeterSystem n).length v - (permCoxeterSystem n).length w)) • f v) :=
  (permCoxeterSystem n).bruhatMobius_iff f g

/-- Specialization of commutative-ring Bruhat Möbius inversion to `TauCeti.permCoxeterSystem n`. -/
theorem bruhatMobius_perm_ring_iff {n : ℕ} [DecidableRel (permCoxeterSystem n).BruhatLE]
    {R : Type*} [CommRing R] (f g : Perm (Fin n) → R) :
    (∀ w, f w = ∑ v ∈ Finset.univ.filter (fun v ↦ (permCoxeterSystem n).BruhatLE w v), g v) ↔
      (∀ w, g w = ∑ v ∈ Finset.univ.filter (fun v ↦ (permCoxeterSystem n).BruhatLE w v),
        (-1 : R) ^ ((permCoxeterSystem n).length v - (permCoxeterSystem n).length w) * f v) :=
  (permCoxeterSystem n).bruhatMobius_ring_iff f g

end Equiv.Perm
