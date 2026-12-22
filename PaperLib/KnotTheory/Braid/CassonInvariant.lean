module

public import PaperLib.KnotTheory.BraidWord.SeifertEquivalence
public import PaperLib.KnotTheory.Braid.BraidIndex
public import PaperLib.KnotTheory.PDCode.LinkingNumber.Basic
public import PaperLib.KnotTheory.SeifertMatrix.Nonsingular

import PaperLib.KnotTheory.Braid.HomflySkein
import PaperLib.KnotTheory.PDCode.LinkingNumber.Invariance
import PaperLib.KnotTheory.SeifertMatrix.ConwayCoeff
import Mathlib.Algebra.TrivSqZeroExt.Basic
import TauCeti.KnotTheory.BraidWord.ClosingArcs
import TauCeti.KnotTheory.BraidWord.FreeCancellation.Closure
import TauCeti.KnotTheory.BraidWord.StrandIncl
import TauCeti.KnotTheory.Markov.Closure
import TauCeti.KnotTheory.Markov.Skein

/-!
# Total Linking Number, Low-Degree Conway Coefficients, Casson Invariant, and Braided Genus

Closed-braid total linking number via strand-height component tracking and inversion parity,
low-degree Conway coefficients via `TauCeti.MarkovBraid.eq_of_skein` over `TrivSqZeroExt ℤ ℤ`,
the Casson invariant with the braided Polyak–Viro skein relation and classical evaluations, and
canonical algebraic and braided Seifert genera with the Bennequin–Stallings genus formula.

## Main declarations

- **Total linking number**: `PaperLib.BraidWord.even_doubledTotalLinkingNumber_closure`,
  `PaperLib.MarkovBraid.totalLinkingNumber`, `PaperLib.MarkovQuotient.totalLinkingNumber`,
  `PaperLib.MarkovEquiv.totalLinkingNumber_eq`,
  `PaperLib.BraidWord.neg_countP_neg_one_le_two_mul_totalLinkingNumber`,
  `PaperLib.BraidWord.neg_div_two_le_totalLinkingNumber`,
  `PaperLib.BraidWord.IsPositive.totalLinkingNumber_nonneg`.
- **Low-degree Conway coefficients**: `PaperLib.MarkovBraid.coeff_zero_conwayPolynomial`,
  `PaperLib.MarkovBraid.coeff_one_conwayPolynomial`,
  `PaperLib.MarkovBraid.IsKnot.coeff_zero_conwayPolynomial`,
  `PaperLib.MarkovBraid.IsKnot.coeff_one_conwayPolynomial`.
- **Casson invariant**: `PaperLib.MarkovBraid.cassonInvariant`,
  `PaperLib.MarkovQuotient.cassonInvariant`, `PaperLib.MarkovBraid.cassonInvariant_connectedSum`,
  `PaperLib.MarkovBraid.cassonInvariant_skein`,
  `PaperLib.MarkovBraid.cassonInvariant_mul_sigma_sq`,
  `PaperLib.MarkovBraid.cassonInvariant_twoStrand_odd`,
  `PaperLib.MarkovBraid.cassonInvariant_iteratedTrefoil`.
- **Algebraic & braided Seifert genus**: `PaperLib.MarkovBraid.algebraicGenus`,
  `PaperLib.MarkovBraid.braidSeifertGenus`, `PaperLib.BraidWord.UsesAllLevels.of_isKnot`,
  `PaperLib.BraidWord.IsHomogeneous.two_mul_braidSeifertGenus_eq_sub`,
  `PaperLib.BraidWord.IsPositive.two_mul_braidSeifertGenus_eq_sub`,
  `PaperLib.BraidWord.IsNegative.two_mul_braidSeifertGenus_eq_sub`,
  `PaperLib.BraidWord.IsHomogeneous.braidSeifertGenus_eq_algebraicGenus`,
  `PaperLib.MarkovBraid.braidSeifertGenus_twoStrand_odd`,
  `PaperLib.MarkovBraid.braidSeifertGenus_iteratedTrefoil`.
-/

public noncomputable section

open scoped Finset Matrix Polynomial

namespace PaperLib

open TauCeti

/-! ### Section 1: Braid Total Linking Number -/

namespace BraidWord

open TauCeti.BraidWord TauCeti.BraidGroup Equiv Equiv.Perm PDCode OrientedPDCode

section HeightComponents

variable {n : ℕ} (w : BraidWord n)

private def heightComponent (k : ℕ) (p : Fin n) : w.closure.Component :=
  w.strandComponent ((upwardPerm (w.take k))⁻¹ p)

private theorem heightComponent_zero (p : Fin n) :
    heightComponent w 0 p = w.strandComponent p := by simp [heightComponent]

private theorem heightComponent_length (p : Fin n) :
    heightComponent w w.length p = w.strandComponent p := by
  simp only [heightComponent, List.take_length, upwardPerm_eq_inv_permHom_toBraid, inv_inv,
    strandComponent_eq_iff]
  exact sameCycle_apply_left.mpr (SameCycle.refl _ p)

private theorem heightComponent_succ {k : ℕ} (hk : k < w.length) (p : Fin n) :
    heightComponent w (k + 1) p = heightComponent w k (transposition w[k].1 p) := by
  simp only [heightComponent, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    upwardPerm_append, upwardPerm_cons, upwardPerm_nil, one_mul, mul_inv_rev,
    inv_eq_of_mul_eq_one_right (transposition_mul_self w[k].1), Perm.mul_apply]

private theorem heightComponent_eq_of_crossingsAt_outside {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ w.length) {p : Fin n} (hout : ∀ x ∈ w.crossingsAt p, x.val < a ∨ b ≤ x.val) :
    heightComponent w a p = heightComponent w b p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : a + d < w.length := by omega
    have hnot : (⟨a + d, hlt⟩ : Fin w.length) ∉ w.crossingsAt p := fun hmem ↦ by
      rcases hout ⟨a + d, hlt⟩ hmem with h | h <;> dsimp only at h <;> omega
    rw [w.mem_crossingsAt, not_or] at hnot
    rw [← Nat.add_assoc, heightComponent_succ w hlt, transposition_eq_swap,
      Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
    exact ih (Nat.le_add_right a d) (by omega) fun x hx ↦
      (hout x hx).imp_right fun h ↦ by omega

private theorem heightComponent_succ_eq_nextCrossing {j : Fin w.length} {p : Fin n}
    (hj : j ∈ w.crossingsAt p) :
    heightComponent w (j.val + 1) p = heightComponent w (w.nextCrossing p j).val p := by
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hj
  have hpair := List.pairwise_iff_getElem.mp
    (List.sortedLT_iff_pairwise.mp (w.sortedLT_crossingsAt p))
  have hmono {a b : ℕ} (ha : a < (w.crossingsAt p).length) (hb : b < (w.crossingsAt p).length)
      (hab : a ≤ b) : (w.crossingsAt p)[a].val ≤ (w.crossingsAt p)[b].val :=
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (Fin.lt_def.mp (hpair a b ha hb h)).le
  have hnext : w.nextCrossing p j =
      (w.crossingsAt p)[(r + 1) % (w.crossingsAt p).length]'(Nat.mod_lt _ (by omega)) :=
    hget ▸ w.nextCrossing_apply_getElem p r hr
  have hval_j : (w.crossingsAt p)[r].val = j.val := congrArg Fin.val hget
  by_cases hlast : r + 1 < (w.crossingsAt p).length
  · have hnext' : w.nextCrossing p j = (w.crossingsAt p)[r + 1]'hlast := by
      rw [hnext]; congr 1; exact Nat.mod_eq_of_lt hlast
    have hval_n : (w.crossingsAt p)[r + 1].val = (w.nextCrossing p j).val :=
      congrArg Fin.val hnext'.symm
    have hlt : j.val < (w.nextCrossing p j).val := by
      rw [← hval_j, ← hval_n]; exact hpair r (r + 1) hr hlast (Nat.lt_succ_self r)
    refine heightComponent_eq_of_crossingsAt_outside w hlt (w.nextCrossing p j).isLt.le
      fun x hx ↦ ?_
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    rcases le_or_gt s r with hsr | hsr
    · exact Or.inl (by have := hmono hs hr hsr; omega)
    · exact Or.inr (by have := hmono hlast hs (by omega); omega)
  · have hnext' : w.nextCrossing p j = (w.crossingsAt p)[0]'(by omega) := by
      rw [hnext]; congr 1; rw [show r + 1 = (w.crossingsAt p).length by omega, Nat.mod_self]
    have hval_n : (w.crossingsAt p)[0].val = (w.nextCrossing p j).val :=
        congrArg Fin.val hnext'.symm
    have htop : heightComponent w (j.val + 1) p = heightComponent w w.length p :=
      heightComponent_eq_of_crossingsAt_outside w j.isLt le_rfl fun x hx ↦ by
        obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
        exact Or.inl (by have := hmono hs hr (by omega); omega)
    have hbot : heightComponent w 0 p = heightComponent w (w.nextCrossing p j).val p :=
      heightComponent_eq_of_crossingsAt_outside w (Nat.zero_le _) (w.nextCrossing p j).isLt.le
        fun x hx ↦ by
          obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
          exact Or.inr (by have := hmono (by omega) hs (Nat.zero_le s); omega)
    rw [htop, heightComponent_length, ← heightComponent_zero, hbot]

private def halfEdgeHeightComp (x : Fin (4 * w.length)) : w.closure.Component :=
  let js := (crossingSlotEquiv w.length).symm x
  match js.2 with
  | ⟨0, _⟩ => heightComponent w js.1.val (strandSucc w[js.1.val].1)
  | ⟨1, _⟩ => heightComponent w (js.1.val + 1) (strandSucc w[js.1.val].1)
  | ⟨2, _⟩ => heightComponent w (js.1.val + 1) (strand w[js.1.val].1)
  | ⟨3, _⟩ => heightComponent w js.1.val (strand w[js.1.val].1)

private theorem halfEdgeHeightComp_crossing_outgoingSlot {j : Fin w.length} {p : Fin n}
    (hj : j ∈ w.crossingsAt p) :
    halfEdgeHeightComp w (w.closure.crossing j (w.outgoingSlot j p)) =
      heightComponent w (j.val + 1) p := by
  rcases w.mem_crossingsAt.mp hj with rfl | rfl <;> simp [halfEdgeHeightComp]

private theorem halfEdgeHeightComp_crossing_incomingSlot {j : Fin w.length} {p : Fin n}
    (hj : j ∈ w.crossingsAt p) :
    halfEdgeHeightComp w (w.closure.crossing j (w.incomingSlot j p)) =
      heightComponent w j.val p := by
  rcases w.mem_crossingsAt.mp hj with rfl | rfl <;> simp [halfEdgeHeightComp]

private theorem halfEdgeHeightComp_crossingTurn (x : Fin (4 * w.length)) :
    halfEdgeHeightComp w (w.closure.crossingTurn x) = halfEdgeHeightComp w x := by
  obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv w.length).surjective x
  have hturn : w.closure.crossingTurn (crossingSlotEquiv w.length (j, s)) =
      crossingSlotEquiv w.length (j, oppositeCrossingSlot s) := by
    simpa [crossing_apply, crossing_closure] using w.closure.toPDCode.crossingTurn_crossing j s
  rw [hturn]
  fin_cases s <;>
    simp [halfEdgeHeightComp, oppositeCrossingSlot_apply, heightComponent_succ w j.isLt]

private theorem halfEdgeHeightComp_edgePair (x : Fin (4 * w.length)) :
    halfEdgeHeightComp w (w.closure.edgePair.val x) = halfEdgeHeightComp w x := by
  obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv w.length).surjective x
  have hout (p : Fin n) (hj : j ∈ w.crossingsAt p) :
      halfEdgeHeightComp w (w.closure.edgePair.val (w.closure.crossing j (w.outgoingSlot j p))) =
        halfEdgeHeightComp w (w.closure.crossing j (w.outgoingSlot j p)) := by
    rw [w.edgePair_closure_outgoingSlot hj,
      halfEdgeHeightComp_crossing_incomingSlot w (w.nextCrossing_mem_crossingsAt_iff.mpr hj),
      halfEdgeHeightComp_crossing_outgoingSlot w hj, heightComponent_succ_eq_nextCrossing w hj]
  have hin (p : Fin n) (hj : j ∈ w.crossingsAt p) :
      halfEdgeHeightComp w (w.closure.edgePair.val (w.closure.crossing j (w.incomingSlot j p))) =
        halfEdgeHeightComp w (w.closure.crossing j (w.incomingSlot j p)) := by
    have hprev := w.nextCrossing_symm_mem_crossingsAt_iff.mpr hj
    rw [w.edgePair_closure_incomingSlot hj, halfEdgeHeightComp_crossing_outgoingSlot w hprev,
      halfEdgeHeightComp_crossing_incomingSlot w hj, heightComponent_succ_eq_nextCrossing w hprev,
      Equiv.apply_symm_apply]
  fin_cases s
  · simpa [crossing_closure] using hin _ (w.mem_crossingsAt_strandSucc j)
  · simpa [crossing_closure] using hout _ (w.mem_crossingsAt_strandSucc j)
  · simpa [crossing_closure] using hout _ (w.mem_crossingsAt_strand j)
  · simpa [crossing_closure] using hin _ (w.mem_crossingsAt_strand j)

private theorem halfEdgeHeightComp_closingHalfEdge {p : Fin n} (hp : w.crossingsAt p ≠ []) :
    halfEdgeHeightComp w (w.closingHalfEdge p hp) = w.strandComponent p := by
  rw [closingHalfEdge_def, halfEdgeHeightComp_crossing_outgoingSlot w (List.getLast_mem hp),
    heightComponent_eq_of_crossingsAt_outside w ((w.crossingsAt p).getLast hp).isLt le_rfl
      fun x hx ↦ by
        obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
        have hpair := List.pairwise_iff_getElem.mp
          (List.sortedLT_iff_pairwise.mp (w.sortedLT_crossingsAt p))
        have hlast_eq : ((w.crossingsAt p).getLast hp).val =
            ((w.crossingsAt p)[(w.crossingsAt p).length - 1]'(by omega)).val :=
          congrArg Fin.val (List.getLast_eq_getElem hp)
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hs) with rfl | hslt
        · exact Or.inl (by omega)
        · exact Or.inl (by have := Fin.lt_def.mp (hpair s _ hs (by omega) hslt); omega),
    heightComponent_length]

private theorem halfEdgeHeightComp_eq_componentOfHalfEdge (x : Fin (4 * w.length)) :
    halfEdgeHeightComp w x = w.closure.componentOfHalfEdge x := by
  have hout (h : {y : Fin (4 * w.length) // w.closure.orientation y = true}) :
      halfEdgeHeightComp w h.val = w.closure.componentOfOutgoing h := by
    obtain ⟨p, hp⟩ := w.strandComponent_surjective (w.closure.componentOfOutgoing h)
    have hne : w.crossingsAt p ≠ [] := fun hnil ↦ by
      rw [strandComponent_of_crossingsAt_eq_nil w hnil,
        OrientedPDCode.componentOfOutgoing_def] at hp
      exact Sum.inr_ne_inl hp
    rw [strandComponent_of_crossingsAt_ne_nil w hne] at hp
    have hsc := (OrientedPDCode.componentOfOutgoing_eq_iff _ _ _).mp hp
    have hinv : ∀ z : {y : Fin (4 * w.length) // w.closure.orientation y = true},
        halfEdgeHeightComp w (w.closure.componentPermOutgoing z).val =
          halfEdgeHeightComp w z.val := fun z ↦ by
      have hz : (w.closure.componentPermOutgoing z).val = w.closure.toPDCode.componentPerm z.val :=
        by simp
      rw [hz, PDCode.componentPerm_apply, halfEdgeHeightComp_crossingTurn,
        halfEdgeHeightComp_edgePair]
    have heq := SameCycle.apply_eq_of_apply_eq (f := fun z ↦ halfEdgeHeightComp w z.val) hsc hinv
    rw [← heq, halfEdgeHeightComp_closingHalfEdge w hne,
      strandComponent_of_crossingsAt_ne_nil w hne, hp]
  cases ho : w.closure.orientation x
  · rw [OrientedPDCode.componentOfHalfEdge_of_orientation_false _ ho, ← hout,
      halfEdgeHeightComp_edgePair]
  · rw [OrientedPDCode.componentOfHalfEdge_of_orientation_true _ ho, hout ⟨x, ho⟩]

private theorem overComponent_ne_underComponent_closure_iff (j : Fin w.length) :
    w.closure.overComponent j ≠ w.closure.underComponent j ↔
      heightComponent w j.val (strand w[j.val].1) ≠ heightComponent w j.val
          (strandSucc w[j.val].1) := by
  rw [OrientedPDCode.overComponent_eq_crossing, OrientedPDCode.underComponent_eq_crossing,
    ← halfEdgeHeightComp_eq_componentOfHalfEdge, ← halfEdgeHeightComp_eq_componentOfHalfEdge]
  have h1 : halfEdgeHeightComp w (w.closure.crossing j 1) =
      heightComponent w j.val (strand w[j.val].1) := by
    rw [crossing_closure]; simp [halfEdgeHeightComp, heightComponent_succ w j.isLt]
  have h0 : halfEdgeHeightComp w (w.closure.crossing j 0) =
      heightComponent w j.val (strandSucc w[j.val].1) := by
    rw [crossing_closure]; simp [halfEdgeHeightComp]
  cases w.closure.overPair j <;> simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, ne_comm]

private theorem doubledTotalLinkingNumber_closure_eq_sum :
    w.closure.doubledTotalLinkingNumber =
      ∑ j : Fin w.length,
        if heightComponent w j.val (strand w[j.val].1) ≠ heightComponent w j.val
            (strandSucc w[j.val].1)
        then (w[j.val].2 : ℤ) else 0 := by
  rw [OrientedPDCode.doubledTotalLinkingNumber_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [crossingSign_closure]
  by_cases h : w.closure.overComponent j ≠ w.closure.underComponent j
  · rw [ite_eq_left h, ite_eq_left ((overComponent_ne_underComponent_closure_iff w j).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (overComponent_ne_underComponent_closure_iff w j).mpr h)]

private def invCount {n m : ℕ} (f : Fin n → Fin m) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ f p.2 < f p.1).card

private theorem invCount_swap_adjacent_mod_two {n m : ℕ} (f : Fin n → Fin m) (i : Fin (n - 1)) :
    Int.ModEq 2 ((invCount (f ∘ transposition i) : ℤ) - (invCount f : ℤ))
      (if f (strand i) ≠ f (strandSucc i) then 1 else 0) := by
  classical
  set a := strand i; set b := strandSucc i; set σ : Equiv.Perm (Fin n) := transposition i
  have hσ_swap : σ = Equiv.swap a b := transposition_eq_swap i
  have hσσ (x : Fin n) : σ (σ x) = x := by rw [hσ_swap, Equiv.swap_apply_self]
  have ha : a.val = i.val := val_strand i; have hb : b.val = i.val + 1 := val_strandSucc i
  have hab : a < b := by rw [Fin.lt_def]; omega
  have hlt_preserve {p q : Fin n} (hpq : p < q) (hne : (p, q) ≠ (a, b)) :
      (σ p, σ q) ≠ (a, b) ∧ σ p < σ q := by
    have hneq : p ≠ a ∨ q ≠ b := not_and_or.mp fun h ↦ hne (Prod.ext h.1 h.2)
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have ⟨h1, h2⟩ := Prod.mk.inj heq
      have hp : p = b := by rw [← hσσ p, h1, hσ_swap, Equiv.swap_apply_left]
      have hq : q = a := by rw [← hσσ q, h2, hσ_swap, Equiv.swap_apply_right]
      exact not_lt.mpr hab.le (hp ▸ hq ▸ hpq)
    · rw [hσ_swap, Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  let S (g : Fin n → Fin m) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ g p.2 < g p.1
  let S' (g : Fin n → Fin m) : Finset (Fin n × Fin n) := (S g).erase (a, b)
  have hcard_eq : (S' (f ∘ σ)).card = (S' f).card := by
    refine Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2)) (fun ⟨p, q⟩ hp ↦ ?_)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (σ.injective (Prod.mk.inj h).1)
        (σ.injective (Prod.mk.inj h).2)) (fun ⟨p, q⟩ hp ↦ ?_)
    · simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(hlt_preserve hp.2.1 hp.1).1, (hlt_preserve hp.2.1 hp.1).2, hp.2.2⟩
    · simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(σ p, σ q), ?_, Prod.ext (hσσ p) (hσσ q)⟩
      simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, hσσ]
      exact ⟨(hlt_preserve hp.2.1 hp.1).1, (hlt_preserve hp.2.1 hp.1).2, hp.2.2⟩
  have hsplit (g : Fin n → Fin m) :
      invCount g = (S' g).card + if g b < g a then 1 else 0 := by
    change (S g).card = (S' g).card + if g b < g a then 1 else 0
    by_cases h : g b < g a
    · rw [ite_eq_left h, Finset.card_erase_add_one (by simp [S, hab, h])]
    · rw [ite_eq_right h, add_zero]
      exact (congrArg Finset.card (Finset.erase_eq_of_notMem (by simp [S, h]))).symm
  have h1 := hsplit (f ∘ σ); have h2 := hsplit f
  have hσa : (f ∘ σ) a = f b := by simp [σ, hσ_swap]
  have hσb : (f ∘ σ) b = f a := by simp [σ, hσ_swap]
  rw [hσa, hσb, hcard_eq] at h1; rw [h1, h2]
  rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
  · simp [hlt, ne_of_lt hlt, not_lt.mpr hlt.le, Int.ModEq]
  · simp [heq, Int.ModEq]
  · simp [hgt, ne_of_gt hgt, not_lt.mpr hgt.le, Int.ModEq]

private theorem int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ x ∈ s, Int.ModEq m (f x) (g x)) : Int.ModEq m (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

/-- **Parity of the doubled total linking number of a braid closure**: for every braid word `w`,
the doubled total linking number `w.closure.doubledTotalLinkingNumber` is even. -/
theorem even_doubledTotalLinkingNumber_closure : Even w.closure.doubledTotalLinkingNumber := by
  classical
  let e := Fintype.equivFin w.closure.Component
  let inv (k : ℕ) : ℕ := invCount (e ∘ heightComponent w k)
  have hsum_mod : Int.ModEq 2
      (∑ j : Fin w.length, ((inv (j.val + 1) : ℤ) - (inv j.val : ℤ)))
      w.closure.doubledTotalLinkingNumber := by
    rw [doubledTotalLinkingNumber_closure_eq_sum]
    refine int_modEq_sum Finset.univ fun j _ ↦ ?_
    have hinv_eq :
        inv (j.val + 1) = invCount ((e ∘ heightComponent w j.val) ∘ transposition w[j.val].1) :=
      congrArg invCount (funext fun p ↦ congrArg e (heightComponent_succ w j.isLt p))
    rw [hinv_eq]
    refine (invCount_swap_adjacent_mod_two (e ∘ heightComponent w j.val) w[j.val].1).trans ?_
    simp only [Function.comp_apply, e.injective.ne_iff]
    split_ifs
    · rcases Int.units_eq_one_or w[j.val].2 with hu | hu <;> rw [hu] <;> decide
    · rfl
  have htele : (∑ j : Fin w.length, ((inv (j.val + 1) : ℤ) - (inv j.val : ℤ))) =
      (inv w.length : ℤ) - (inv 0 : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (inv (k + 1) : ℤ) - (inv k : ℤ)),
      Finset.sum_range_sub (fun k ↦ (inv k : ℤ))]
  have hinv_end : inv w.length = inv 0 := congrArg invCount (funext fun p ↦
    congrArg e ((heightComponent_length w p).trans (heightComponent_zero w p).symm))
  rw [htele, hinv_end, sub_self] at hsum_mod
  exact Int.even_iff.mpr hsum_mod.symm

end HeightComponents

end BraidWord

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup TauCeti.BraidWord OrientedPDCode

private theorem doubledTotalLinkingNumber_closure_eq_of_toBraid_eq {n : ℕ}
    {w w' : BraidWord (n + 1)} (h : w.toBraid = w'.toBraid) :
    w.closure.doubledTotalLinkingNumber = w'.closure.doubledTotalLinkingNumber :=
  (reidemeisterEquiv_closure_of_toBraid_eq h).doubledTotalLinkingNumber_eq

/-- The **total linking number** $\mathrm{lk}(\beta) \in \mathbb{Z}$ of a closed braid $\beta$,
defined as half the doubled total linking number of the oriented closure of any representing braid
word. -/
def totalLinkingNumber (β : MarkovBraid) : ℤ :=
  liftWord (fun w ↦ w.closure.doubledTotalLinkingNumber / 2) β

/-- Defining equation for `PaperLib.MarkovBraid.totalLinkingNumber`. -/
theorem totalLinkingNumber_def (β : MarkovBraid) :
    totalLinkingNumber β = liftWord (fun w ↦ w.closure.doubledTotalLinkingNumber / 2) β := (rfl)

/-- Any braid word representing `β` computes `totalLinkingNumber β`. -/
theorem totalLinkingNumber_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    totalLinkingNumber β = w.closure.doubledTotalLinkingNumber / 2 :=
  liftWord_eq_of_toBraid_eq (fun u ↦ u.closure.doubledTotalLinkingNumber / 2)
    (fun h ↦ congrArg (· / 2) (doubledTotalLinkingNumber_closure_eq_of_toBraid_eq h)) hw

/-- Evaluating `totalLinkingNumber` on a braid presented by a word `w`. -/
@[simp] theorem totalLinkingNumber_mk {n : ℕ} (w : BraidWord (n + 1)) :
    totalLinkingNumber ⟨n, w.toBraid⟩ = w.closure.doubledTotalLinkingNumber / 2 :=
  totalLinkingNumber_eq_of_toBraid_eq rfl

/-- Twice `totalLinkingNumber ⟨n, w.toBraid⟩` recovers `w.closure.doubledTotalLinkingNumber`
exactly, with zero floor-division truncation. -/
theorem two_mul_totalLinkingNumber_mk {n : ℕ} (w : BraidWord (n + 1)) :
    2 * totalLinkingNumber ⟨n, w.toBraid⟩ = w.closure.doubledTotalLinkingNumber := by
  rw [totalLinkingNumber_mk]
  obtain ⟨k, hk⟩ := BraidWord.even_doubledTotalLinkingNumber_closure w; omega

end MarkovBraid

/-- Markov equivalence preserves `totalLinkingNumber`. -/
theorem MarkovEquiv.totalLinkingNumber_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovBraid.totalLinkingNumber β = MarkovBraid.totalLinkingNumber γ := by
  obtain ⟨w, hw⟩ := TauCeti.BraidWord.toBraid_surjective β.braid
  obtain ⟨w', hw'⟩ := TauCeti.BraidWord.toBraid_surjective γ.braid
  rw [MarkovBraid.totalLinkingNumber_eq_of_toBraid_eq hw,
    MarkovBraid.totalLinkingNumber_eq_of_toBraid_eq hw',
    (h.reidemeisterEquiv_closure hw hw').doubledTotalLinkingNumber_eq]

namespace MarkovQuotient

/-- The **total linking number** descended to Markov equivalence classes in `MarkovQuotient`. -/
def totalLinkingNumber : MarkovQuotient → ℤ :=
  Quotient.lift MarkovBraid.totalLinkingNumber fun _ _ h ↦ MarkovEquiv.totalLinkingNumber_eq h

/-- Defining equation for `PaperLib.MarkovQuotient.totalLinkingNumber`. -/
theorem totalLinkingNumber_def :
    totalLinkingNumber =
      Quotient.lift MarkovBraid.totalLinkingNumber fun _ _ h ↦
        MarkovEquiv.totalLinkingNumber_eq h := (rfl)

/-- Evaluating `MarkovQuotient.totalLinkingNumber` on the quotient class of a Markov braid. -/
@[simp, grind =] theorem totalLinkingNumber_toMarkovQuotient (β : MarkovBraid) :
    (MarkovBraid.toMarkovQuotient β).totalLinkingNumber = MarkovBraid.totalLinkingNumber β := (rfl)

end MarkovQuotient

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup TauCeti.BraidWord OrientedPDCode

private theorem doubledTotalLinkingNumber_adjoinCircle {m : ℕ} (D : OrientedPDCode m) (o : Bool) :
    (D.adjoinCircle o).doubledTotalLinkingNumber = D.doubledTotalLinkingNumber := by
  have hwr : (D.adjoinCircle o).writhe = D.writhe := by
    rw [OrientedPDCode.writhe_def, OrientedPDCode.writhe_def]
    exact Finset.sum_congr rfl fun i _ ↦ D.crossingSign_adjoinCircle o i
  have h1 := D.writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber
  have h2 := (D.adjoinCircle o).writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber
  rw [hwr, totalSelfWrithe_adjoinCircle] at h2; omega

private theorem doubledTotalLinkingNumber_relabel {m k : ℕ} (D : OrientedPDCode m)
    (half : Fin (4 * m) ≃ Fin (4 * k)) (cross : Fin m ≃ Fin k) :
    (D.relabel half cross).doubledTotalLinkingNumber = D.doubledTotalLinkingNumber :=
  (IsReidemeisterMove.relabel D half cross).doubledTotalLinkingNumber_eq.symm

private theorem toBraid_replicate_zero_one (r : ℕ) :
    TauCeti.BraidWord.toBraid (n := 2) (List.replicate r ((0 : Fin 1), (1 : ℤˣ))) =
      sigma (n := 2) 0 ^ r := by
  induction r with
  | zero => rw [List.replicate_zero, pow_zero]; exact toBraid_nil (n := 2)
  | succ r ih => rw [List.replicate_succ, toBraid_cons (n := 2), ih, pow_succ']; simp

/-- Every knot (single-component closed braid) has total linking number `0`. -/
theorem totalLinkingNumber_eq_zero_of_isKnot {β : MarkovBraid} (hβ : β.IsKnot) :
    totalLinkingNumber β = 0 := by
  rcases β with ⟨n, b⟩; obtain ⟨w, rfl⟩ := toBraid_surjective b
  have hcomp : w.closure.toPDCode.componentCount = 1 :=
    (componentCount_closure_eq_one_iff_isKnot w).mpr hβ
  rw [totalLinkingNumber_mk, doubledTotalLinkingNumber_eq_zero_of_componentCount_le_one hcomp.le]
  rfl

/-- The trivial braid on `n + 1` strands has total linking number `0`. -/
@[simp] theorem totalLinkingNumber_one (n : ℕ) : totalLinkingNumber ⟨n, 1⟩ = 0 := by
  rw [totalLinkingNumber_eq_of_toBraid_eq (w := ([] : BraidWord (n + 1)))
    (toBraid_nil (n := n + 1)), doubledTotalLinkingNumber_of_zero]; rfl

/-- Adjoining an uncrossed strand leaves `totalLinkingNumber` unchanged. -/
@[simp] theorem totalLinkingNumber_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    totalLinkingNumber ⟨n + 1, strandIncl b⟩ = totalLinkingNumber ⟨n, b⟩ := by
  obtain ⟨w, rfl⟩ := toBraid_surjective b
  rw [← toBraid_strandIncl, totalLinkingNumber_mk, totalLinkingNumber_mk, closure_strandIncl,
    doubledTotalLinkingNumber_relabel, doubledTotalLinkingNumber_adjoinCircle]

/-- Mirror reflection negates `totalLinkingNumber`. -/
@[simp] theorem totalLinkingNumber_mirror (β : MarkovBraid) :
    totalLinkingNumber β.mirror = -totalLinkingNumber β := by
  rcases β with ⟨n, b⟩; obtain ⟨w, rfl⟩ := toBraid_surjective b
  have h2 : 2 * totalLinkingNumber (⟨n, w.toBraid⟩ : MarkovBraid).mirror =
      -(2 * totalLinkingNumber (⟨n, w.toBraid⟩ : MarkovBraid)) := by
    rw [mirror_mk, ← toBraid_mirror, two_mul_totalLinkingNumber_mk, two_mul_totalLinkingNumber_mk,
      closure_mirror, doubledTotalLinkingNumber_relabel, doubledTotalLinkingNumber_mirror]
  omega

/-- Exact total linking number of the even two-strand torus link `twoStrand (2 * m)`:
`lk(β₂(2m)) = m`. -/
@[simp] theorem totalLinkingNumber_twoStrand_even (m : ℤ) :
    totalLinkingNumber (twoStrand (2 * m)) = m := by
  have hnat (k : ℕ) : totalLinkingNumber (twoStrand (2 * (k : ℤ))) = k := by
    let w : BraidWord 2 := List.replicate (2 * k) ((0 : Fin 1), (1 : ℤˣ))
    have hto : w.toBraid = sigma (n := 2) 0 ^ (2 * (k : ℤ)) := by
      rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact toBraid_replicate_zero_one (2 * k)
    have hperm : permHom 2 w.toBraid = 1 := by
      rw [hto]; exact mem_pureSubgroup.mp
        ((sigma_zpow_mem_pureSubgroup_iff (n := 2) 0 (2 * (k : ℤ))).mpr (even_two_mul (k : ℤ)))
    have h2 : 2 * totalLinkingNumber (twoStrand (2 * (k : ℤ))) = 2 * (k : ℤ) := by
      rw [twoStrand_def, ← hto, two_mul_totalLinkingNumber_mk,
        BraidWord.doubledTotalLinkingNumber_closure_eq_sum]
      have hterm (j : Fin w.length) :
          (if BraidWord.heightComponent w j.val (strand w[j.val].1) ≠
              BraidWord.heightComponent w j.val (strandSucc w[j.val].1)
            then (w[j.val].2 : ℤ) else 0) = 1 := by
        have hdiff : BraidWord.heightComponent w j.val (strand w[j.val].1) ≠
            BraidWord.heightComponent w j.val (strandSucc w[j.val].1) := fun heq ↦ by
          simp only [BraidWord.heightComponent, strandComponent_eq_iff, hperm,
            Equiv.Perm.sameCycle_one] at heq
          exact strand_ne_strandSucc w[j.val].1 ((upwardPerm (w.take j.val))⁻¹.injective heq)
        rw [ite_eq_left hdiff, List.getElem_replicate j.isLt]; rfl
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one,
        show w.length = 2 * k from List.length_replicate]
      push_cast; rfl
    omega
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact hnat k
  · have hneg : twoStrand (2 * -(k : ℤ)) = (twoStrand (2 * (k : ℤ))).mirror := by
      rw [mirror_twoStrand]; congr 1; omega
    rw [hneg, totalLinkingNumber_mirror, hnat k]

end MarkovBraid

namespace BraidWord

open TauCeti.BraidWord OrientedPDCode

private theorem sum_neg_one_ite_eq_neg_countP {n : ℕ} (w : BraidWord n) :
    (∑ j : Fin w.length, if w[j.val].2 = -1 then (-1 : ℤ) else 0) =
      -(w.countP (fun x ↦ decide (x.2 = -1)) : ℤ) := by
  induction w with
  | nil => simp
  | cons x v ih =>
    have hsum := Fin.sum_univ_succ (f := fun j : Fin (v.length + 1) ↦
      if (x :: v)[j.val].2 = -1 then (-1 : ℤ) else 0)
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ] at hsum
    change (∑ j : Fin (v.length + 1), if (x :: v)[j.val].2 = -1 then (-1 : ℤ) else 0) = _
    rw [hsum, ih, List.countP_cons]; by_cases hx : x.2 = -1 <;> simp [hx]

/-- **Negative-crossing lower bound (doubled form)**: for every braid word `w : BraidWord (n + 1)`,
twice the total linking number of its closure is at least minus the number of negative crossings
in `w`. -/
theorem neg_countP_neg_one_le_two_mul_totalLinkingNumber {n : ℕ} (w : BraidWord (n + 1)) :
    -(w.countP (fun x ↦ decide (x.2 = -1)) : ℤ) ≤
      2 * MarkovBraid.totalLinkingNumber ⟨n, w.toBraid⟩ := by
  rw [MarkovBraid.two_mul_totalLinkingNumber_mk, doubledTotalLinkingNumber_def,
    ← sum_neg_one_ite_eq_neg_countP]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [crossingSign_closure]
  by_cases h : w.closure.overComponent j ≠ w.closure.underComponent j <;>
    rcases Int.units_eq_one_or w[j.val].2 with hu | hu <;> simp [h, hu]

/-- **Negative-crossing lower bound**: for every braid word `w : BraidWord (n + 1)`, the total
linking number of its closure is at least `-⌊c₋(w) / 2⌋`, where `c₋(w)` is the number of negative
crossings in `w`. -/
theorem neg_div_two_le_totalLinkingNumber {n : ℕ} (w : BraidWord (n + 1)) :
    -((w.countP (fun x ↦ decide (x.2 = -1)) / 2 : ℕ) : ℤ) ≤
      MarkovBraid.totalLinkingNumber ⟨n, w.toBraid⟩ := by
  have h := neg_countP_neg_one_le_two_mul_totalLinkingNumber w; omega

/-- Every positive braid word has nonnegative total linking number. -/
theorem IsPositive.totalLinkingNumber_nonneg {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    0 ≤ MarkovBraid.totalLinkingNumber ⟨n, w.toBraid⟩ := by
  have hzero : w.countP (fun x ↦ decide (x.2 = -1)) = 0 :=
    List.countP_eq_zero.mpr fun x hx hdec ↦ by
      have h1 : x.2 = 1 := (isPositive_iff.mp hw) x hx
      have h2 : x.2 = -1 := of_decide_eq_true hdec
      rw [h1] at h2; exact absurd h2 (by decide)
  have h := neg_div_two_le_totalLinkingNumber w; rw [hzero] at h; simpa using h

end BraidWord

/-! ### Section 2: Low-Degree Conway Coefficients via `TauCeti.MarkovBraid.eq_of_skein` -/

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup TauCeti.BraidWord BraidWord Equiv.Perm

private theorem totalLinkingNumber_sigma_sub_sigma_inv {n : ℕ} (c : BraidGroup (n + 1))
    (i : Fin n) :
    totalLinkingNumber ⟨n, sigma (n := n + 1) i * c⟩ -
        totalLinkingNumber ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
      if (permHom (n + 1) c).SameCycle (strand (n := n + 1) i) (strandSucc (n := n + 1) i)
      then 1 else 0 := by
  obtain ⟨w, rfl⟩ := toBraid_surjective c
  let wPos : BraidWord (n + 1) := (i, 1) :: w
  let wNeg : BraidWord (n + 1) := (i, -1) :: w
  have hPos : wPos.toBraid = sigma (n := n + 1) i * w.toBraid := by
    rw [show wPos = (i, 1) :: w from rfl, toBraid_cons]; simp
  have hNeg : wNeg.toBraid = (sigma (n := n + 1) i)⁻¹ * w.toBraid := by
    rw [show wNeg = (i, -1) :: w from rfl, toBraid_cons]; simp
  have hperm_eq : permHom (n + 1) wNeg.toBraid = permHom (n + 1) wPos.toBraid := by
    have h1 := wPos.upwardPerm_eq_inv_permHom_toBraid
    have h2 := wNeg.upwardPerm_eq_inv_permHom_toBraid
    have hup : wNeg.upwardPerm = wPos.upwardPerm := by
      simp only [wPos, wNeg, upwardPerm_cons]
    rw [hup, h1] at h2; exact inv_injective h2.symm
  have htake_up (k : ℕ) : upwardPerm (wNeg.take (k + 1)) = upwardPerm (wPos.take (k + 1)) := by
    simp only [wPos, wNeg, List.take_succ_cons, upwardPerm_cons]
  have hsame (k : ℕ) (p q : Fin (n + 1)) :
      (heightComponent wPos (k + 1) p ≠ heightComponent wPos (k + 1) q) ↔
        (heightComponent wNeg (k + 1) p ≠ heightComponent wNeg (k + 1) q) := by
    simp only [heightComponent, ne_eq, strandComponent_eq_iff, hperm_eq, htake_up]
  have hsum_split (v : BraidWord (n + 1)) (ε : ℤˣ) (hv : v = (i, ε) :: w) :
      v.closure.doubledTotalLinkingNumber =
        (if heightComponent v 0 (strand (n := n + 1) i) ≠
            heightComponent v 0 (strandSucc (n := n + 1) i) then (ε : ℤ) else 0) +
        ∑ j : Fin w.length,
          if heightComponent v (j.val + 1) (strand w[j.val].1) ≠
              heightComponent v (j.val + 1) (strandSucc w[j.val].1)
          then (w[j.val].2 : ℤ) else 0 := by
    rw [doubledTotalLinkingNumber_closure_eq_sum]; subst hv
    let u : BraidWord (n + 1) := (i, ε) :: w
    exact Fin.sum_univ_succ (f := fun j : Fin (w.length + 1) ↦
      if heightComponent u j.val (strand u[j.val].1) ≠ heightComponent u j.val
          (strandSucc u[j.val].1)
      then (u[j.val].2 : ℤ) else 0)
  have hheadPos :
      (heightComponent wPos 0 (strand (n := n + 1) i) ≠
        heightComponent wPos 0 (strandSucc (n := n + 1) i)) ↔
      (permHom (n + 1) w.toBraid).SameCycle
        (strand (n := n + 1) i) (strandSucc (n := n + 1) i) := by
    rw [heightComponent_zero, heightComponent_zero, ne_eq, strandComponent_eq_iff, hPos,
      map_mul, permHom_sigma, transposition_eq_swap]
    refine ⟨fun hnot ↦ ?_, fun hsc ↦
      not_sameCycle_swap_mul_of_ne_of_sameCycle (strand_ne_strandSucc (n := n + 1) i) hsc⟩
    by_contra hnot'
    exact hnot (sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      ((permHom (n + 1) w.toBraid).injective.mem_periodicPts _) hnot')
  have hheadNeg :
      (heightComponent wNeg 0 (strand (n := n + 1) i) ≠
        heightComponent wNeg 0 (strandSucc (n := n + 1) i)) ↔
      (permHom (n + 1) w.toBraid).SameCycle
        (strand (n := n + 1) i) (strandSucc (n := n + 1) i) := by
    simpa only [heightComponent_zero, ne_eq, strandComponent_eq_iff, hperm_eq] using hheadPos
  have h2 : 2 * (totalLinkingNumber ⟨n, sigma (n := n + 1) i * w.toBraid⟩ -
        totalLinkingNumber ⟨n, (sigma (n := n + 1) i)⁻¹ * w.toBraid⟩) =
      if (permHom (n + 1) w.toBraid).SameCycle
          (strand (n := n + 1) i) (strandSucc (n := n + 1) i)
      then 2 else 0 := by
    rw [mul_sub, ← hPos, ← hNeg, two_mul_totalLinkingNumber_mk, two_mul_totalLinkingNumber_mk,
      hsum_split wPos 1 rfl, hsum_split wNeg (-1) rfl]
    simp_rw [hsame]
    rw [add_sub_add_right_eq_sub]
    by_cases hsc : (permHom (n + 1) w.toBraid).SameCycle
        (strand (n := n + 1) i) (strandSucc (n := n + 1) i)
    · rw [ite_eq_left (hheadPos.mpr hsc), ite_eq_left (hheadNeg.mpr hsc), ite_eq_left hsc]; norm_num
    · rw [ite_eq_right (mt hheadPos.mp hsc), ite_eq_right (mt hheadNeg.mp hsc),
        ite_eq_right hsc]; norm_num
  split_ifs at h2 ⊢ <;> omega

private theorem conwayLowDeg_eq :
    (fun β : MarkovBraid ↦
      TrivSqZeroExt.inl (β.conwayPolynomial.coeff 0) +
        TrivSqZeroExt.inr (β.conwayPolynomial.coeff 1)) =
    (fun β : MarkovBraid ↦
      if β.componentCount = 1 then (1 : TrivSqZeroExt ℤ ℤ)
      else if β.componentCount = 2 then TrivSqZeroExt.inr (totalLinkingNumber β) else 0) := by
  let F : MarkovBraid → TrivSqZeroExt ℤ ℤ := fun β ↦
    TrivSqZeroExt.inl (β.conwayPolynomial.coeff 0) +
      TrivSqZeroExt.inr (β.conwayPolynomial.coeff 1)
  let G : MarkovBraid → TrivSqZeroExt ℤ ℤ := fun β ↦
    if β.componentCount = 1 then (1 : TrivSqZeroExt ℤ ℤ)
    else if β.componentCount = 2 then TrivSqZeroExt.inr (totalLinkingNumber β) else 0
  refine eq_of_skein (R := TrivSqZeroExt ℤ ℤ) (M := TrivSqZeroExt ℤ ℤ)
    (1 : (TrivSqZeroExt ℤ ℤ)ˣ) (TrivSqZeroExt.inr 1) 0 (F := F) (G := G)
    (fun _ _ h ↦ by simp only [F, h.conwayPolynomial_eq])
    (fun _ _ h ↦ by simp only [G, h.componentCount_eq, MarkovEquiv.totalLinkingNumber_eq h])
    (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ ?_) (fun n b ↦ ?_) ?_
  · have hsk := conwayPolynomial_skein (n := n) 1 c i; simp only [one_mul] at hsk
    have hc0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hsk
    have hc1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hsk
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul] at hc0 hc1
    apply TrivSqZeroExt.ext <;> simp [F, hc0, hc1]
  · simp only [inv_one, Units.val_one, smul_eq_mul, one_mul]
    let π := permHom (n + 1) c
    let a := strand (n := n + 1) i; let b := strandSucc (n := n + 1) i
    have hpos_c : componentCount ⟨n, sigma (n := n + 1) i * c⟩ = orbitCount (Equiv.swap a b * π) :=
      by rw [componentCount_eq_orbitCount, map_mul, permHom_sigma, transposition_eq_swap]
    have hneg_c : componentCount ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
        componentCount ⟨n, sigma (n := n + 1) i * c⟩ := by
      rw [hpos_c, componentCount_eq_orbitCount, map_mul, map_inv, permHom_sigma,
        inv_eq_of_mul_eq_one_right (transposition_mul_self (n := n + 1) i), transposition_eq_swap]
    have h0_c : componentCount ⟨n, c⟩ = orbitCount π := componentCount_eq_orbitCount ⟨n, c⟩
    have hlk := totalLinkingNumber_sigma_sub_sigma_inv c i
    by_cases hsc : π.SameCycle a b
    · have hpos_eq : componentCount ⟨n, sigma (n := n + 1) i * c⟩ = componentCount ⟨n, c⟩ + 1 := by
        rw [hpos_c, orbitCount_swap_mul_of_sameCycle (strand_ne_strandSucc (n := n + 1) i) hsc,
          h0_c]
      rw [ite_eq_left hsc] at hlk
      have hc0_pos : 0 < componentCount ⟨n, c⟩ := componentCount_pos ⟨n, c⟩
      by_cases h1 : componentCount ⟨n, c⟩ = 1
      · simp only [G, hneg_c, hpos_eq, h1, Nat.reduceAdd, OfNat.ofNat_ne_one, ↓reduceIte, mul_one]
        apply TrivSqZeroExt.ext <;> simp [hlk]
      · by_cases h2 : componentCount ⟨n, c⟩ = 2
        · simp only [G, hneg_c, hpos_eq, h2, Nat.reduceAdd, OfNat.ofNat_ne_one,
            (by decide : (3 : ℕ) ≠ 2), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, sub_self,
            TrivSqZeroExt.inr_mul_inr]
        · simp only [G, hneg_c, hpos_eq, show componentCount ⟨n, c⟩ + 1 ≠ 1 by omega,
            show componentCount ⟨n, c⟩ + 1 ≠ 2 by omega, h1, h2, ↓reduceIte, sub_self, mul_zero]
    · have hpos_eq : componentCount ⟨n, sigma (n := n + 1) i * c⟩ + 1 =
          componentCount ⟨n, c⟩ := by
        rw [hpos_c, orbitCount_swap_mul_add_one_of_not_sameCycle hsc, h0_c]
      rw [ite_eq_right hsc] at hlk
      have hpos_pos : 0 < componentCount ⟨n, sigma (n := n + 1) i * c⟩ := componentCount_pos _
      have hrhs : TrivSqZeroExt.inr (1 : ℤ) * G ⟨n, c⟩ = 0 := by
        simp only [G, show componentCount ⟨n, c⟩ ≠ 1 by omega, ↓reduceIte]
        split_ifs
        · exact TrivSqZeroExt.inr_mul_inr (R := ℤ) (M := ℤ) 1 _
        · exact mul_zero _
      rw [hrhs, sub_eq_zero]; simp only [G, hneg_c, sub_eq_zero.mp hlk]
  · simp [F]
  · simp only [zero_smul, G, componentCount_strandIncl]
    have hpos : 0 < componentCount ⟨n, b⟩ := componentCount_pos ⟨n, b⟩
    by_cases h1 : componentCount ⟨n, b⟩ = 1
    · simp [h1, totalLinkingNumber_eq_zero_of_isKnot ((isKnot_iff _).mpr h1)]
    · simp [show componentCount ⟨n, b⟩ ≠ 0 by omega, show componentCount ⟨n, b⟩ + 1 ≠ 2 by omega]
  · apply TrivSqZeroExt.ext <;> simp [F, G, Polynomial.coeff_one]

/-- **Degree-0 coefficient of the Conway polynomial**: `∇(β).coeff 0 = 1` if `β` is a knot
(`β.componentCount = 1`) and `0` otherwise. -/
theorem coeff_zero_conwayPolynomial (β : MarkovBraid) :
    β.conwayPolynomial.coeff 0 = if β.componentCount = 1 then 1 else 0 := by
  have h := congrArg TrivSqZeroExt.fst (congrFun conwayLowDeg_eq β)
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at h
  rw [h]; split_ifs <;> simp

/-- **Degree-1 coefficient of the Conway polynomial**: `∇(β).coeff 1 = totalLinkingNumber β` when
`β` has `2` components, and `0` otherwise. -/
theorem coeff_one_conwayPolynomial (β : MarkovBraid) :
    β.conwayPolynomial.coeff 1 = if β.componentCount = 2 then totalLinkingNumber β else 0 := by
  have h := congrArg TrivSqZeroExt.snd (congrFun conwayLowDeg_eq β)
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h
  rw [h]
  by_cases h1 : β.componentCount = 1
  · simp [h1]
  · by_cases h2 : β.componentCount = 2 <;> simp [h1, h2]

/-- For every knot `β`, the constant term of its Conway polynomial is `1`. -/
theorem IsKnot.coeff_zero_conwayPolynomial {β : MarkovBraid} (hβ : β.IsKnot) :
    β.conwayPolynomial.coeff 0 = 1 := by
  rw [MarkovBraid.coeff_zero_conwayPolynomial, ite_eq_left ((isKnot_iff β).mp hβ)]

/-- For every knot `β`, the degree-1 coefficient of its Conway polynomial is `0`. -/
theorem IsKnot.coeff_one_conwayPolynomial {β : MarkovBraid} (hβ : β.IsKnot) :
    β.conwayPolynomial.coeff 1 = 0 := by
  rw [MarkovBraid.coeff_one_conwayPolynomial, ite_eq_right (by rw [(isKnot_iff β).mp hβ]; decide)]

end MarkovBraid

/-! ### Section 3: The Casson Invariant and Braided Polyak–Viro Skein Relation -/

namespace MarkovBraid

/-- The **Casson invariant** $a_2(\beta) \in \mathbb{Z}$ of a closed braid $\beta$, defined as the
degree-$2$ coefficient of its Conway polynomial $\nabla(\beta)$. -/
def cassonInvariant (β : MarkovBraid) : ℤ := β.conwayPolynomial.coeff 2

/-- Defining equation for `PaperLib.MarkovBraid.cassonInvariant`. -/
theorem cassonInvariant_def (β : MarkovBraid) :
    cassonInvariant β = β.conwayPolynomial.coeff 2 := (rfl)

end MarkovBraid

/-- Markov equivalence preserves `cassonInvariant`. -/
theorem MarkovEquiv.cassonInvariant_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovBraid.cassonInvariant β = MarkovBraid.cassonInvariant γ := by
  rw [MarkovBraid.cassonInvariant_def, MarkovBraid.cassonInvariant_def, h.conwayPolynomial_eq]

namespace MarkovQuotient

/-- The **Casson invariant** descended to Markov equivalence classes in `MarkovQuotient`. -/
def cassonInvariant : MarkovQuotient → ℤ :=
  Quotient.lift MarkovBraid.cassonInvariant fun _ _ h ↦ MarkovEquiv.cassonInvariant_eq h

/-- Defining equation for `PaperLib.MarkovQuotient.cassonInvariant`. -/
theorem cassonInvariant_def :
    cassonInvariant =
      Quotient.lift MarkovBraid.cassonInvariant fun _ _ h ↦
        MarkovEquiv.cassonInvariant_eq h := (rfl)

/-- Evaluating `MarkovQuotient.cassonInvariant` on the quotient class of a Markov braid. -/
@[simp, grind =] theorem cassonInvariant_toMarkovQuotient (β : MarkovBraid) :
    (MarkovBraid.toMarkovQuotient β).cassonInvariant = MarkovBraid.cassonInvariant β := (rfl)

end MarkovQuotient

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup Equiv.Perm

/-- The trivial braid on `n + 1` strands has Casson invariant `0`. -/
@[simp] theorem cassonInvariant_one (n : ℕ) : cassonInvariant ⟨n, 1⟩ = 0 := by
  rw [cassonInvariant_def, conwayPolynomial_one]; split_ifs <;> simp [Polynomial.coeff_one]

/-- The right-handed trefoil `⟨1, σ₀^3⟩` has Casson invariant `1`. -/
@[simp] theorem cassonInvariant_sigma_pow_three : cassonInvariant ⟨1, sigma 0 ^ 3⟩ = 1 := by
  rw [cassonInvariant_def, conwayPolynomial_sigma_pow_three]; simp [Polynomial.coeff_one]

/-- Mirror reflection scales the Casson invariant by `(-1) ^ (β.componentCount - 1)`. -/
@[simp] theorem cassonInvariant_mirror (β : MarkovBraid) :
    cassonInvariant β.mirror = (-1 : ℤ) ^ (β.componentCount - 1) * cassonInvariant β := by
  have hC : (-1 : ℤ[X]) ^ (β.componentCount - 1) =
      Polynomial.C ((-1 : ℤ) ^ (β.componentCount - 1)) := by simp
  rw [cassonInvariant_def, cassonInvariant_def, conwayPolynomial_mirror, hC, Polynomial.coeff_C_mul]

/-- Mirror reflection preserves the Casson invariant of every knot. -/
theorem IsKnot.cassonInvariant_mirror {β : MarkovBraid} (hβ : β.IsKnot) :
    cassonInvariant β.mirror = cassonInvariant β := by
  rw [MarkovBraid.cassonInvariant_mirror, (isKnot_iff β).mp hβ]; simp

/-- Orientation reversal preserves the Casson invariant. -/
@[simp] theorem cassonInvariant_reverse (β : MarkovBraid) :
    cassonInvariant β.reverse = cassonInvariant β := by
  rw [cassonInvariant_def, cassonInvariant_def, conwayPolynomial_reverse]

/-- **Connected-sum additivity of the Casson invariant on knots**: for knots `β₁` and `β₂`,
`cassonInvariant (β₁.connectedSum β₂) = cassonInvariant β₁ + cassonInvariant β₂`. -/
theorem cassonInvariant_connectedSum {β₁ β₂ : MarkovBraid} (h₁ : β₁.IsKnot) (h₂ : β₂.IsKnot) :
    cassonInvariant (β₁.connectedSum β₂) = cassonInvariant β₁ + cassonInvariant β₂ := by
  rw [cassonInvariant_def, cassonInvariant_def, cassonInvariant_def, conwayPolynomial_connectedSum,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp [IsKnot.coeff_zero_conwayPolynomial h₁, IsKnot.coeff_zero_conwayPolynomial h₂,
    IsKnot.coeff_one_conwayPolynomial h₁, IsKnot.coeff_one_conwayPolynomial h₂, add_comm]

/-- **Braided Polyak–Viro skein relation**: when smoothing a crossing produces a `2`-component
link `(n, b * c)`, changing that crossing from positive to negative shifts the Casson invariant by
`totalLinkingNumber ⟨n, b * c⟩`. -/
theorem cassonInvariant_skein {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n)
    (hc : (⟨n, b * c⟩ : MarkovBraid).componentCount = 2) :
    cassonInvariant ⟨n, b * sigma (n := n + 1) i * c⟩ -
        cassonInvariant ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ =
      totalLinkingNumber ⟨n, b * c⟩ := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff 2) (conwayPolynomial_skein b c i)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, ← cassonInvariant_def, ← cassonInvariant_def,
    coeff_one_conwayPolynomial, ite_eq_left hc] at h
  exact h

/-- **Crossing-change formula for `b * σᵢ²`**: for every knot `(n, b)` and generator index `i`,
`a₂(b * σᵢ²) = a₂(b) + lk(b * σᵢ)`. -/
theorem cassonInvariant_mul_sigma_sq {n : ℕ} {b : BraidGroup (n + 1)}
    (hb : (⟨n, b⟩ : MarkovBraid).IsKnot) (i : Fin n) :
    cassonInvariant ⟨n, b * sigma (n := n + 1) i ^ 2⟩ =
      cassonInvariant ⟨n, b⟩ + totalLinkingNumber ⟨n, b * sigma (n := n + 1) i⟩ := by
  have hcomp : (⟨n, b * sigma (n := n + 1) i⟩ : MarkovBraid).componentCount = 2 := by
    have hconj : MarkovEquiv ⟨n, b * sigma (n := n + 1) i⟩ ⟨n, sigma (n := n + 1) i * b⟩ := by
      simpa [mul_assoc] using
        (IsMarkovMove.conj (sigma (n := n + 1) i * b) (sigma (n := n + 1) i)⁻¹).markovEquiv
    have h1 : orbitCount (permHom (n + 1) b) = 1 := by
      rw [← componentCount_eq_orbitCount ⟨n, b⟩, (isKnot_iff _).mp hb]
    rw [hconj.componentCount_eq, componentCount_eq_orbitCount, map_mul, permHom_sigma,
      transposition_eq_swap, orbitCount_swap_mul_of_sameCycle (strand_ne_strandSucc (n := n + 1) i)
        ((orbitCount_le_one_iff.mp h1.le) _ _), h1]
  have hsk := cassonInvariant_skein (n := n) (b * sigma (n := n + 1) i) 1 i (by simpa using hcomp)
  simp only [mul_one, mul_assoc, mul_inv_cancel, ← sq] at hsk; omega

/-- **Exact Casson invariant of `(2, 2k + 1)` torus knots**:
$a_2(\beta_2(2k + 1)) = \binom{k + 1}{2} = k(k + 1)/2$. -/
@[simp] theorem cassonInvariant_twoStrand_odd (k : ℕ) :
    cassonInvariant (twoStrand (2 * (k : ℤ) + 1)) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  induction k with
  | zero =>
    have hmeq : MarkovEquiv (twoStrand 1) ⟨0, 1⟩ := by
      simpa [twoStrand_def] using markovEquiv_sigma_last_one_one
    simp [MarkovEquiv.cassonInvariant_eq hmeq]
  | succ k ih =>
    have hstep := cassonInvariant_mul_sigma_sq (n := 1) (b := sigma 0 ^ (2 * (k : ℤ) + 1))
      ((isKnot_twoStrand_iff _).mpr ⟨k, rfl⟩) 0
    have hmul2 : sigma (n := 2) 0 ^ (2 * (k : ℤ) + 1) * sigma 0 ^ 2 =
        sigma 0 ^ (2 * ((k + 1 : ℕ) : ℤ) + 1) := by
      rw [← zpow_natCast (sigma 0) 2, ← zpow_add]
      exact congrArg (sigma (n := 2) 0 ^ ·) (by push_cast; omega)
    have hmul1 : sigma (n := 2) 0 ^ (2 * (k : ℤ) + 1) * sigma 0 =
        sigma 0 ^ (2 * ((k + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add_one]
      exact congrArg (sigma (n := 2) 0 ^ ·) (by push_cast; omega)
    rw [hmul2, hmul1, ← twoStrand_def, ← twoStrand_def, ← twoStrand_def, ih,
      totalLinkingNumber_twoStrand_even] at hstep
    rw [hstep, show (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) by
      rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ (by decide)]]
    push_cast; ring

/-- **Exact Casson invariant of iterated right-handed trefoils**: $a_2(\mathcal{T}_n) = n$. -/
@[simp] theorem cassonInvariant_iteratedTrefoil (n : ℕ) :
    cassonInvariant (iteratedTrefoil n) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h3 : cassonInvariant (twoStrand 3) = 1 := by
      simpa using cassonInvariant_twoStrand_odd 1
    rw [iteratedTrefoil_succ, cassonInvariant_connectedSum (isKnot_iteratedTrefoil n)
      ((isKnot_twoStrand_iff 3).mpr ⟨1, by omega⟩), ih, h3]
    push_cast; rfl

end MarkovBraid

/-! ### Section 4: Canonical Algebraic & Braided Seifert Genus and Bennequin's Formula -/

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup TauCeti.BraidWord TauCeti.KnotTheory

/-- The **canonical algebraic genus** $g_{\mathrm{alg}}(\beta) \in \mathbb{N}$ of a closed braid
$\beta$, defined as the `IntegralSquareMatrix.algebraicGenus` of the canonical integral Seifert
matrix of any all-level braid word representing $\beta$. -/
def algebraicGenus (β : MarkovBraid) : ℕ :=
  (exists_toBraid_eq_and_usesAllLevels β.braid).choose.integralSeifertMatrix.algebraicGenus

/-- Defining equation for `PaperLib.MarkovBraid.algebraicGenus`. -/
theorem algebraicGenus_def (β : MarkovBraid) :
    algebraicGenus β =
      (exists_toBraid_eq_and_usesAllLevels β.braid).choose.integralSeifertMatrix.algebraicGenus :=
  (rfl)

/-- Any all-level braid word representing `β` computes `algebraicGenus β`. -/
theorem algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (hu : w.UsesAllLevels) :
    algebraicGenus β = w.integralSeifertMatrix.algebraicGenus := by
  have hspec := (exists_toBraid_eq_and_usesAllLevels β.braid).choose_spec
  exact (sEquivalent_integralSeifertMatrix_of_toBraid_eq (hspec.1.trans hw.symm)
    hspec.2 hu).algebraicGenus_eq

end MarkovBraid

/-- Markov equivalence preserves `algebraicGenus`. -/
theorem MarkovEquiv.algebraicGenus_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovBraid.algebraicGenus β = MarkovBraid.algebraicGenus γ := by
  rcases β with ⟨n, b⟩; rcases γ with ⟨m, c⟩
  obtain ⟨w, rfl, hu⟩ := TauCeti.BraidWord.exists_toBraid_eq_and_usesAllLevels b
  obtain ⟨w', rfl, hu'⟩ := TauCeti.BraidWord.exists_toBraid_eq_and_usesAllLevels c
  rw [MarkovBraid.algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu,
    MarkovBraid.algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu']
  exact (h.sEquivalent_integralSeifertMatrix hu hu').algebraicGenus_eq

namespace MarkovQuotient

/-- The **algebraic genus** descended to Markov equivalence classes in `MarkovQuotient`. -/
def algebraicGenus : MarkovQuotient → ℕ :=
  Quotient.lift MarkovBraid.algebraicGenus fun _ _ h ↦ MarkovEquiv.algebraicGenus_eq h

/-- Defining equation for `PaperLib.MarkovQuotient.algebraicGenus`. -/
theorem algebraicGenus_def :
    algebraicGenus =
      Quotient.lift MarkovBraid.algebraicGenus fun _ _ h ↦ MarkovEquiv.algebraicGenus_eq h := (rfl)

/-- Evaluating `MarkovQuotient.algebraicGenus` on the quotient class of a Markov braid. -/
@[simp, grind =] theorem algebraicGenus_toMarkovQuotient (β : MarkovBraid) :
    (MarkovBraid.toMarkovQuotient β).algebraicGenus = MarkovBraid.algebraicGenus β := (rfl)

end MarkovQuotient

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup TauCeti.BraidWord TauCeti.KnotTheory

/-- For every knot `β`, twice its algebraic genus equals the `natDegree` of its Conway
polynomial: `2 * algebraicGenus β = β.conwayPolynomial.natDegree`. -/
theorem IsKnot.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial {β : MarkovBraid}
    (hβ : β.IsKnot) : 2 * algebraicGenus β = β.conwayPolynomial.natDegree := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl, hu⟩ := exists_toBraid_eq_and_usesAllLevels b
  rw [algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu]
  have hpoly : w.integralSeifertMatrix.2.conwayPolynomial =
      (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial := by
    rw [conwayPolynomial_mk, hu.conwayPolynomial_eq, integralSeifertMatrix_def]
    exact Matrix.conwayPolynomial_submatrix_equiv_self w.seifertMatrix w.seifertLoopsFinEquiv
  have hunit : IsUnit (w.integralSeifertMatrix.2 - w.integralSeifertMatrix.2ᵀ).det := by
    rw [← Matrix.coeff_zero_conwayPolynomial, hpoly, IsKnot.coeff_zero_conwayPolynomial hβ]
    exact isUnit_one
  rw [w.integralSeifertMatrix.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial hunit, hpoly]

/-- The **braided Seifert genus** $g_{\mathrm{br}}(\beta) \in \mathbb{N}$ of a closed braid
$\beta$: the minimum $g \in \mathbb{N}$ such that $\beta$ is Markov equivalent to an all-level
braid word $w$ whose canonical Seifert surface has first Betti number `#w.seifertLoops = 2 * g`. -/
def braidSeifertGenus (β : MarkovBraid) : ℕ :=
  sInf { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
    MarkovEquiv β ⟨m, w.toBraid⟩ ∧ w.UsesAllLevels ∧ 2 * g = #w.seifertLoops }

/-- Defining equation for `PaperLib.MarkovBraid.braidSeifertGenus`. -/
theorem braidSeifertGenus_def (β : MarkovBraid) :
    braidSeifertGenus β =
      sInf { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
        MarkovEquiv β ⟨m, w.toBraid⟩ ∧ w.UsesAllLevels ∧ 2 * g = #w.seifertLoops } := (rfl)

/-- If `MarkovEquiv β ⟨m, w.toBraid⟩`, `w.UsesAllLevels`, and `2 * g = #w.seifertLoops`, then
`braidSeifertGenus β ≤ g`. -/
theorem braidSeifertGenus_le_of_markovEquiv {β : MarkovBraid} {m g : ℕ} {w : BraidWord (m + 1)}
    (hM : MarkovEquiv β ⟨m, w.toBraid⟩) (hu : w.UsesAllLevels) (hg : 2 * g = #w.seifertLoops) :
    braidSeifertGenus β ≤ g :=
  Nat.sInf_le ⟨m, w, hM, hu, hg⟩

end MarkovBraid

/-- Markov equivalence preserves `braidSeifertGenus`. -/
theorem MarkovEquiv.braidSeifertGenus_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovBraid.braidSeifertGenus β = MarkovBraid.braidSeifertGenus γ := by
  have hset :
      { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
          MarkovEquiv β ⟨m, w.toBraid⟩ ∧ w.UsesAllLevels ∧ 2 * g = #w.seifertLoops } =
      { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
          MarkovEquiv γ ⟨m, w.toBraid⟩ ∧ w.UsesAllLevels ∧ 2 * g = #w.seifertLoops } := by
    ext g
    exact ⟨fun ⟨m, w, hM, hu, hg⟩ ↦ ⟨m, w, h.symm.trans hM, hu, hg⟩,
      fun ⟨m, w, hM, hu, hg⟩ ↦ ⟨m, w, h.trans hM, hu, hg⟩⟩
  rw [MarkovBraid.braidSeifertGenus_def, MarkovBraid.braidSeifertGenus_def, hset]

namespace MarkovQuotient

/-- The **braided Seifert genus** descended to Markov equivalence classes in `MarkovQuotient`. -/
def braidSeifertGenus : MarkovQuotient → ℕ :=
  Quotient.lift MarkovBraid.braidSeifertGenus fun _ _ h ↦ MarkovEquiv.braidSeifertGenus_eq h

/-- Defining equation for `PaperLib.MarkovQuotient.braidSeifertGenus`. -/
theorem braidSeifertGenus_def :
    braidSeifertGenus =
      Quotient.lift MarkovBraid.braidSeifertGenus fun _ _ h ↦
        MarkovEquiv.braidSeifertGenus_eq h := (rfl)

/-- Evaluating `MarkovQuotient.braidSeifertGenus` on the quotient class of a Markov braid. -/
@[simp, grind =] theorem braidSeifertGenus_toMarkovQuotient (β : MarkovBraid) :
    (MarkovBraid.toMarkovQuotient β).braidSeifertGenus = MarkovBraid.braidSeifertGenus β := (rfl)

end MarkovQuotient

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup TauCeti.BraidWord TauCeti.KnotTheory

private theorem card_seifertLoops_mirror {n : ℕ} (w : BraidWord n) :
    #w.mirror.seifertLoops = #w.seifertLoops := by
  have h1 := card_seifertLoops_add_card_usedLevels w
  have h2 := card_seifertLoops_add_card_usedLevels w.mirror
  rw [usedLevels_mirror, length_mirror] at h2; omega

/-- Mirror reflection preserves `braidSeifertGenus`. -/
@[simp] theorem braidSeifertGenus_mirror (β : MarkovBraid) :
    braidSeifertGenus β.mirror = braidSeifertGenus β := by
  have hmem (γ : MarkovBraid) {g : ℕ}
      (h : ∃ (m : ℕ) (w : BraidWord (m + 1)),
        MarkovEquiv γ.mirror ⟨m, w.toBraid⟩ ∧ w.UsesAllLevels ∧ 2 * g = #w.seifertLoops) :
      ∃ (m : ℕ) (w : BraidWord (m + 1)),
        MarkovEquiv γ ⟨m, w.toBraid⟩ ∧ w.UsesAllLevels ∧ 2 * g = #w.seifertLoops :=
    let ⟨m, w, hM, hu, hg⟩ := h
    ⟨m, w.mirror,
      by simpa only [TauCeti.MarkovBraid.mirror_mirror, mirror_mk, toBraid_mirror] using hM.mirror,
      (usesAllLevels_mirror w).mpr hu, hg.trans (card_seifertLoops_mirror w).symm⟩
  rw [braidSeifertGenus_def, braidSeifertGenus_def]
  congr 1; ext g
  exact ⟨hmem β, fun h ↦ hmem β.mirror
    (by simpa only [Set.mem_ofPred_eq, TauCeti.MarkovBraid.mirror_mirror] using h)⟩

/-- Every knot admits an all-level Markov-equivalent braid word realizing
`braidSeifertGenus β`. -/
theorem IsKnot.exists_markovEquiv_card_seifertLoops_eq_two_mul_braidSeifertGenus
    {β : MarkovBraid} (hβ : β.IsKnot) :
    ∃ (m : ℕ) (w : BraidWord (m + 1)),
      MarkovEquiv β ⟨m, w.toBraid⟩ ∧ w.UsesAllLevels ∧
        2 * braidSeifertGenus β = #w.seifertLoops := by
  let S : Set ℕ := { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
    MarkovEquiv β ⟨m, w.toBraid⟩ ∧ w.UsesAllLevels ∧ 2 * g = #w.seifertLoops }
  have hne : S.Nonempty := by
    rcases β with ⟨n, b⟩
    obtain ⟨w, rfl, hu⟩ := exists_toBraid_eq_and_usesAllLevels b
    have hadd := hu.card_seifertLoops_add
    have hmod := length_add_mod_two_eq_componentCount_closure_mod_two w
    rw [(componentCount_closure_eq_one_iff_isKnot w).mpr hβ] at hmod
    exact ⟨#w.seifertLoops / 2, n, w, MarkovEquiv.refl _, hu, by omega⟩
  exact Nat.sInf_mem hne

/-- For every knot `β`, its algebraic genus is bounded above by its braided Seifert genus:
`algebraicGenus β ≤ braidSeifertGenus β`. -/
theorem IsKnot.algebraicGenus_le_braidSeifertGenus {β : MarkovBraid} (hβ : β.IsKnot) :
    algebraicGenus β ≤ braidSeifertGenus β := by
  obtain ⟨m, w, hM, hu, hg⟩ :=
    IsKnot.exists_markovEquiv_card_seifertLoops_eq_two_mul_braidSeifertGenus hβ
  rw [MarkovEquiv.algebraicGenus_eq hM, algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu,
    IntegralSquareMatrix.algebraicGenus_def]
  have hle := w.integralSeifertMatrix.minSEquivSize_le_fst
  rw [fst_integralSeifertMatrix] at hle; omega

end MarkovBraid

namespace BraidWord

open TauCeti.BraidWord TauCeti.BraidGroup TauCeti.KnotTheory

/-- **All-level completeness for knots**: every braid word `w : BraidWord (n + 1)` whose closure is
a knot uses all `n` generator levels. -/
theorem UsesAllLevels.of_isKnot {n : ℕ} {w : BraidWord (n + 1)}
    (hk : (⟨n, w.toBraid⟩ : MarkovBraid).IsKnot) : w.UsesAllLevels := by
  by_contra hnot
  have h0 : (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial = 0 := by
    rw [TauCeti.MarkovBraid.conwayPolynomial_mk, conwayPolynomial_eq_zero_of_not_usesAllLevels hnot]
  have h1 := MarkovBraid.IsKnot.coeff_zero_conwayPolynomial hk
  rw [h0, Polynomial.coeff_zero] at h1; omega

/-- Every braid word `w : BraidWord (n + 1)` closing to a knot has length at least `n` and even
length excess `w.length - n`. -/
theorem le_length_and_even_length_sub_of_isKnot {n : ℕ} {w : BraidWord (n + 1)}
    (hk : (⟨n, w.toBraid⟩ : MarkovBraid).IsKnot) : n ≤ w.length ∧ Even (w.length - n) := by
  have hle := (UsesAllLevels.of_isKnot hk).le_length
  have hmod := length_add_mod_two_eq_componentCount_closure_mod_two w
  rw [(componentCount_closure_eq_one_iff_isKnot w).mpr hk] at hmod
  exact ⟨hle, Nat.even_iff.mpr (by omega)⟩

/-- **Bennequin–Stallings genus formula for homogeneous braid knots**: for any homogeneous braid
word `w : BraidWord (n + 1)` closing to a knot, twice the braided Seifert genus equals
`w.length - n`. -/
theorem IsHomogeneous.two_mul_braidSeifertGenus_eq_sub {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hk : (⟨n, w.toBraid⟩ : MarkovBraid).IsKnot) :
    2 * MarkovBraid.braidSeifertGenus ⟨n, w.toBraid⟩ = w.length - n := by
  have hu := UsesAllLevels.of_isKnot hk
  obtain ⟨_, g, hg⟩ := le_length_and_even_length_sub_of_isKnot hk
  have hle : MarkovBraid.braidSeifertGenus ⟨n, w.toBraid⟩ ≤ g :=
    MarkovBraid.braidSeifertGenus_le_of_markovEquiv (MarkovEquiv.refl _) hu
      (by rw [hu.card_seifertLoops]; omega)
  obtain ⟨m, w', hM, _, hmin⟩ :=
    MarkovBraid.IsKnot.exists_markovEquiv_card_seifertLoops_eq_two_mul_braidSeifertGenus hk
  have hge := hw.card_seifertLoops_le_of_markovEquiv hu hM
  rw [hu.card_seifertLoops] at hge; omega

/-- **Bennequin genus formula for positive braid knots**: for any positive braid word
`w : BraidWord (n + 1)` closing to a knot, `2 * g_br(ŵ) = w.length - n`. -/
theorem IsPositive.two_mul_braidSeifertGenus_eq_sub {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) (hk : (⟨n, w.toBraid⟩ : MarkovBraid).IsKnot) :
    2 * MarkovBraid.braidSeifertGenus ⟨n, w.toBraid⟩ = w.length - n :=
  IsHomogeneous.two_mul_braidSeifertGenus_eq_sub hw.isHomogeneous hk

/-- **Bennequin genus formula for negative braid knots**: for any negative braid word
`w : BraidWord (n + 1)` closing to a knot, `2 * g_br(ŵ) = w.length - n`. -/
theorem IsNegative.two_mul_braidSeifertGenus_eq_sub {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsNegative) (hk : (⟨n, w.toBraid⟩ : MarkovBraid).IsKnot) :
    2 * MarkovBraid.braidSeifertGenus ⟨n, w.toBraid⟩ = w.length - n :=
  IsHomogeneous.two_mul_braidSeifertGenus_eq_sub hw.isHomogeneous hk

/-- For every homogeneous braid knot, twice the braided Seifert genus equals the `natDegree` of its
Conway polynomial. -/
theorem IsHomogeneous.two_mul_braidSeifertGenus_eq_natDegree_conwayPolynomial {n : ℕ}
    {w : BraidWord (n + 1)} (hw : w.IsHomogeneous) (hk : (⟨n, w.toBraid⟩ : MarkovBraid).IsKnot) :
    2 * MarkovBraid.braidSeifertGenus ⟨n, w.toBraid⟩ =
      (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.natDegree := by
  rw [IsHomogeneous.two_mul_braidSeifertGenus_eq_sub hw hk,
    hw.natDegree_markov_conwayPolynomial_eq_sub (UsesAllLevels.of_isKnot hk)]

/-- For every homogeneous braid knot, its braided Seifert genus equals its canonical algebraic
genus. -/
theorem IsHomogeneous.braidSeifertGenus_eq_algebraicGenus {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hk : (⟨n, w.toBraid⟩ : MarkovBraid).IsKnot) :
    MarkovBraid.braidSeifertGenus ⟨n, w.toBraid⟩ =
      MarkovBraid.algebraicGenus ⟨n, w.toBraid⟩ := by
  have h1 := IsHomogeneous.two_mul_braidSeifertGenus_eq_natDegree_conwayPolynomial hw hk
  have h2 := MarkovBraid.IsKnot.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial hk; omega

end BraidWord

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup TauCeti.BraidWord

/-- The trivial `1`-strand unknot has braided Seifert genus `0`. -/
@[simp] theorem braidSeifertGenus_one : braidSeifertGenus ⟨0, 1⟩ = 0 := by
  let w : BraidWord 1 := []
  have h2 := BraidWord.IsPositive.two_mul_braidSeifertGenus_eq_sub
    (by simp [w, isPositive_iff] : w.IsPositive)
    (by rw [show w.toBraid = 1 from toBraid_nil (n := 1), isKnot_iff, componentCount_one])
  rw [show w.toBraid = 1 from toBraid_nil (n := 1)] at h2; simp [w] at h2; omega

/-- Exact braided Seifert genus of the `(2, 2k + 1)` torus knot: `g_br(β₂(2k + 1)) = k`. -/
@[simp] theorem braidSeifertGenus_twoStrand_odd (k : ℕ) :
    braidSeifertGenus (twoStrand (2 * (k : ℤ) + 1)) = k := by
  let w : BraidWord 2 := List.replicate (2 * k + 1) ((0 : Fin 1), (1 : ℤˣ))
  have hto : w.toBraid = sigma (n := 2) 0 ^ (2 * (k : ℤ) + 1) := by
    rw [show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    exact toBraid_replicate_zero_one (2 * k + 1)
  have h2 := BraidWord.IsPositive.two_mul_braidSeifertGenus_eq_sub
    (isPositive_iff.mpr fun _ hx ↦ (List.mem_replicate.mp hx).2 ▸ rfl : w.IsPositive) (by
      rw [hto, ← twoStrand_def]; exact (isKnot_twoStrand_iff _).mpr ⟨k, rfl⟩)
  rw [hto, ← twoStrand_def, show w.length = 2 * k + 1 from List.length_replicate] at h2; omega

private def iteratedTrefoilWord : ∀ n : ℕ, BraidWord (n + 1)
  | 0 => []
  | n + 1 => (iteratedTrefoilWord n).connectedSum ([(0, 1), (0, 1), (0, 1)] : BraidWord 2)

private theorem toBraid_iteratedTrefoilWord :
    ∀ n : ℕ, (⟨n, (iteratedTrefoilWord n).toBraid⟩ : MarkovBraid) = iteratedTrefoil n
  | 0 => by rw [iteratedTrefoilWord, toBraid_nil (n := 1), iteratedTrefoil_zero]
  | n + 1 => by
    have h3 : TauCeti.BraidWord.toBraid (n := 2) [(0, 1), (0, 1), (0, 1)] =
        sigma (n := 2) 0 ^ (3 : ℤ) := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact toBraid_replicate_zero_one 3
    rw [iteratedTrefoil_succ, ← toBraid_iteratedTrefoilWord n, connectedSum_mk, twoStrand_def,
      iteratedTrefoilWord, toBraid_connectedSum, h3]

private theorem length_and_isPositive_iteratedTrefoilWord :
    ∀ n : ℕ, (iteratedTrefoilWord n).length = 3 * n ∧ (iteratedTrefoilWord n).IsPositive
  | 0 => ⟨rfl, by simp [iteratedTrefoilWord, isPositive_iff]⟩
  | n + 1 => by
    obtain ⟨hlen, hpos⟩ := length_and_isPositive_iteratedTrefoilWord n
    refine ⟨by rw [iteratedTrefoilWord, length_connectedSum, hlen]; change 3 * n + 3 = _; omega, ?_⟩
    rw [iteratedTrefoilWord, TauCeti.BraidWord.connectedSum_def, isPositive_iff]
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1; exact (isPositive_iff.mp hpos) y hy
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> rfl

/-- Exact braided Seifert genus of the `n`-fold iterated right-handed trefoil:
`g_br(𝒯_n) = n`. -/
@[simp] theorem braidSeifertGenus_iteratedTrefoil (n : ℕ) :
    braidSeifertGenus (iteratedTrefoil n) = n := by
  obtain ⟨hlen, hpos⟩ := length_and_isPositive_iteratedTrefoilWord n
  have h2 := BraidWord.IsPositive.two_mul_braidSeifertGenus_eq_sub hpos
    (by rw [toBraid_iteratedTrefoilWord n]; exact isKnot_iteratedTrefoil n)
  rw [toBraid_iteratedTrefoilWord n, hlen] at h2; omega

end MarkovBraid

end PaperLib
