module

public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import PaperLib.LinearAlgebra.LinearSet.Scattered

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.LinearSet.Basic
import PaperLib.LinearAlgebra.Projectivization.OddPlaneBounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Term Bonferroni Counting for Scattered Planes over Finite Fields with $q \ge 4$

Let $E / F$ be a finite field extension of degree $m = [E : F] \ge 5$ where $q = |F| \ge 4$.
Using a three-term Bonferroni inequality over the Grassmannian of $(m + 2)$-dimensional
$F$-subspaces of a $3$-dimensional $E$-vector space $V$, we prove unconditionally that there
exists a scattered $(m + 2)$-dimensional $F$-subspace $U \le V$, and consequently a $1$-scattered
$(m + 2)$-dimensional $F$-subspace of $E^3$.

All results are proved under standard Lean axioms.

## Main definitions

None.

## Main results

* `PaperLib.Projectivization.exists_isScatteredLinearSet_finrank_add_two_of_four_le_card`:
  for any finite field extension $E / F$ with $[E : F] \ge 5$ and $|F| \ge 4$, and any
  $3$-dimensional $E$-vector space $V$, there exists a scattered $F$-subspace $U \le V$ over
  $E$ of $F$-dimension $[E : F] + 2$.
* `PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_four_le_card`:
  for any finite field extension $E / F$ with $[E : F] \ge 5$ and $|F| \ge 4$, there exists a
  $1$-scattered $([E : F] + 2)$-dimensional $F$-subspace of $E^3$.

## References

* S. Lia, G. Longobardi, G. Marino, R. Trombetti, *Short rank-metric codes and scattered
  subspaces*, SIAM J. Discrete Math. **38** (2024), no. 4, 2578–2598,
  doi:10.1137/23m1574749.
* A. Blokhuis, M. Lavrauw, *Scattered spaces with respect to a spread in $\mathrm{PG}(n, q)$*,
  Geom. Dedicata **81** (2000), 15–31, doi:10.1023/a:1005283806897.
* Yang Xu, Haibin Kan, Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*,
  arXiv:2408.15592 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Projectivization

/-! ### 1. Combinatorial Helpers for Pairs and Triples -/

private lemma card_offDiag_rat {α : Type*} (s : Finset α) :
    (s.offDiag.card : ℚ) = (s.card : ℚ) * ((s.card : ℚ) - 1) := by
  rw [Finset.offDiag_card]
  generalize s.card = k
  rcases k with _ | n
  · simp
  · rw [Nat.cast_sub (Nat.le_mul_self (n + 1))]
    push_cast; ring

private noncomputable def orderedTriples {α : Type*} (s : Finset α) : Finset (α × α × α) :=
  @Finset.filter _ (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (fun _ ↦ Classical.propDecidable _) (s ×ˢ (s ×ˢ s))

private lemma mem_orderedTriples {α : Type*} {s : Finset α} {t : α × α × α} :
    t ∈ orderedTriples s ↔
      t.1 ∈ s ∧ t.2.1 ∈ s ∧ t.2.2 ∈ s ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  simp only [orderedTriples, Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma card_orderedTriples {α : Type*} (s : Finset α) :
    (orderedTriples s).card = s.card * (s.card - 1) * (s.card - 2) := by
  classical
  have hbij :
      (orderedTriples s).card =
        (s.sigma fun x ↦ (s.erase x).sigma fun y ↦ (s.erase x).erase y).card := by
    refine Finset.card_bij' (fun t _ ↦ ⟨t.1, ⟨t.2.1, t.2.2⟩⟩) (fun p _ ↦ (p.1, p.2.1, p.2.2))
      ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_orderedTriples] at ht
      simp only [Finset.mem_sigma, Finset.mem_erase, ne_eq]
      exact ⟨ht.1, ⟨Ne.symm ht.2.2.2.1, ht.2.1⟩, Ne.symm ht.2.2.2.2.2,
        Ne.symm ht.2.2.2.2.1, ht.2.2.1⟩
    · rintro ⟨x, y, z⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase, ne_eq] at hp
      rw [mem_orderedTriples]
      exact ⟨hp.1, hp.2.1.2, hp.2.2.2.2, Ne.symm hp.2.1.1, Ne.symm hp.2.2.2.1, Ne.symm hp.2.2.1⟩
    · intro _ _; rfl
    · rintro ⟨_, _, _⟩ _; rfl
  rw [hbij, Finset.card_sigma]
  calc
    ∑ x ∈ s, ((s.erase x).sigma fun y ↦ (s.erase x).erase y).card
        = ∑ x ∈ s, ∑ y ∈ s.erase x, ((s.erase x).erase y).card :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_sigma _ _
    _ = ∑ x ∈ s, ∑ _y ∈ s.erase x, (s.card - 2) := by
          refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
          rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, Nat.sub_sub]
    _ = ∑ x ∈ s, (s.card - 1) * (s.card - 2) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx]
    _ = s.card * (s.card - 1) * (s.card - 2) := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]

private lemma card_orderedTriples_rat {α : Type*} (s : Finset α) :
    ((orderedTriples s).card : ℚ) =
      (s.card : ℚ) * ((s.card : ℚ) - 1) * ((s.card : ℚ) - 2) := by
  rw [card_orderedTriples]
  generalize s.card = k
  rcases k with _ | _ | n
  · simp
  · simp
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n + 1 + 1),
      Nat.cast_sub (by omega : 2 ≤ n + 1 + 1)]
    push_cast; ring

/-! ### 2. Grassmannian Setup and Basic Subspace Counting -/

section GrassmannianBonferroni

private noncomputable def grassmannian (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Fintype V] (k : ℕ) : Finset (Submodule F V) :=
  Finset.univ.filter fun U : Submodule F V ↦ Module.finrank F U = k

private noncomputable def projLines (E V : Type*) [Field E] [AddCommGroup V] [Module E V]
    [Fintype V] : Finset (Submodule E V) :=
  Finset.univ.filter fun L : Submodule E V ↦ Module.finrank E L = 1

private noncomputable def linePlanes (F : Type*) [Field F] {E V : Type*} [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (L : Submodule E V) : Finset (Submodule F V) :=
  @Finset.filter _ (fun W : Submodule F V ↦ W ≤ L.restrictScalars F ∧ Module.finrank F W = 2)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_linePlanes {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L : Submodule E V} {W : Submodule F V} :
    W ∈ linePlanes F L ↔ W ≤ L.restrictScalars F ∧ Module.finrank F W = 2 := by
  simp only [linePlanes, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def badPlaneCount {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (U : Submodule F V) (L : Submodule E V) : ℕ :=
  (@Finset.filter _ (fun W ↦ W ≤ U) (fun _ ↦ Classical.propDecidable _) (linePlanes F L)).card

private noncomputable def badLineSet (E : Type*) [Field E] {F V : Type*} [Field F] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (U : Submodule F V) : Finset (Submodule E V) :=
  (projLines E V).filter fun L ↦ 1 ≤ badPlaneCount U L

private noncomputable def containsCount {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype V] (k : ℕ) (A : Submodule F V) : ℚ :=
  ((@Finset.filter _ (fun U ↦ A ≤ U)
    (fun _ ↦ Classical.propDecidable _) (grassmannian F V k)).card : ℚ)

private lemma containsCount_eq_sum {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype V] (k : ℕ) (A : Submodule F V) [DecidablePred fun U : Submodule F V ↦ A ≤ U] :
    containsCount k A = ∑ U ∈ grassmannian F V k, (if A ≤ U then (1 : ℚ) else 0) := by
  rw [containsCount, Finset.sum_boole, Finset.filter_congr_decidable]

private lemma finrank_F_eq_three_mul {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Finite V]
    (hV : Module.finrank E V = 3) :
    Module.finrank F V = 3 * Module.finrank F E := by
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : FiniteDimensional E V := Module.Finite.of_finite
  rw [← Module.finrank_mul_finrank F E V, hV, mul_comm]

private lemma finrank_restrictScalars_line {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L : Submodule E V} (hL : L ∈ projLines E V) :
    Module.finrank F (L.restrictScalars F) = Module.finrank F E := by
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : FiniteDimensional E L := Module.Finite.of_finite
  simp only [projLines, Finset.mem_filter, Finset.mem_univ, true_and] at hL
  have hmul := Module.finrank_mul_finrank F E L
  rw [hL, mul_one] at hmul
  have heq : (L.restrictScalars F) ≃ₗ[F] L :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [heq.finrank_eq, ← hmul]

private lemma card_grassmannian {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (hV : Module.finrank E V = 3) :
    (grassmannian F V (Module.finrank F E + 2)).card =
      qBinom (Fintype.card F) (3 * Module.finrank F E) (Module.finrank F E + 2) := by
  classical
  rw [grassmannian, Finset.filter_congr_decidable, Submodule.card_finrank_eq,
    finrank_F_eq_three_mul (E := E) hV]

private lemma card_projLines {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module E V] [Fintype V] (hV : Module.finrank E V = 3) :
    (projLines E V).card = qBinom (Fintype.card F ^ Module.finrank F E) 3 1 := by
  cases nonempty_fintype E
  classical
  rw [projLines, Finset.filter_congr_decidable, Submodule.card_finrank_eq, hV,
    Module.card_eq_pow_finrank (K := F) (V := E)]

private lemma card_linePlanes {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L : Submodule E V} (hL : L ∈ projLines E V) :
    (linePlanes F L).card = qBinom (Fintype.card F) (Module.finrank F E) 2 := by
  classical
  rw [linePlanes, Finset.filter_congr_decidable, Submodule.card_le_and_finrank_eq,
    finrank_restrictScalars_line hL]

private lemma card_grassmannian_pos {F E V : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (hV : Module.finrank E V = 3) (hm : 5 ≤ Module.finrank F E) :
    (0 : ℚ) < ((grassmannian F V (Module.finrank F E + 2)).card : ℚ) := by
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  cases nonempty_fintype F
  rw [card_grassmannian (E := E) hV]
  exact_mod_cast Nat.qBinom_pos (Fintype.card F)
    (by omega : Module.finrank F E + 2 ≤ 3 * Module.finrank F E)

private lemma containsCount_eq {F E V : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [Fintype V] (hV : Module.finrank E V = 3) (hm : 5 ≤ Module.finrank F E)
    {A : Submodule F V} {d : ℕ} (hA : Module.finrank F A = d)
    (hd : d ≤ Module.finrank F E + 2) :
    containsCount (Module.finrank F E + 2) A =
      ((grassmannian F V (Module.finrank F E + 2)).card : ℚ) *
        containmentProb (Fintype.card F) (Module.finrank F E) d := by
  classical
  set m := Module.finrank F E
  set q := Fintype.card F
  have hfilter :
      (@Finset.filter _ (fun U ↦ A ≤ U)
        (fun _ ↦ Classical.propDecidable _) (grassmannian F V (m + 2))) =
        Finset.univ.filter fun U : Submodule F V ↦
          A ≤ U ∧ U ≤ ⊤ ∧ Module.finrank F U = Module.finrank F A + (m + 2 - d) := by
    ext U
    simp only [grassmannian, Finset.mem_filter, Finset.mem_univ, true_and, le_top, hA]
    exact ⟨fun ⟨_h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, _h1⟩ ↦ ⟨by omega, h2⟩⟩
  rw [containsCount, hfilter, Finset.filter_congr_decidable,
    Submodule.card_le_and_le_and_finrank_eq (u := A) (a := ⊤) le_top,
    finrank_top, finrank_F_eq_three_mul (E := E) hV, hA, containmentProb_eq_natCast,
    card_grassmannian (E := E) hV]
  have hGne : ((qBinom q (3 * m) (m + 2) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.qBinom_pos q (by omega : m + 2 ≤ 3 * m)).ne'
  rw [mul_div_cancel₀ _ hGne]

private lemma badLineSet_empty_iff_isScattered {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (U : Submodule F V) :
    (badLineSet E U).card = 0 ↔ _root_.Projectivization.IsScatteredLinearSet E U := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  rw [Finset.card_eq_zero, badLineSet, Finset.eq_empty_iff_forall_notMem,
    _root_.Projectivization.isScatteredLinearSet_iff]
  have hiff : ∀ L ∈ projLines E V,
      ¬ 1 ≤ badPlaneCount U L ↔ Module.finrank F ↥((L.restrictScalars F) ⊓ U) ≤ 1 := by
    intro L _
    rw [badPlaneCount, not_le, Nat.lt_one_iff, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    have hex : (∃ W : Submodule F V, W ≤ (L.restrictScalars F) ⊓ U ∧ Module.finrank F W = 2) ↔
        2 ≤ Module.finrank F ↥((L.restrictScalars F) ⊓ U) :=
      Submodule.exists_le_and_finrank_eq_iff ((L.restrictScalars F) ⊓ U)
    constructor
    · intro h
      by_contra hgt
      obtain ⟨W, hWle, hWdim⟩ := hex.mpr (by omega)
      exact h W (Finset.mem_filter.mpr
        ⟨mem_linePlanes.mpr ⟨hWle.trans inf_le_left, hWdim⟩,
          hWle.trans inf_le_right⟩)
    · intro hle W hW
      simp only [Finset.mem_filter, linePlanes, Finset.mem_univ, true_and] at hW
      have h2 := hex.mp ⟨W, le_inf hW.1.1 hW.2, hW.1.2⟩
      omega
  constructor
  · intro h P
    rw [_root_.Projectivization.linearSetWeight_def]
    have hPmem : P.submodule ∈ projLines E V := by simp [projLines, P.finrank_submodule]
    exact (hiff P.submodule hPmem).mp fun h1 ↦ h P.submodule (Finset.mem_filter.mpr ⟨hPmem, h1⟩)
  · intro h L hmem
    simp only [Finset.mem_filter] at hmem
    apply (hiff L hmem.1).mpr _ hmem.2
    have hL : Module.finrank E L = 1 := (Finset.mem_filter.mp hmem.1).2
    have hLne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL; omega
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
    let P : Projectivization E V := _root_.Projectivization.mk E v hv0
    have hPL : P.submodule = L := by
      rw [_root_.Projectivization.submodule_mk]
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL))
        (by rw [finrank_span_singleton hv0, hL])
    have hP := h P
    rw [_root_.Projectivization.linearSetWeight_def, hPL] at hP
    exact hP

private lemma inf_eq_bot_of_ne_projLines {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [Fintype V] {L₁ L₂ : Submodule E V}
    (hL₁ : L₁ ∈ projLines E V) (hL₂ : L₂ ∈ projLines E V) (hne : L₁ ≠ L₂) :
    L₁ ⊓ L₂ = ⊥ := by
  have : FiniteDimensional E V := Module.Finite.of_finite
  simp only [projLines, Finset.mem_filter, Finset.mem_univ, true_and] at hL₁ hL₂
  have hle : Module.finrank E ↥(L₁ ⊓ L₂) ≤ 1 := hL₁ ▸ Submodule.finrank_mono inf_le_left
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · exact Submodule.finrank_eq_zero.mp h0
  · exfalso
    have heq₁ : L₁ ⊓ L₂ = L₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hL₁.symm)
    have heq₂ : L₁ ⊓ L₂ = L₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hL₂.symm)
    exact hne (heq₁.symm.trans heq₂)

private lemma finrank_sup_two_linePlanes {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L₁ L₂ : Submodule E V} (hL₁ : L₁ ∈ projLines E V) (hL₂ : L₂ ∈ projLines E V)
    (hne : L₁ ≠ L₂) {W₁ W₂ : Submodule F V}
    (hW₁ : W₁ ∈ linePlanes F L₁) (hW₂ : W₂ ∈ linePlanes F L₂) :
    Module.finrank F ↥(W₁ ⊔ W₂) = 4 := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  simp only [linePlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hW₁ hW₂
  have hinfE : L₁ ⊓ L₂ = ⊥ := inf_eq_bot_of_ne_projLines hL₁ hL₂ hne
  have hinfW : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv₁, hv₂⟩
    have hv : v ∈ L₁ ⊓ L₂ := ⟨hW₁.1 hv₁, hW₂.1 hv₂⟩
    rw [hinfE] at hv
    exact hv
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hinfW, finrank_bot, add_zero, hW₁.2, hW₂.2] at hgrass
  exact hgrass

private lemma finrank_sup_same_line_cases {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L : Submodule E V} {W₁ W₂ : Submodule F V}
    (hW₁ : W₁ ∈ linePlanes F L) (hW₂ : W₂ ∈ linePlanes F L) (hne : W₁ ≠ W₂) :
    Module.finrank F ↥(W₁ ⊔ W₂) = 3 ∨ Module.finrank F ↥(W₁ ⊔ W₂) = 4 := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  simp only [linePlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hW₁ hW₂
  have hlt : Module.finrank F ↥(W₁ ⊓ W₂) < 2 := by
    have hle : Module.finrank F ↥(W₁ ⊓ W₂) ≤ 2 := hW₁.2 ▸ Submodule.finrank_mono inf_le_left
    by_contra hge
    have heq2 : Module.finrank F ↥(W₁ ⊓ W₂) = 2 := by omega
    have h1 : W₁ ⊓ W₂ = W₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (heq2.trans hW₁.2.symm)
    have h2 : W₁ ⊓ W₂ = W₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (heq2.trans hW₂.2.symm)
    exact hne (h1.symm.trans h2)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hW₁.2, hW₂.2] at hgrass
  omega

private lemma finrank_sup_three_same_two_lines {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L₁ L₂ : Submodule E V} (hL₁ : L₁ ∈ projLines E V) (hL₂ : L₂ ∈ projLines E V)
    (hne : L₁ ≠ L₂) {W₁ W₁' W₂ : Submodule F V}
    (hW₁ : W₁ ∈ linePlanes F L₁) (hW₁' : W₁' ∈ linePlanes F L₁) (hW₂ : W₂ ∈ linePlanes F L₂) :
    Module.finrank F ↥(W₁ ⊔ W₁' ⊔ W₂) = Module.finrank F ↥(W₁ ⊔ W₁') + 2 := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  simp only [linePlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hW₁ hW₁' hW₂
  have hinfE : L₁ ⊓ L₂ = ⊥ := inf_eq_bot_of_ne_projLines hL₁ hL₂ hne
  have hle1 : W₁ ⊔ W₁' ≤ L₁.restrictScalars F := sup_le hW₁.1 hW₁'.1
  have hinf : (W₁ ⊔ W₁') ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv₁, hv₂⟩
    have hv : v ∈ L₁ ⊓ L₂ := ⟨hle1 hv₁, hW₂.1 hv₂⟩
    rw [hinfE] at hv
    exact hv
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (W₁ ⊔ W₁') W₂
  rw [hinf, finrank_bot, add_zero, hW₂.2] at hgrass
  exact hgrass

/-! ### 3. First and Second Moment Bonferroni Bounds -/

private lemma sum_S1_le {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (hV : Module.finrank E V = 3) (hm : 5 ≤ Module.finrank F E) :
    ∑ U ∈ grassmannian F V (Module.finrank F E + 2), ((badLineSet E U).card : ℚ) ≤
      ((grassmannian F V (Module.finrank F E + 2)).card : ℚ) *
        (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
          qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 *
          containmentProb (Fintype.card F) (Module.finrank F E) 2) := by
  classical
  set m := Module.finrank F E
  set q := Fintype.card F
  have hpt : ∀ U ∈ grassmannian F V (m + 2),
      ((badLineSet E U).card : ℚ) ≤ ∑ L ∈ projLines E V, (badPlaneCount U L : ℚ) := by
    intro U _
    rw [badLineSet, ← Finset.sum_boole]
    refine Finset.sum_le_sum fun L _ ↦ ?_
    split_ifs with h
    · exact_mod_cast h
    · positivity
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  have hexp :
      ∑ U ∈ grassmannian F V (m + 2), ∑ L ∈ projLines E V, (badPlaneCount U L : ℚ) =
        ∑ L ∈ projLines E V, ∑ W ∈ linePlanes F L, containsCount (m + 2) W := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    calc
      ∑ U ∈ grassmannian F V (m + 2), (badPlaneCount U L : ℚ)
          = ∑ U ∈ grassmannian F V (m + 2), ∑ W ∈ linePlanes F L,
              (if W ≤ U then (1 : ℚ) else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [badPlaneCount, Finset.sum_boole, Finset.filter_congr_decidable]
      _ = ∑ W ∈ linePlanes F L, ∑ U ∈ grassmannian F V (m + 2),
              (if W ≤ U then (1 : ℚ) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun W _ ↦ (containsCount_eq_sum (m + 2) W).symm
  rw [hexp]
  have hinner :
      ∑ L ∈ projLines E V, ∑ W ∈ linePlanes F L, containsCount (m + 2) W =
        ∑ L ∈ projLines E V, ∑ _W ∈ linePlanes F L,
          ((grassmannian F V (m + 2)).card : ℚ) * containmentProb q m 2 := by
    refine Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun W hW ↦ ?_
    simp only [linePlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hW
    exact containsCount_eq (E := E) hV hm hW.2 (by omega)
  rw [hinner]
  have h1 :
      ∑ L ∈ projLines E V,
          ((linePlanes F L).card : ℚ) *
            (((grassmannian F V (m + 2)).card : ℚ) * containmentProb q m 2) =
        ∑ _L ∈ projLines E V,
          ((qBinom q m 2 : ℕ) : ℚ) *
            (((grassmannian F V (m + 2)).card : ℚ) * containmentProb q m 2) :=
    Finset.sum_congr rfl fun L hL ↦ by rw [card_linePlanes hL]
  simp only [Finset.sum_const, nsmul_eq_mul] at h1 ⊢
  rw [h1, card_projLines (F := F) hV, qBinom_natCast_eq, qBinom_natCast_eq, Nat.cast_pow]
  ring

private lemma sum_T2_eq {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (hV : Module.finrank E V = 3) (hm : 5 ≤ Module.finrank F E) :
    (1 / 2 : ℚ) *
        ∑ U ∈ grassmannian F V (Module.finrank F E + 2),
          ∑ p ∈ (projLines E V).offDiag,
            (badPlaneCount U p.1 : ℚ) * (badPlaneCount U p.2 : ℚ) =
      ((grassmannian F V (Module.finrank F E + 2)).card : ℚ) *
        (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
            (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 - 1) / 2 *
          qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 ^ 2 *
          containmentProb (Fintype.card F) (Module.finrank F E) 4) := by
  classical
  set m := Module.finrank F E
  set q := Fintype.card F
  have hswap :
      ∑ U ∈ grassmannian F V (m + 2),
          ∑ p ∈ (projLines E V).offDiag, (badPlaneCount U p.1 : ℚ) * (badPlaneCount U p.2 : ℚ) =
        ∑ p ∈ (projLines E V).offDiag,
          ∑ W₁ ∈ linePlanes F p.1, ∑ W₂ ∈ linePlanes F p.2, containsCount (m + 2) (W₁ ⊔ W₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hprod : ∀ U : Submodule F V,
        (badPlaneCount U p.1 : ℚ) * (badPlaneCount U p.2 : ℚ) =
          ∑ W₁ ∈ linePlanes F p.1, ∑ W₂ ∈ linePlanes F p.2,
            (if W₁ ⊔ W₂ ≤ U then (1 : ℚ) else 0) := by
      intro U
      rw [badPlaneCount, badPlaneCount, ← Finset.sum_boole, ← Finset.sum_boole, Finset.sum_mul]
      refine Finset.sum_congr rfl fun W₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₂ _ ↦ ?_
      by_cases h1 : W₁ ≤ U <;> by_cases h2 : W₂ ≤ U <;> simp [h1, h2, sup_le_iff]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun W₂ _ ↦ (containsCount_eq_sum (m + 2) (W₁ ⊔ W₂)).symm
  rw [hswap]
  have heval :
      ∑ p ∈ (projLines E V).offDiag, ∑ W₁ ∈ linePlanes F p.1, ∑ W₂ ∈ linePlanes F p.2,
          containsCount (m + 2) (W₁ ⊔ W₂) =
        ∑ p ∈ (projLines E V).offDiag, ∑ _W₁ ∈ linePlanes F p.1, ∑ _W₂ ∈ linePlanes F p.2,
          ((grassmannian F V (m + 2)).card : ℚ) * containmentProb q m 4 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_offDiag] at hp
    refine Finset.sum_congr rfl fun W₁ hW₁ ↦ Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
    exact containsCount_eq (E := E) hV hm
      (finrank_sup_two_linePlanes hp.1 hp.2.1 hp.2.2 hW₁ hW₂) (by omega)
  rw [heval]
  have h1 :
      ∑ p ∈ (projLines E V).offDiag,
          ((linePlanes F p.1).card : ℚ) * (((linePlanes F p.2).card : ℚ) *
            (((grassmannian F V (m + 2)).card : ℚ) * containmentProb q m 4)) =
        ∑ _p ∈ (projLines E V).offDiag,
          ((qBinom q m 2 : ℕ) : ℚ) ^ 2 *
            (((grassmannian F V (m + 2)).card : ℚ) * containmentProb q m 4) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_offDiag] at hp
    rw [card_linePlanes hp.1, card_linePlanes hp.2.1]; ring
  simp only [Finset.sum_const, nsmul_eq_mul] at h1 ⊢
  rw [h1, card_offDiag_rat, card_projLines (F := F) hV, qBinom_natCast_eq, qBinom_natCast_eq,
    Nat.cast_pow]
  ring

private lemma card_same_line_pairs_dim_three {F E V : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [Fintype V] {L : Submodule E V} (hL : L ∈ projLines E V) :
    (@Finset.filter _ (fun wp : Submodule F V × Submodule F V ↦ Module.finrank F ↥(wp.1 ⊔ wp.2) = 3)
      (fun _ ↦ Classical.propDecidable _) (linePlanes F L).offDiag).card =
      qBinom (Fintype.card F) (Module.finrank F E) 3 *
        ((Fintype.card F ^ 2 + Fintype.card F + 1) * (Fintype.card F ^ 2 + Fintype.card F)) := by
  classical
  set m := Module.finrank F E
  set q := Fintype.card F
  let Zs : Finset (Submodule F V) :=
    Finset.univ.filter fun Z : Submodule F V ↦ Z ≤ L.restrictScalars F ∧ Module.finrank F Z = 3
  let planesIn (Z : Submodule F V) : Finset (Submodule F V) :=
    Finset.univ.filter fun W : Submodule F V ↦ W ≤ Z ∧ Module.finrank F W = 2
  have hbij :
      (@Finset.filter _ (fun wp : Submodule F V × Submodule F V ↦ Module.finrank F ↥(wp.1 ⊔ wp.2) =
        3)
        (fun _ ↦ Classical.propDecidable _) (linePlanes F L).offDiag).card =
        (Zs.sigma fun Z ↦ (planesIn Z).offDiag).card := by
    refine Finset.card_bij' (fun wp _ ↦ ⟨wp.1 ⊔ wp.2, wp⟩) (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro wp hwp
      simp only [Finset.mem_filter, Finset.mem_offDiag, linePlanes, Finset.mem_univ, true_and,
        Finset.mem_sigma, Zs, planesIn] at hwp ⊢
      exact ⟨⟨sup_le hwp.1.1.1 hwp.1.2.1.1, hwp.2⟩, ⟨le_sup_left, hwp.1.1.2⟩,
        ⟨le_sup_right, hwp.1.2.1.2⟩, hwp.1.2.2⟩
    · rintro ⟨Z, W₁, W₂⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
        Zs, planesIn, linePlanes] at hp ⊢
      have hW₁ : W₁ ∈ linePlanes F L := by simp [linePlanes, hp.2.1.1.trans hp.1.1, hp.2.1.2]
      have hW₂ : W₂ ∈ linePlanes F L := by simp [linePlanes, hp.2.2.1.1.trans hp.1.1, hp.2.2.1.2]
      have hdim_le : Module.finrank F ↥(W₁ ⊔ W₂) ≤ 3 :=
        hp.1.2 ▸ Submodule.finrank_mono (sup_le hp.2.1.1 hp.2.2.1.1)
      have hdim_cases := finrank_sup_same_line_cases hW₁ hW₂ hp.2.2.2
      exact ⟨⟨⟨hp.2.1.1.trans hp.1.1, hp.2.1.2⟩, ⟨hp.2.2.1.1.trans hp.1.1, hp.2.2.1.2⟩,
        hp.2.2.2⟩, by omega⟩
    · intro _ _; rfl
    · rintro ⟨Z, W₁, W₂⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
        Zs, planesIn] at hp
      have hW₁ : W₁ ∈ linePlanes F L := by simp [linePlanes, hp.2.1.1.trans hp.1.1, hp.2.1.2]
      have hW₂ : W₂ ∈ linePlanes F L := by simp [linePlanes, hp.2.2.1.1.trans hp.1.1, hp.2.2.1.2]
      have hle : W₁ ⊔ W₂ ≤ Z := sup_le hp.2.1.1 hp.2.2.1.1
      have hdim_le : Module.finrank F ↥(W₁ ⊔ W₂) ≤ 3 := hp.1.2 ▸ Submodule.finrank_mono hle
      have hdim_cases := finrank_sup_same_line_cases hW₁ hW₂ hp.2.2.2
      have hdim3 : Module.finrank F ↥(W₁ ⊔ W₂) = 3 := by omega
      ext1
      · exact Submodule.eq_of_le_of_finrank_eq hle (hdim3.trans hp.1.2.symm)
      · rfl
  rw [hbij, Finset.card_sigma]
  have hinner : ∀ Z ∈ Zs, ((planesIn Z).offDiag).card = (q ^ 2 + q + 1) * (q ^ 2 + q) := by
    intro Z hZ
    simp only [Zs, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
    have hcard : (planesIn Z).card = q ^ 2 + q + 1 := by
      dsimp only [planesIn]
      rw [Finset.filter_congr_decidable, Submodule.card_le_and_finrank_eq, hZ.2,
        qBinom_three_two_nat]
    rw [Finset.offDiag_card, hcard]
    zify [Nat.le_mul_self (q ^ 2 + q + 1)]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  dsimp only [Zs]
  rw [Finset.filter_congr_decidable, Submodule.card_le_and_finrank_eq,
    finrank_restrictScalars_line hL]

private lemma sum_C2_le {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (hV : Module.finrank E V = 3) (hm : 5 ≤ Module.finrank F E) :
    ∑ U ∈ grassmannian F V (Module.finrank F E + 2),
        ∑ p ∈ (projLines E V).offDiag,
          ((badPlaneCount U p.1 : ℚ) * ((badPlaneCount U p.1 : ℚ) - 1) / 2) *
            (badPlaneCount U p.2 : ℚ) ≤
      ((grassmannian F V (Module.finrank F E + 2)).card : ℚ) *
        (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
            (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 - 1) *
            qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 *
            (qBinom (Fintype.card F : ℚ) (Module.finrank F E) 3 *
              (((Fintype.card F : ℚ) ^ 2 + (Fintype.card F : ℚ) + 1) *
                ((Fintype.card F : ℚ) ^ 2 + (Fintype.card F : ℚ))) / 2) *
            containmentProb (Fintype.card F) (Module.finrank F E) 5 +
          qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
            (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 - 1) / 2 *
            qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 ^ 3 *
            containmentProb (Fintype.card F) (Module.finrank F E) 6) := by
  classical
  set m := Module.finrank F E
  set q := Fintype.card F
  have hrew :
      ∑ U ∈ grassmannian F V (m + 2),
          ∑ p ∈ (projLines E V).offDiag,
            ((badPlaneCount U p.1 : ℚ) * ((badPlaneCount U p.1 : ℚ) - 1) / 2) *
              (badPlaneCount U p.2 : ℚ) =
        (1 / 2 : ℚ) *
          ∑ p ∈ (projLines E V).offDiag,
            ∑ wp ∈ (linePlanes F p.1).offDiag, ∑ W₂ ∈ linePlanes F p.2,
              containsCount (m + 2) (wp.1 ⊔ wp.2 ⊔ W₂) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpt : ∀ U : Submodule F V,
        ((badPlaneCount U p.1 : ℚ) * ((badPlaneCount U p.1 : ℚ) - 1) / 2) *
            (badPlaneCount U p.2 : ℚ) =
          (1 / 2 : ℚ) *
            ∑ wp ∈ (linePlanes F p.1).offDiag, ∑ W₂ ∈ linePlanes F p.2,
              (if wp.1 ⊔ wp.2 ⊔ W₂ ≤ U then (1 : ℚ) else 0) := by
      intro U
      have hoff :
          (badPlaneCount U p.1 : ℚ) * ((badPlaneCount U p.1 : ℚ) - 1) =
            ∑ wp ∈ (linePlanes F p.1).offDiag,
              (if wp.1 ≤ U ∧ wp.2 ≤ U then (1 : ℚ) else 0) := by
        rw [badPlaneCount, ← card_offDiag_rat, Finset.sum_boole]
        congr 2; ext wp; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
      rw [div_eq_mul_inv, mul_right_comm, mul_comm _ (2 : ℚ)⁻¹, ← one_div, mul_assoc]
      congr 1
      rw [← mul_assoc, hoff, badPlaneCount, ← Finset.sum_boole, Finset.sum_mul]
      refine Finset.sum_congr rfl fun wp _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₂ _ ↦ ?_
      by_cases h1 : wp.1 ≤ U <;> by_cases h2 : wp.2 ≤ U <;> by_cases h3 : W₂ ≤ U <;>
        simp [h1, h2, h3, sup_le_iff]
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun wp _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun W₂ _ ↦ (containsCount_eq_sum (m + 2) (wp.1 ⊔ wp.2 ⊔ W₂)).symm
  rw [hrew]
  have hinner_le : ∀ p ∈ (projLines E V).offDiag,
      ∑ wp ∈ (linePlanes F p.1).offDiag, ∑ W₂ ∈ linePlanes F p.2,
          containsCount (m + 2) (wp.1 ⊔ wp.2 ⊔ W₂) ≤
        ((grassmannian F V (m + 2)).card : ℚ) * ((qBinom q m 2 : ℕ) : ℚ) *
          (((qBinom q m 3 * ((q ^ 2 + q + 1) * (q ^ 2 + q)) : ℕ) : ℚ) *
              containmentProb q m 5 +
            (((qBinom q m 2 : ℕ) : ℚ) ^ 2) * containmentProb q m 6) := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    have hsplit : ∀ wp ∈ (linePlanes F p.1).offDiag,
        ∑ W₂ ∈ linePlanes F p.2, containsCount (m + 2) (wp.1 ⊔ wp.2 ⊔ W₂) =
          ((grassmannian F V (m + 2)).card : ℚ) * ((qBinom q m 2 : ℕ) : ℚ) *
            (if Module.finrank F ↥(wp.1 ⊔ wp.2) = 3 then containmentProb q m 5
              else containmentProb q m 6) := by
      intro wp hwp
      rw [Finset.mem_offDiag] at hwp
      have hcases := finrank_sup_same_line_cases hwp.1 hwp.2.1 hwp.2.2
      have hW2sum :
          ∑ W₂ ∈ linePlanes F p.2, containsCount (m + 2) (wp.1 ⊔ wp.2 ⊔ W₂) =
            ∑ _W₂ ∈ linePlanes F p.2,
              ((grassmannian F V (m + 2)).card : ℚ) *
                (if Module.finrank F ↥(wp.1 ⊔ wp.2) = 3 then containmentProb q m 5
                  else containmentProb q m 6) := by
        refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
        have hdim := finrank_sup_three_same_two_lines hp.1 hp.2.1 hp.2.2 hwp.1 hwp.2.1 hW₂
        rcases hcases with h3 | h4
        · rw [h3] at hdim ⊢
          simp only [↓reduceIte]
          exact containsCount_eq (E := E) hV hm hdim (by omega)
        · rw [h4] at hdim ⊢
          simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
          exact containsCount_eq (E := E) hV hm hdim (by omega)
      rw [hW2sum, Finset.sum_const, nsmul_eq_mul, card_linePlanes hp.2.1]; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_ite :
        ∑ wp ∈ (linePlanes F p.1).offDiag,
            (if Module.finrank F ↥(wp.1 ⊔ wp.2) = 3 then containmentProb q m 5
              else containmentProb q m 6) =
          ((((linePlanes F p.1).offDiag).filter
              fun wp : Submodule F V × Submodule F V ↦
                Module.finrank F ↥(wp.1 ⊔ wp.2) = 3).card : ℚ) *
              containmentProb q m 5 +
            ((((linePlanes F p.1).offDiag).filter
              fun wp : Submodule F V × Submodule F V ↦
                ¬ Module.finrank F ↥(wp.1 ⊔ wp.2) = 3).card : ℚ) *
              containmentProb q m 6 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (linePlanes F p.1).offDiag)
        (p := fun wp : Submodule F V × Submodule F V ↦ Module.finrank F ↥(wp.1 ⊔ wp.2) = 3)]
      congr 1
      · rw [Finset.sum_congr rfl (fun wp hwp ↦
            ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_filter.mp hwp).2 hn),
          Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_congr rfl (fun wp hwp ↦
            ite_eq_right_iff.mpr fun hy ↦ absurd hy (Finset.mem_filter.mp hwp).2),
          Finset.sum_const, nsmul_eq_mul]
    have hcard3 :
        (((linePlanes F p.1).offDiag).filter
          fun wp : Submodule F V × Submodule F V ↦ Module.finrank F ↥(wp.1 ⊔ wp.2) = 3).card =
          qBinom q m 3 * ((q ^ 2 + q + 1) * (q ^ 2 + q)) := by
      convert card_same_line_pairs_dim_three hp.1
    rw [hsum_ite, hcard3]
    have hc6_nn : (0 : ℚ) ≤ containmentProb q m 6 := by rw [containmentProb_eq_natCast]; positivity
    have hcard4_le :
        ((((linePlanes F p.1).offDiag).filter
            fun wp : Submodule F V × Submodule F V ↦
              ¬ Module.finrank F ↥(wp.1 ⊔ wp.2) = 3).card : ℚ) ≤
          ((qBinom q m 2 : ℕ) : ℚ) ^ 2 := by
      have hsub : (((linePlanes F p.1).offDiag).filter
            fun wp : Submodule F V × Submodule F V ↦
              ¬ Module.finrank F ↥(wp.1 ⊔ wp.2) = 3).card ≤ (linePlanes F p.1).card ^ 2 := by
        calc _ ≤ ((linePlanes F p.1).offDiag).card := Finset.card_filter_le _ _
          _ ≤ (linePlanes F p.1).card * (linePlanes F p.1).card := by
            rw [Finset.offDiag_card]; exact Nat.sub_le _ _
          _ = (linePlanes F p.1).card ^ 2 := (sq _).symm
      rw [card_linePlanes hp.1] at hsub; exact_mod_cast hsub
    have hmul6 := mul_le_mul_of_nonneg_right hcard4_le hc6_nn
    linarith
  have hsum_le := Finset.sum_le_sum hinner_le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℚ) ≤ 1 / 2)).trans (le_of_eq ?_)
  rw [card_offDiag_rat, card_projLines (F := F) hV]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, qBinom_natCast_eq]
  ring

private lemma sum_pairs_ge {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (hV : Module.finrank E V = 3) (hm : 5 ≤ Module.finrank F E) :
    ((grassmannian F V (Module.finrank F E + 2)).card : ℚ) *
        (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
            (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 - 1) / 2 *
          qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 ^ 2 *
          containmentProb (Fintype.card F) (Module.finrank F E) 4 -
        (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
            (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 - 1) *
            qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 *
            (qBinom (Fintype.card F : ℚ) (Module.finrank F E) 3 *
              (((Fintype.card F : ℚ) ^ 2 + (Fintype.card F : ℚ) + 1) *
                ((Fintype.card F : ℚ) ^ 2 + (Fintype.card F : ℚ))) / 2) *
            containmentProb (Fintype.card F) (Module.finrank F E) 5 +
          qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
            (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 - 1) / 2 *
            qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 ^ 3 *
            containmentProb (Fintype.card F) (Module.finrank F E) 6)) ≤
      ∑ U ∈ grassmannian F V (Module.finrank F E + 2),
        ((badLineSet E U).card : ℚ) * (((badLineSet E U).card : ℚ) - 1) / 2 := by
  classical
  set m := Module.finrank F E
  have hpt : ∀ U ∈ grassmannian F V (m + 2),
      (1 / 2 : ℚ) * ∑ p ∈ (projLines E V).offDiag,
          (badPlaneCount U p.1 : ℚ) * (badPlaneCount U p.2 : ℚ) -
        ∑ p ∈ (projLines E V).offDiag,
          ((badPlaneCount U p.1 : ℚ) * ((badPlaneCount U p.1 : ℚ) - 1) / 2) *
            (badPlaneCount U p.2 : ℚ) ≤
        ((badLineSet E U).card : ℚ) * (((badLineSet E U).card : ℚ) - 1) / 2 := by
    intro U _
    have hcard :
        ((badLineSet E U).card : ℚ) * (((badLineSet E U).card : ℚ) - 1) / 2 =
          (1 / 2 : ℚ) * ∑ p ∈ (projLines E V).offDiag,
            (if 1 ≤ badPlaneCount U p.1 ∧ 1 ≤ badPlaneCount U p.2 then (1 : ℚ) else 0) := by
      rw [← card_offDiag_rat, div_eq_mul_inv, mul_comm _ (2 : ℚ)⁻¹, ← one_div]
      congr 1; rw [Finset.sum_boole]; congr 2; ext p
      simp only [Finset.mem_offDiag, Finset.mem_filter, badLineSet]; tauto
    rw [hcard]
    have hsymm :
        ∑ p ∈ (projLines E V).offDiag,
            (badPlaneCount U p.1 : ℚ) *
              ((badPlaneCount U p.2 : ℚ) * ((badPlaneCount U p.2 : ℚ) - 1) / 2) =
          ∑ p ∈ (projLines E V).offDiag,
            ((badPlaneCount U p.1 : ℚ) * ((badPlaneCount U p.1 : ℚ) - 1) / 2) *
              (badPlaneCount U p.2 : ℚ) := by
      refine Finset.sum_equiv (Equiv.prodComm _ _) ?_ ?_
      · intro p; simp only [Finset.mem_offDiag, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
          ne_comm]; tauto
      · intro p _; simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
    have hind :
        ∑ p ∈ (projLines E V).offDiag,
            ((badPlaneCount U p.1 : ℚ) * (badPlaneCount U p.2 : ℚ) -
              (badPlaneCount U p.1 : ℚ) *
                ((badPlaneCount U p.2 : ℚ) * ((badPlaneCount U p.2 : ℚ) - 1) / 2) -
              ((badPlaneCount U p.1 : ℚ) * ((badPlaneCount U p.1 : ℚ) - 1) / 2) *
                (badPlaneCount U p.2 : ℚ)) ≤
          ∑ p ∈ (projLines E V).offDiag,
            (if 1 ≤ badPlaneCount U p.1 ∧ 1 ≤ badPlaneCount U p.2 then (1 : ℚ) else 0) :=
      Finset.sum_le_sum fun p _ ↦ indicator_prod_ge (badPlaneCount U p.1) (badPlaneCount U p.2)
    simp only [Finset.sum_sub_distrib, hsymm] at hind
    linarith
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hT2 := sum_T2_eq (F := F) (E := E) (V := V) hV hm
  have hC2 := sum_C2_le (F := F) (E := E) (V := V) hV hm
  linarith

/-! ### 4. Third Moment Bonferroni Bound and Collinear Fiber Analysis -/

private noncomputable def collinearTriples (E V : Type*) [Field E] [AddCommGroup V] [Module E V]
    [Fintype V] : Finset (Submodule E V × Submodule E V × Submodule E V) :=
  @Finset.filter _ (fun t ↦ t.2.2 ≤ t.1 ⊔ t.2.1)
    (fun _ ↦ Classical.propDecidable _) (orderedTriples (projLines E V))

private lemma card_collinearTriples_le {F E V : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] [AddCommGroup V] [Module E V] [Fintype V]
    (hV : Module.finrank E V = 3) :
    ((collinearTriples E V).card : ℚ) ≤
      qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
        ((Fintype.card F : ℚ) ^ Module.finrank F E + 1) *
        (Fintype.card F : ℚ) ^ Module.finrank F E *
        ((Fintype.card F : ℚ) ^ Module.finrank F E - 1) := by
  cases nonempty_fintype E
  classical
  have : FiniteDimensional E V := Module.Finite.of_finite
  set Q := Fintype.card E
  have hQ : Q = Fintype.card F ^ Module.finrank F E := Module.card_eq_pow_finrank (K := F) (V := E)
  let planesE : Finset (Submodule E V) :=
    Finset.univ.filter fun P : Submodule E V ↦ Module.finrank E P = 2
  let linesIn (P : Submodule E V) : Finset (Submodule E V) :=
    Finset.univ.filter fun L : Submodule E V ↦ L ≤ P ∧ Module.finrank E L = 1
  have hinj :
      (collinearTriples E V).card ≤ (planesE.sigma fun P ↦ orderedTriples (linesIn P)).card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ ⟨t.1 ⊔ t.2.1, t⟩) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, collinearTriples, Finset.mem_filter, mem_orderedTriples] at ht
      have hinf := inf_eq_bot_of_ne_projLines ht.1.1 ht.1.2.1 ht.1.2.2.2.1
      have hdim1 : Module.finrank E t.1 = 1 := (Finset.mem_filter.mp ht.1.1).2
      have hdim2 : Module.finrank E t.2.1 = 1 := (Finset.mem_filter.mp ht.1.2.1).2
      have hdim3 : Module.finrank E t.2.2 = 1 := (Finset.mem_filter.mp ht.1.2.2.1).2
      have hdimP : Module.finrank E ↥(t.1 ⊔ t.2.1) = 2 := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq t.1 t.2.1
        rw [hinf, finrank_bot, add_zero, hdim1, hdim2] at hgrass
        exact hgrass
      simp only [Finset.mem_coe, Finset.mem_sigma, planesE, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_orderedTriples, linesIn]
      exact ⟨hdimP, ⟨le_sup_left, hdim1⟩, ⟨le_sup_right, hdim2⟩, ⟨ht.2, hdim3⟩,
        ht.1.2.2.2.1, ht.1.2.2.2.2.1, ht.1.2.2.2.2.2⟩
    · intro _ _ _ _ heq
      exact congrArg Sigma.snd heq
  have hsigma :
      ((planesE.sigma fun P ↦ orderedTriples (linesIn P)).card : ℚ) =
        qBinom (Q : ℚ) 3 1 * ((Q : ℚ) + 1) * (Q : ℚ) * ((Q : ℚ) - 1) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    have hinner : ∀ P ∈ planesE,
        ((orderedTriples (linesIn P)).card : ℚ) = ((Q : ℚ) + 1) * (Q : ℚ) * ((Q : ℚ) - 1) := by
      intro P hP
      simp only [planesE, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hcard : (linesIn P).card = Q + 1 := by
        dsimp only [linesIn]
        rw [Finset.filter_congr_decidable, Submodule.card_le_and_finrank_eq, hP, qBinom_two_one_nat]
      rw [card_orderedTriples_rat, hcard]; push_cast; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hplanes : planesE.card = qBinom Q 3 1 := by
      dsimp only [planesE]
      rw [Finset.filter_congr_decidable, Submodule.card_finrank_eq, hV, qBinom_three_two_nat,
        qBinom_three_one_ring]
    rw [hplanes, qBinom_natCast_eq]; ring
  calc
    ((collinearTriples E V).card : ℚ)
        ≤ ((planesE.sigma fun P ↦ orderedTriples (linesIn P)).card : ℚ) := by exact_mod_cast hinj
    _ = qBinom (Q : ℚ) 3 1 * ((Q : ℚ) + 1) * (Q : ℚ) * ((Q : ℚ) - 1) := hsigma
    _ = _ := by rw [hQ, Nat.cast_pow]

private def smulLineMap (F E : Type*) [Field F] [Field E] [Algebra F E]
    {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (e : V) : E →ₗ[F] V where
  toFun c := c • e
  map_add' x y := add_smul x y e
  map_smul' a x := by rw [RingHom.id_apply, smul_assoc]

private lemma smulLineMap_injective {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    {e : V} (he : e ≠ 0) :
    Function.Injective (smulLineMap F E e) := by
  intro x y hxy
  have hsub : (x - y) • e = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he)

private lemma range_smulLineMap {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] (e : V) :
    LinearMap.range (smulLineMap F E e) = (E ∙ e).restrictScalars F := by
  ext v
  simp only [LinearMap.mem_range, smulLineMap, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.restrictScalars_mem, Submodule.mem_span_singleton]

private lemma map_comap_smulLineMap {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    {e : V} {W : Submodule F V} (hW : W ≤ (E ∙ e).restrictScalars F) :
    (W.comap (smulLineMap F E e)).map (smulLineMap F E e) = W := by
  rw [Submodule.map_comap_eq, range_smulLineMap, inf_eq_right.mpr hW]

private lemma finrank_comap_smulLineMap {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    {e : V} (he : e ≠ 0) {W : Submodule F V} (hW : W ≤ (E ∙ e).restrictScalars F) :
    Module.finrank F (W.comap (smulLineMap F E e)) = Module.finrank F W := by
  have h1 := (Submodule.equivMapOfInjective (smulLineMap F E e)
    (smulLineMap_injective he) (W.comap (smulLineMap F E e))).finrank_eq
  rw [map_comap_smulLineMap hW] at h1
  exact h1

private lemma exists_collinear_basis {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [Fintype V] {L₁ L₂ L₃ : Submodule E V} (ht : (L₁, L₂, L₃) ∈ collinearTriples E V) :
    ∃ e₁ e₂ : V, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₁ + e₂ ≠ 0 ∧
      L₁ = E ∙ e₁ ∧ L₂ = E ∙ e₂ ∧ L₃ = E ∙ (e₁ + e₂) := by
  have : FiniteDimensional E V := Module.Finite.of_finite
  simp only [collinearTriples, Finset.mem_filter, mem_orderedTriples] at ht
  obtain ⟨⟨hL₁, hL₂, hL₃, _hne12, hne13, hne23⟩, hle⟩ := ht
  have hd1 : Module.finrank E L₁ = 1 := (Finset.mem_filter.mp hL₁).2
  have hd2 : Module.finrank E L₂ = 1 := (Finset.mem_filter.mp hL₂).2
  have hd3 : Module.finrank E L₃ = 1 := (Finset.mem_filter.mp hL₃).2
  have hL₃ne : L₃ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hd3; omega
  obtain ⟨e₃, he₃L, he₃0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₃ne
  obtain ⟨e₁, he₁L, e₂, he₂L, hsum⟩ := Submodule.mem_sup.mp (hle he₃L)
  have heq3 : L₃ = E ∙ (e₁ + e₂) := by
    rw [hsum]
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₃L))
      (by rw [finrank_span_singleton he₃0, hd3])).symm
  have he₁0 : e₁ ≠ 0 := by
    intro h0; rw [h0, zero_add] at heq3
    exact hne23 (Submodule.eq_of_le_of_finrank_eq
      (heq3 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₂L))
      (hd3.trans hd2.symm)).symm
  have he₂0 : e₂ ≠ 0 := by
    intro h0; rw [h0, add_zero] at heq3
    exact hne13 (Submodule.eq_of_le_of_finrank_eq
      (heq3 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₁L))
      (hd3.trans hd1.symm)).symm
  have heq1 : L₁ = E ∙ e₁ := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₁L))
    (by rw [finrank_span_singleton he₁0, hd1])).symm
  have heq2 : L₂ = E ∙ e₂ := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₂L))
    (by rw [finrank_span_singleton he₂0, hd2])).symm
  exact ⟨e₁, e₂, he₁0, he₂0, hsum.symm ▸ he₃0, heq1, heq2, heq3⟩

private lemma comap_inf_eq_inf_three {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L₁ L₂ L₃ : Submodule E V} (ht : (L₁, L₂, L₃) ∈ collinearTriples E V) {e₁ e₂ : V}
    (h1 : L₁ = E ∙ e₁) (h2 : L₂ = E ∙ e₂)
    {W₁ W₂ W₃ : Submodule F V}
    (hW₁ : W₁ ∈ linePlanes F L₁) (hW₂ : W₂ ∈ linePlanes F L₂) :
    ((W₁ ⊔ W₂) ⊓ W₃).comap (smulLineMap F E (e₁ + e₂)) =
      W₁.comap (smulLineMap F E e₁) ⊓ W₂.comap (smulLineMap F E e₂) ⊓
        W₃.comap (smulLineMap F E (e₁ + e₂)) := by
  simp only [collinearTriples, Finset.mem_filter, mem_orderedTriples] at ht
  have hinfE : L₁ ⊓ L₂ = ⊥ := inf_eq_bot_of_ne_projLines ht.1.1 ht.1.2.1 ht.1.2.2.2.1
  simp only [linePlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hW₁ hW₂
  ext c
  simp only [Submodule.mem_comap, Submodule.mem_inf, smulLineMap, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨hsup, hc3⟩
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hsup
    have hdiff : w₁ - c • e₁ = c • e₂ - w₂ := by
      rw [smul_add] at hsum
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum]; abel)
    have hmem1 : w₁ - c • e₁ ∈ L₁ :=
      L₁.sub_mem (hW₁.1 hw₁) (h1 ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    have hmem2 : w₁ - c • e₁ ∈ L₂ := by
      rw [hdiff]; exact L₂.sub_mem (h2 ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) (hW₂.1 hw₂)
    have hzero : w₁ - c • e₁ = 0 := by
      have : w₁ - c • e₁ ∈ L₁ ⊓ L₂ := ⟨hmem1, hmem2⟩
      rwa [hinfE, Submodule.mem_bot] at this
    exact ⟨⟨(sub_eq_zero.mp hzero).symm ▸ hw₁, sub_eq_zero.mp (hdiff.symm.trans hzero) ▸ hw₂⟩, hc3⟩
  · rintro ⟨⟨hc1, hc2⟩, hc3⟩
    refine ⟨?_, hc3⟩
    rw [smul_add]
    exact Submodule.add_mem_sup hc1 hc2

private lemma collinear_fiber_d4_le {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L₁ L₂ L₃ : Submodule E V} (ht : (L₁, L₂, L₃) ∈ collinearTriples E V) :
    ((linePlanes F L₁ ×ˢ (linePlanes F L₂ ×ˢ linePlanes F L₃)).filter
      fun w : Submodule F V × Submodule F V × Submodule F V ↦
        Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 4).card ≤
      qBinom (Fintype.card F) (Module.finrank F E) 2 := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : FiniteDimensional F V := Module.Finite.of_finite
  obtain ⟨e₁, e₂, he₁, he₂, he₃, h1, h2, h3⟩ := exists_collinear_basis ht
  have ht' := ht
  simp only [collinearTriples, Finset.mem_filter, mem_orderedTriples] at ht'
  rw [← card_linePlanes ht'.1.2.2.1]
  refine Finset.card_le_card_of_injOn (fun w ↦ w.2.2) ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hw ⊢
    exact hw.1.2.2
  · intro w hw w' hw' heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hw hw'
    have hdet : ∀ u : Submodule F V × Submodule F V × Submodule F V,
        u.1 ∈ linePlanes F L₁ → u.2.1 ∈ linePlanes F L₂ → u.2.2 ∈ linePlanes F L₃ →
        Module.finrank F ↥(u.1 ⊔ u.2.1 ⊔ u.2.2) = 4 →
        u.1 = (u.2.2.comap (smulLineMap F E (e₁ + e₂))).map (smulLineMap F E e₁) ∧
          u.2.1 = (u.2.2.comap (smulLineMap F E (e₁ + e₂))).map (smulLineMap F E e₂) := by
      intro u hu1 hu2 hu3 hd4
      have hsup4 := finrank_sup_two_linePlanes ht'.1.1 ht'.1.2.1 ht'.1.2.2.2.1 hu1 hu2
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (u.1 ⊔ u.2.1) u.2.2
      have hu3dim : Module.finrank F u.2.2 = 2 := (mem_linePlanes.mp hu3).2
      have hu1dim : Module.finrank F u.1 = 2 := (mem_linePlanes.mp hu1).2
      have hu2dim : Module.finrank F u.2.1 = 2 := (mem_linePlanes.mp hu2).2
      have hinf2 : Module.finrank F ↥((u.1 ⊔ u.2.1) ⊓ u.2.2) = 2 := by omega
      have hle1 : u.1 ≤ (E ∙ e₁).restrictScalars F := h1 ▸ (mem_linePlanes.mp hu1).1
      have hle2 : u.2.1 ≤ (E ∙ e₂).restrictScalars F := h2 ▸ (mem_linePlanes.mp hu2).1
      have hle3 : u.2.2 ≤ (E ∙ (e₁ + e₂)).restrictScalars F := h3 ▸ (mem_linePlanes.mp hu3).1
      let A₁ := u.1.comap (smulLineMap F E e₁)
      let A₂ := u.2.1.comap (smulLineMap F E e₂)
      let A₃ := u.2.2.comap (smulLineMap F E (e₁ + e₂))
      have hAinf : Module.finrank F ↥(A₁ ⊓ A₂ ⊓ A₃) = 2 := by
        dsimp only [A₁, A₂, A₃]
        rw [← comap_inf_eq_inf_three ht h1 h2 hu1 hu2,
          finrank_comap_smulLineMap he₃ (inf_le_right.trans hle3), hinf2]
      have hA1 : Module.finrank F A₁ = 2 := (finrank_comap_smulLineMap he₁ hle1).trans hu1dim
      have hA2 : Module.finrank F A₂ = 2 := (finrank_comap_smulLineMap he₂ hle2).trans hu2dim
      have hA3 : Module.finrank F A₃ = 2 := (finrank_comap_smulLineMap he₃ hle3).trans hu3dim
      have hEq1 : A₁ ⊓ A₂ ⊓ A₃ = A₁ :=
        Submodule.eq_of_le_of_finrank_eq (inf_le_left.trans inf_le_left) (hAinf.trans hA1.symm)
      have hEq2 : A₁ ⊓ A₂ ⊓ A₃ = A₂ :=
        Submodule.eq_of_le_of_finrank_eq (inf_le_left.trans inf_le_right) (hAinf.trans hA2.symm)
      have hEq3 : A₁ ⊓ A₂ ⊓ A₃ = A₃ :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (hAinf.trans hA3.symm)
      refine ⟨?_, ?_⟩
      · rw [← map_comap_smulLineMap hle1]
        change A₁.map (smulLineMap F E e₁) = A₃.map (smulLineMap F E e₁)
        rw [← hEq1, hEq3]
      · rw [← map_comap_smulLineMap hle2]
        change A₂.map (smulLineMap F E e₂) = A₃.map (smulLineMap F E e₂)
        rw [← hEq2, hEq3]
    obtain ⟨hw1, hw2⟩ := hdet w hw.1.1 hw.1.2.1 hw.1.2.2 hw.2
    obtain ⟨hw1', hw2'⟩ := hdet w' hw'.1.1 hw'.1.2.1 hw'.1.2.2 hw'.2
    have heqw3 : w.2.2 = w'.2.2 := heq
    ext1
    · rw [hw1, hw1', heqw3]
    · ext1
      · rw [hw2, hw2', heqw3]
      · exact heqw3

private lemma collinear_fiber_d5_le {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    {L₁ L₂ L₃ : Submodule E V} (ht : (L₁, L₂, L₃) ∈ collinearTriples E V) :
    ((linePlanes F L₁ ×ˢ (linePlanes F L₂ ×ˢ linePlanes F L₃)).filter
      fun w : Submodule F V × Submodule F V × Submodule F V ↦
        Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 5).card ≤
      qBinom (Fintype.card F) (Module.finrank F E) 1 *
        qBinom (Fintype.card F) (Module.finrank F E - 1) 1 ^ 3 := by
  cases nonempty_fintype E
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : FiniteDimensional F V := Module.Finite.of_finite
  obtain ⟨e₁, e₂, he₁, he₂, he₃, h1, h2, h3⟩ := exists_collinear_basis ht
  have ht' := ht
  simp only [collinearTriples, Finset.mem_filter, mem_orderedTriples] at ht'
  let linesE : Finset (Submodule F E) :=
    Finset.univ.filter fun M : Submodule F E ↦ Module.finrank F M = 1
  let planesOver (M : Submodule F E) : Finset (Submodule F E) :=
    Finset.univ.filter fun A : Submodule F E ↦ M ≤ A ∧ Module.finrank F A = 2
  have hinj :
      ((linePlanes F L₁ ×ˢ (linePlanes F L₂ ×ˢ linePlanes F L₃)).filter
        fun w : Submodule F V × Submodule F V × Submodule F V ↦
          Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 5).card ≤
        (linesE.sigma fun M ↦ planesOver M ×ˢ (planesOver M ×ˢ planesOver M)).card := by
    let Φ : Submodule F V × Submodule F V × Submodule F V →
        Σ _ : Submodule F E, Submodule F E × Submodule F E × Submodule F E :=
      fun w ↦
        let A₁ := w.1.comap (smulLineMap F E e₁)
        let A₂ := w.2.1.comap (smulLineMap F E e₂)
        let A₃ := w.2.2.comap (smulLineMap F E (e₁ + e₂))
        ⟨A₁ ⊓ A₂ ⊓ A₃, (A₁, A₂, A₃)⟩
    refine Finset.card_le_card_of_injOn Φ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hw
      have hsup4 := finrank_sup_two_linePlanes ht'.1.1 ht'.1.2.1 ht'.1.2.2.2.1 hw.1.1 hw.1.2.1
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (w.1 ⊔ w.2.1) w.2.2
      have hw1dim : Module.finrank F w.1 = 2 := (mem_linePlanes.mp hw.1.1).2
      have hw2dim : Module.finrank F w.2.1 = 2 := (mem_linePlanes.mp hw.1.2.1).2
      have hw3dim : Module.finrank F w.2.2 = 2 := (mem_linePlanes.mp hw.1.2.2).2
      have : Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 5 := hw.2
      have hinf1 : Module.finrank F ↥((w.1 ⊔ w.2.1) ⊓ w.2.2) = 1 := by omega
      have hle1 : w.1 ≤ (E ∙ e₁).restrictScalars F := h1 ▸ (mem_linePlanes.mp hw.1.1).1
      have hle2 : w.2.1 ≤ (E ∙ e₂).restrictScalars F := h2 ▸ (mem_linePlanes.mp hw.1.2.1).1
      have hle3 : w.2.2 ≤ (E ∙ (e₁ + e₂)).restrictScalars F :=
        h3 ▸ (mem_linePlanes.mp hw.1.2.2).1
      simp only [Finset.mem_coe, Finset.mem_sigma, linesE, planesOver, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and, Φ]
      refine ⟨?_, ⟨inf_le_left.trans inf_le_left,
        (finrank_comap_smulLineMap he₁ hle1).trans hw1dim⟩,
        ⟨inf_le_left.trans inf_le_right, (finrank_comap_smulLineMap he₂ hle2).trans hw2dim⟩,
        ⟨inf_le_right, (finrank_comap_smulLineMap he₃ hle3).trans hw3dim⟩⟩
      rw [← comap_inf_eq_inf_three ht h1 h2 hw.1.1 hw.1.2.1,
        finrank_comap_smulLineMap he₃ (inf_le_right.trans hle3), hinf1]
    · intro w hw w' hw' heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hw hw'
      have hsnd := congrArg Sigma.snd heq
      simp only [Φ, Prod.mk.injEq] at hsnd
      have hle1 : w.1 ≤ (E ∙ e₁).restrictScalars F := h1 ▸ (mem_linePlanes.mp hw.1.1).1
      have hle2 : w.2.1 ≤ (E ∙ e₂).restrictScalars F := h2 ▸ (mem_linePlanes.mp hw.1.2.1).1
      have hle3 : w.2.2 ≤ (E ∙ (e₁ + e₂)).restrictScalars F :=
        h3 ▸ (mem_linePlanes.mp hw.1.2.2).1
      have hle1' : w'.1 ≤ (E ∙ e₁).restrictScalars F := h1 ▸ (mem_linePlanes.mp hw'.1.1).1
      have hle2' : w'.2.1 ≤ (E ∙ e₂).restrictScalars F := h2 ▸ (mem_linePlanes.mp hw'.1.2.1).1
      have hle3' : w'.2.2 ≤ (E ∙ (e₁ + e₂)).restrictScalars F :=
        h3 ▸ (mem_linePlanes.mp hw'.1.2.2).1
      ext1
      · rw [← map_comap_smulLineMap hle1, ← map_comap_smulLineMap hle1', hsnd.1]
      · ext1
        · rw [← map_comap_smulLineMap hle2, ← map_comap_smulLineMap hle2', hsnd.2.1]
        · rw [← map_comap_smulLineMap hle3, ← map_comap_smulLineMap hle3', hsnd.2.2]
  refine hinj.trans (le_of_eq ?_)
  rw [Finset.card_sigma]
  have hinner : ∀ M ∈ linesE,
      (planesOver M ×ˢ (planesOver M ×ˢ planesOver M)).card =
        qBinom (Fintype.card F) (Module.finrank F E - 1) 1 ^ 3 := by
    intro M hM
    simp only [linesE, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hcard : (planesOver M).card = qBinom (Fintype.card F) (Module.finrank F E - 1) 1 := by
      have hfilt : planesOver M =
          Finset.univ.filter fun A : Submodule F E ↦
            M ≤ A ∧ A ≤ ⊤ ∧ Module.finrank F A = Module.finrank F M + 1 := by
        ext A; simp [planesOver, hM]
      rw [hfilt, Finset.filter_congr_decidable,
        Submodule.card_le_and_le_and_finrank_eq (u := M) (a := ⊤) le_top 1, finrank_top, hM]
    simp only [Finset.card_product, hcard]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  dsimp only [linesE]
  rw [Finset.filter_congr_decidable, Submodule.card_finrank_eq]

private lemma sum_triples_term_le {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (hV : Module.finrank E V = 3) (hm : 5 ≤ Module.finrank F E)
    {t : Submodule E V × Submodule E V × Submodule E V}
    (ht : t ∈ orderedTriples (projLines E V)) :
    ∑ w ∈ linePlanes F t.1 ×ˢ (linePlanes F t.2.1 ×ˢ linePlanes F t.2.2),
        containsCount (Module.finrank F E + 2) (w.1 ⊔ w.2.1 ⊔ w.2.2) ≤
      ((grassmannian F V (Module.finrank F E + 2)).card : ℚ) *
        ((((qBinom (Fintype.card F) (Module.finrank F E) 2 : ℕ) : ℚ) ^ 3) *
            containmentProb (Fintype.card F) (Module.finrank F E) 6 +
          (if t ∈ collinearTriples E V then
            ((qBinom (Fintype.card F) (Module.finrank F E) 2 : ℕ) : ℚ) *
                containmentProb (Fintype.card F) (Module.finrank F E) 4 +
              ((qBinom (Fintype.card F) (Module.finrank F E) 1 *
                qBinom (Fintype.card F) (Module.finrank F E - 1) 1 ^ 3 : ℕ) : ℚ) *
                containmentProb (Fintype.card F) (Module.finrank F E) 5
          else 0)) := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  have : FiniteDimensional E V := Module.Finite.of_finite
  set m := Module.finrank F E
  set q := Fintype.card F
  rw [mem_orderedTriples] at ht
  set S := linePlanes F t.1 ×ˢ (linePlanes F t.2.1 ×ˢ linePlanes F t.2.2)
  have hsplit : ∀ w ∈ S,
      containsCount (m + 2) (w.1 ⊔ w.2.1 ⊔ w.2.2) ≤
        ((grassmannian F V (m + 2)).card : ℚ) *
          (containmentProb q m 6 +
            (if Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 4 then containmentProb q m 4 else 0) +
            (if Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) =
              5 then containmentProb q m 5 else 0)) := by
    intro w hw
    simp only [S, Finset.mem_product] at hw
    have hsup4 := finrank_sup_two_linePlanes ht.1 ht.2.1 ht.2.2.2.1 hw.1 hw.2.1
    have hw3dim : Module.finrank F w.2.2 = 2 := (mem_linePlanes.mp hw.2.2).2
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (w.1 ⊔ w.2.1) w.2.2
    have hinf_le : Module.finrank F ↥((w.1 ⊔ w.2.1) ⊓ w.2.2) ≤ 2 :=
      hw3dim ▸ Submodule.finrank_mono inf_le_right
    have hcases : Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 4 ∨
        Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 5 ∨
        Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 6 := by omega
    have hGnn : (0 : ℚ) ≤ ((grassmannian F V (m + 2)).card : ℚ) := by positivity
    have hc6 : (0 : ℚ) ≤ containmentProb q m 6 := by rw [containmentProb_eq_natCast]; positivity
    rcases hcases with hd4 | hd5 | hd6
    · rw [containsCount_eq (E := E) hV hm hd4 (by omega), hd4]
      simp only [↓reduceIte, show (4 : ℕ) ≠ 5 by decide, add_zero]
      exact mul_le_mul_of_nonneg_left (by linarith) hGnn
    · rw [containsCount_eq (E := E) hV hm hd5 (by omega), hd5]
      simp only [show (5 : ℕ) ≠ 4 by decide, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (by linarith) hGnn
    · rw [containsCount_eq (E := E) hV hm hd6 (by omega), hd6]
      simp only [show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte, add_zero]
      exact le_rfl
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hScard : (S.card : ℚ) = ((qBinom q m 2 : ℕ) : ℚ) ^ 3 := by
    simp only [S, Finset.card_product, card_linePlanes ht.1, card_linePlanes ht.2.1,
      card_linePlanes ht.2.2.1]
    push_cast; ring
  have h4eq :
      ∑ w ∈ S, (if Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 4 then containmentProb q m 4 else 0) =
        ((S.filter fun w : Submodule F V × Submodule F V × Submodule F V ↦
            Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 4).card : ℚ) * containmentProb q m 4 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h5eq :
      ∑ w ∈ S, (if Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 5 then containmentProb q m 5 else 0) =
        ((S.filter fun w : Submodule F V × Submodule F V × Submodule F V ↦
            Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 5).card : ℚ) * containmentProb q m 5 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hScard, h4eq, h5eq]
  have hc4 : (0 : ℚ) ≤ containmentProb q m 4 := by rw [containmentProb_eq_natCast]; positivity
  have hc5 : (0 : ℚ) ≤ containmentProb q m 5 := by rw [containmentProb_eq_natCast]; positivity
  by_cases hcol : t ∈ collinearTriples E V
  · simp only [hcol, ↓reduceIte]
    have h4le : ((S.filter fun w : Submodule F V × Submodule F V × Submodule F V ↦
          Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 4).card : ℚ) ≤
        ((qBinom q m 2 : ℕ) : ℚ) := by
      exact_mod_cast collinear_fiber_d4_le hcol
    have h5le : ((S.filter fun w : Submodule F V × Submodule F V × Submodule F V ↦
          Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 5).card : ℚ) ≤
        ((qBinom q m 1 * qBinom q (m - 1) 1 ^ 3 : ℕ) : ℚ) := by
      exact_mod_cast collinear_fiber_d5_le hcol
    have hm4 := mul_le_mul_of_nonneg_right h4le hc4
    have hm5 := mul_le_mul_of_nonneg_right h5le hc5
    linarith
  · simp only [hcol, ↓reduceIte, add_zero]
    have hno_lt6 : ∀ w ∈ S, Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 6 := by
      intro w hw
      simp only [S, Finset.mem_product] at hw
      have hsup4 := finrank_sup_two_linePlanes ht.1 ht.2.1 ht.2.2.2.1 hw.1 hw.2.1
      have hw3dim : Module.finrank F w.2.2 = 2 := (mem_linePlanes.mp hw.2.2).2
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (w.1 ⊔ w.2.1) w.2.2
      have hinf0 : (w.1 ⊔ w.2.1) ⊓ w.2.2 = ⊥ := by
        by_contra hne
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hle1 : w.1 ≤ t.1.restrictScalars F := (mem_linePlanes.mp hw.1).1
        have hle2 : w.2.1 ≤ t.2.1.restrictScalars F := (mem_linePlanes.mp hw.2.1).1
        obtain ⟨v₁, hv₁, v₂, hv₂, hsumv⟩ := Submodule.mem_sup.mp hv.1
        have hv12 : v ∈ t.1 ⊔ t.2.1 := hsumv ▸ Submodule.add_mem_sup (hle1 hv₁) (hle2 hv₂)
        have hv3 : v ∈ t.2.2 := (mem_linePlanes.mp hw.2.2).1 hv.2
        have hd3 : Module.finrank E t.2.2 = 1 := (Finset.mem_filter.mp ht.2.2.1).2
        have hspan : E ∙ v = t.2.2 := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv3))
          (by rw [finrank_span_singleton hv0, hd3])
        exact hcol (Finset.mem_filter.mpr ⟨mem_orderedTriples.mpr ht,
          hspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv12)⟩)
      rw [hinf0, finrank_bot, add_zero, hsup4, hw3dim] at hgrass
      exact hgrass
    have h4zero : (S.filter fun w : Submodule F V × Submodule F V × Submodule F V ↦
        Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 4).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; rw [hno_lt6 w hw]; decide
    have h5zero : (S.filter fun w : Submodule F V × Submodule F V × Submodule F V ↦
        Module.finrank F ↥(w.1 ⊔ w.2.1 ⊔ w.2.2) = 5).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; rw [hno_lt6 w hw]; decide
    rw [h4zero, h5zero]; simp

private lemma sum_triples_le {F E V : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Fintype V]
    (hV : Module.finrank E V = 3) (hm : 5 ≤ Module.finrank F E) :
    ∑ U ∈ grassmannian F V (Module.finrank F E + 2),
        ((badLineSet E U).card : ℚ) * (((badLineSet E U).card : ℚ) - 1) *
          (((badLineSet E U).card : ℚ) - 2) / 6 ≤
      ((grassmannian F V (Module.finrank F E + 2)).card : ℚ) *
        (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
            (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 - 1) *
            (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 - 2) / 6 *
            qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 ^ 3 *
            containmentProb (Fintype.card F) (Module.finrank F E) 6 +
          (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
              ((Fintype.card F : ℚ) ^ Module.finrank F E + 1) *
              (Fintype.card F : ℚ) ^ Module.finrank F E *
              ((Fintype.card F : ℚ) ^ Module.finrank F E - 1) / 6) *
            qBinom (Fintype.card F : ℚ) (Module.finrank F E) 2 *
            containmentProb (Fintype.card F) (Module.finrank F E) 4 +
          (qBinom ((Fintype.card F : ℚ) ^ Module.finrank F E) 3 1 *
              ((Fintype.card F : ℚ) ^ Module.finrank F E + 1) *
              (Fintype.card F : ℚ) ^ Module.finrank F E *
              ((Fintype.card F : ℚ) ^ Module.finrank F E - 1) / 6) *
            qBinom (Fintype.card F : ℚ) (Module.finrank F E) 1 *
            qBinom (Fintype.card F : ℚ) (Module.finrank F E - 1) 1 ^ 3 *
            containmentProb (Fintype.card F) (Module.finrank F E) 5) := by
  classical
  set m := Module.finrank F E
  set q := Fintype.card F
  have hpt : ∀ U ∈ grassmannian F V (m + 2),
      ((badLineSet E U).card : ℚ) * (((badLineSet E U).card : ℚ) - 1) *
          (((badLineSet E U).card : ℚ) - 2) / 6 ≤
        (1 / 6 : ℚ) * ∑ t ∈ orderedTriples (projLines E V),
          (badPlaneCount U t.1 : ℚ) * (badPlaneCount U t.2.1 : ℚ) *
            (badPlaneCount U t.2.2 : ℚ) := by
    intro U _
    rw [← card_orderedTriples_rat, div_eq_mul_inv, mul_comm _ (6 : ℚ)⁻¹, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hfilt :
        ((orderedTriples (badLineSet E U)).card : ℚ) =
          ∑ t ∈ orderedTriples (projLines E V),
            (if 1 ≤ badPlaneCount U t.1 ∧ 1 ≤ badPlaneCount U t.2.1 ∧
                1 ≤ badPlaneCount U t.2.2 then (1 : ℚ) else 0) := by
      rw [Finset.sum_boole]; congr 2; ext t
      simp only [mem_orderedTriples, Finset.mem_filter, badLineSet]; tauto
    rw [hfilt]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs with h
    · have h1 : (1 : ℚ) ≤ badPlaneCount U t.1 := by exact_mod_cast h.1
      have h2 : (1 : ℚ) ≤ badPlaneCount U t.2.1 := by exact_mod_cast h.2.1
      have h3 : (1 : ℚ) ≤ badPlaneCount U t.2.2 := by exact_mod_cast h.2.2
      have h12 : (1 : ℚ) ≤ (badPlaneCount U t.1 : ℚ) * (badPlaneCount U t.2.1 : ℚ) := by nlinarith
      nlinarith
    · positivity
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hswap :
      ∑ U ∈ grassmannian F V (m + 2),
          ∑ t ∈ orderedTriples (projLines E V),
            (badPlaneCount U t.1 : ℚ) * (badPlaneCount U t.2.1 : ℚ) *
              (badPlaneCount U t.2.2 : ℚ) =
        ∑ t ∈ orderedTriples (projLines E V),
          ∑ w ∈ linePlanes F t.1 ×ˢ (linePlanes F t.2.1 ×ˢ linePlanes F t.2.2),
            containsCount (m + 2) (w.1 ⊔ w.2.1 ⊔ w.2.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hprod : ∀ U : Submodule F V,
        (badPlaneCount U t.1 : ℚ) * (badPlaneCount U t.2.1 : ℚ) *
            (badPlaneCount U t.2.2 : ℚ) =
          ∑ w ∈ linePlanes F t.1 ×ˢ (linePlanes F t.2.1 ×ˢ linePlanes F t.2.2),
            (if w.1 ⊔ w.2.1 ⊔ w.2.2 ≤ U then (1 : ℚ) else 0) := by
      intro U
      simp_rw [Finset.sum_product]
      rw [badPlaneCount, badPlaneCount, badPlaneCount, ← Finset.sum_boole, ← Finset.sum_boole,
        ← Finset.sum_boole, mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun W₁ _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₂ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₃ _ ↦ ?_
      by_cases h1 : W₁ ≤ U <;> by_cases h2 : W₂ ≤ U <;> by_cases h3 : W₃ ≤ U <;>
        simp [h1, h2, h3, sup_le_iff]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ (containsCount_eq_sum (m + 2) (w.1 ⊔ w.2.1 ⊔ w.2.2)).symm
  rw [hswap]
  have hterm_le : ∀ t ∈ orderedTriples (projLines E V),
      ∑ w ∈ linePlanes F t.1 ×ˢ (linePlanes F t.2.1 ×ˢ linePlanes F t.2.2),
          containsCount (m + 2) (w.1 ⊔ w.2.1 ⊔ w.2.2) ≤
        ((grassmannian F V (m + 2)).card : ℚ) *
          ((((qBinom q m 2 : ℕ) : ℚ) ^ 3) * containmentProb q m 6 +
            (if t ∈ collinearTriples E V then
              ((qBinom q m 2 : ℕ) : ℚ) * containmentProb q m 4 +
                ((qBinom q m 1 * qBinom q (m - 1) 1 ^ 3 : ℕ) : ℚ) * containmentProb q m 5
            else 0)) :=
    fun t ht ↦ sum_triples_term_le hV hm ht
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt_col :
      (orderedTriples (projLines E V)).filter (fun t ↦ t ∈ collinearTriples E V) =
        collinearTriples E V := by
    ext t; simp only [Finset.mem_filter, collinearTriples]; tauto
  rw [hfilt_col, card_orderedTriples_rat, card_projLines (F := F) hV]
  have hcol_le := card_collinearTriples_le (F := F) (E := E) (V := V) hV
  have hc4 : (0 : ℚ) ≤ containmentProb q m 4 := by rw [containmentProb_eq_natCast]; positivity
  have hc5 : (0 : ℚ) ≤ containmentProb q m 5 := by rw [containmentProb_eq_natCast]; positivity
  have hcol_coeff_nn : (0 : ℚ) ≤
      ((qBinom q m 2 : ℕ) : ℚ) * containmentProb q m 4 +
        ((qBinom q m 1 * qBinom q (m - 1) 1 ^ 3 : ℕ) : ℚ) * containmentProb q m 5 := by positivity
  have hGnn : (0 : ℚ) ≤ ((grassmannian F V (m + 2)).card : ℚ) := by positivity
  refine le_trans (?_ : _ ≤ (1 / 6 : ℚ) * (((grassmannian F V (m + 2)).card : ℚ) *
      ((((qBinom (q ^ m) 3 1 : ℕ) : ℚ) * (((qBinom (q ^ m) 3 1 : ℕ) : ℚ) - 1) *
          (((qBinom (q ^ m) 3 1 : ℕ) : ℚ) - 2)) *
          (((qBinom q m 2 : ℕ) : ℚ) ^ 3 * containmentProb q m 6) +
        (qBinom ((q : ℚ) ^ m) 3 1 * ((q : ℚ) ^ m + 1) * (q : ℚ) ^ m * ((q : ℚ) ^ m - 1)) *
          (((qBinom q m 2 : ℕ) : ℚ) * containmentProb q m 4 +
            ((qBinom q m 1 * qBinom q (m - 1) 1 ^ 3 : ℕ) : ℚ) * containmentProb q m 5))))
    (le_of_eq (by simp only [Nat.cast_mul, Nat.cast_pow, qBinom_natCast_eq]; ring))
  gcongr

end GrassmannianBonferroni

/-! ### 5. Main Existence Theorems -/

/-- **Three-term Bonferroni existence of scattered planes ($q \ge 4$, $m \ge 5$)**:
for any finite field extension $E / F$ with $|F| \ge 4$ and $[E : F] \ge 5$, and any
$3$-dimensional $E$-vector space $V$, there exists a scattered $F$-subspace $U \le V$ over $E$ of
$F$-dimension $[E : F] + 2$. -/
theorem exists_isScatteredLinearSet_finrank_add_two_of_four_le_card
    {F E V : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (hq : 4 ≤ Nat.card F) (hm : 5 ≤ Module.finrank F E) (hV : Module.finrank E V = 3) :
    ∃ U : Submodule F V,
      _root_.Projectivization.IsScatteredLinearSet E U ∧
        Module.finrank F U = Module.finrank F E + 2 := by
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  have : FiniteDimensional E V := Module.finite_of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite E
  cases nonempty_fintype F
  cases nonempty_fintype E
  cases nonempty_fintype V
  classical
  have hq' : 4 ≤ Fintype.card F := by rwa [← Nat.card_eq_fintype_card]
  set m := Module.finrank F E
  have hbonf :
      ∑ U ∈ grassmannian F V (m + 2),
          ((1 : ℚ) - ((badLineSet E U).card : ℚ) +
            ((badLineSet E U).card : ℚ) * (((badLineSet E U).card : ℚ) - 1) / 2 -
            ((badLineSet E U).card : ℚ) * (((badLineSet E U).card : ℚ) - 1) *
              (((badLineSet E U).card : ℚ) - 2) / 6) ≤
        ∑ U ∈ grassmannian F V (m + 2),
          (if (badLineSet E U).card = 0 then (1 : ℚ) else 0) :=
    Finset.sum_le_sum fun U _ ↦ bonferroni_three_term (badLineSet E U).card
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hbonf
  have hS1 := sum_S1_le (F := F) (E := E) (V := V) hV hm
  have hS2 := sum_pairs_ge (F := F) (E := E) (V := V) hV hm
  have hS3 := sum_triples_le (F := F) (E := E) (V := V) hV hm
  have hGpos := card_grassmannian_pos (F := F) (E := E) (V := V) hV hm
  have hmargin := bonferroni_margin_pos hq' hm
  have hpos_sum : (0 : ℚ) <
      ∑ U ∈ grassmannian F V (m + 2), (if (badLineSet E U).card = 0 then (1 : ℚ) else 0) := by
    have hprod : (0 : ℚ) < ((grassmannian F V (m + 2)).card : ℚ) * _ := mul_pos hGpos hmargin
    linarith
  obtain ⟨U, hUmem, hUval⟩ : ∃ U ∈ grassmannian F V (m + 2),
      (if (badLineSet E U).card = 0 then (1 : ℚ) else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero :
        ∑ U ∈ grassmannian F V (m + 2),
          (if (badLineSet E U).card = 0 then (1 : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero hall
    linarith
  have hU0 : (badLineSet E U).card = 0 := by
    by_contra hne
    simp [hne] at hUval
  simp only [grassmannian, Finset.mem_filter, Finset.mem_univ, true_and] at hUmem
  exact ⟨U, (badLineSet_empty_iff_isScattered U).mp hU0, hUmem⟩

private lemma span_eq_top_of_isScatteredLinearSet_finrank_add_two
    {F E V : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [FiniteDimensional E V] (hm : 2 ≤ Module.finrank F E) (hV : Module.finrank E V = 3)
    {U : Submodule F V} (hU : _root_.Projectivization.IsScatteredLinearSet E U)
    (hdim : Module.finrank F U = Module.finrank F E + 2) :
    Submodule.span E (U : Set V) = ⊤ := by
  have : FiniteDimensional F V := Module.Finite.trans E V
  set S : Submodule E V := Submodule.span E (U : Set V)
  by_contra hne
  have hSlt : Module.finrank E S < 3 := by
    have hle : Module.finrank E S ≤ 3 := hV ▸ Submodule.finrank_le S
    have hneq : Module.finrank E S ≠ 3 := fun h3 ↦
      hne (Submodule.eq_top_of_finrank_eq (h3.trans hV.symm))
    omega
  have hUS : U ≤ S.restrictScalars F := fun v hv ↦ Submodule.subset_span hv
  let U' : Submodule F S := U.comap (S.restrictScalars F).subtype
  have hU'dim : Module.finrank F U' = Module.finrank F E + 2 := by
    rw [← hdim]
    exact (Submodule.comapSubtypeEquivOfLe hUS).finrank_eq
  have hU'scat : _root_.Projectivization.IsScatteredLinearSet E U' := by
    intro P
    refine _root_.Projectivization.ind (fun v hv ↦ ?_) P
    rw [_root_.Projectivization.linearSetWeight_mk]
    have hvV : (v : V) ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
    have hleV := hU (_root_.Projectivization.mk E (v : V) hvV)
    rw [_root_.Projectivization.linearSetWeight_mk] at hleV
    let ι : ↥(((E ∙ v).restrictScalars F) ⊓ U') →ₗ[F]
        ↥(((E ∙ (v : V)).restrictScalars F) ⊓ U) :=
      { toFun := fun x ↦ ⟨x.val.val, by
          rcases x.property with ⟨hc, hxU⟩
          obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hc
          refine ⟨Submodule.mem_span_singleton.mpr ⟨c, ?_⟩, hxU⟩
          simpa using congrArg Subtype.val hc'⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective ι := fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun z ↦ (z.val : V)) hab))
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hleV
  have hbl := hU'scat.two_mul_finrank_le hm
  rw [hU'dim] at hbl
  have : 2 * (Module.finrank F E + 2) ≤ Module.finrank F E * 2 :=
    hbl.trans (Nat.mul_le_mul_left _ (by omega : Module.finrank E S ≤ 2))
  omega

/-- **Existence of $1$-scattered $(m + 2)$-dimensional subspaces of $E^3$ ($q \ge 4$, $m \ge 5$)**:
for any finite field extension $E / F$ with $|F| \ge 4$ and $[E : F] \ge 5$, there exists a
$1$-scattered $F$-subspace $U \le E^3$ of $F$-dimension $[E : F] + 2$. -/
theorem exists_isHScattered_one_finrank_add_two_of_four_le_card
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (hq : 4 ≤ Nat.card F) (hm : 5 ≤ Module.finrank F E) :
    ∃ U : Submodule F (Fin 3 → E),
      _root_.Projectivization.IsHScattered E 1 U ∧
        Module.finrank F U = Module.finrank F E + 2 := by
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  have : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨U, hU, hdim⟩ := exists_isScatteredLinearSet_finrank_add_two_of_four_le_card
    (F := F) (E := E) (V := Fin 3 → E) hq hm (Module.finrank_fin_fun E)
  have : Module.Finite F U := Module.Finite.of_finite
  refine ⟨U, _root_.Projectivization.isHScattered_one_iff_isScatteredLinearSet.mpr ⟨?_, hU⟩, hdim⟩
  exact span_eq_top_of_isScatteredLinearSet_finrank_add_two (by omega)
    (Module.finrank_fin_fun E) hU hdim

/-! ### 6. Non-Vacuity Witness -/

example :
    ∃ (_ : Fact (Nat.Prime 5)),
      ∃ U : Submodule (ZMod 5) (Fin 3 → GaloisField 5 5),
        _root_.Projectivization.IsHScattered (GaloisField 5 5) 1 U ∧
          Module.finrank (ZMod 5) U = 7 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hq : 4 ≤ Nat.card (ZMod 5) := by rw [Nat.card_zmod]; decide
  have hm : Module.finrank (ZMod 5) (GaloisField 5 5) = 5 := by
    have hcard : Nat.card (GaloisField 5 5) = 5 ^ 5 := GaloisField.card 5 5 (by decide)
    have hpow : Nat.card (GaloisField 5 5) =
        Nat.card (ZMod 5) ^ Module.finrank (ZMod 5) (GaloisField 5 5) :=
      Module.natCard_eq_pow_finrank (K := ZMod 5) (V := GaloisField 5 5)
    rw [hcard, Nat.card_zmod] at hpow
    exact (Nat.pow_right_injective (by decide : 2 ≤ 5) hpow).symm
  obtain ⟨U, hU, hdim⟩ := exists_isHScattered_one_finrank_add_two_of_four_le_card
    (ZMod 5) (GaloisField 5 5) hq (by omega)
  exact ⟨this, U, hU, by omega⟩

end PaperLib.Projectivization
