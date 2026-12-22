module
public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.Order.Partition.Finpartition
import TauCeti.Probability.Distributions.Gaussian.Moments
/-!
# Ring-Valued Set Cumulants, Indecomposable Partitions, and the Leonov–Shiryaev Identity

Combinatorial set cumulants over commutative rings (`cumulantMobiusWeight`, `ringSetCumulant`),
complex joint cumulants (`complexJointMomentSetFun`, `complexJointCumulant`), indecomposable
partitions (`IsIndecomposablePartition`, `partitionRowGraph`, `finpartitionJoin`), and the
Leonov–Shiryaev (1959) / Brillinger (2001) product-cumulant identity
(`ringSetCumulant_rowAgg_eq_sum_indecomposable`, `complexJointCumulant_prod_eq_sum_indecomposable`,
`jointCumulant_prod_eq_sum_indecomposable`), proved under standard Lean axioms.

## References

* Dhrubajyoti Ghosh, Tucker McElroy, Soumendra Lahiri, *Polyspectral Mean Estimation of General
  Nonlinear Processes*, arXiv:2410.15187 (2024) (source licensed under CC BY 4.0).
-/
public section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat Topology ComplexConjugate
namespace ProbabilityTheory
section RingSetCumulant
/-- Integer cumulant Möbius weight `w(0) = 1` and `w(m) = (-1)^(m - 1) * (m - 1)!` for `m ≥ 1`. -/
def cumulantMobiusWeight (m : ℕ) : ℤ := if m = 0 then 1 else (-1 : ℤ) ^ (m - 1) * ((m - 1).factorial
  : ℤ)

theorem cumulantMobiusWeight_def (m : ℕ) : cumulantMobiusWeight m =
    if m = 0 then 1 else (-1 : ℤ) ^ (m - 1) * ((m - 1).factorial : ℤ) := by rfl

@[simp, grind =] theorem cumulantMobiusWeight_zero : cumulantMobiusWeight 0 = 1 := by rfl

@[simp, grind =] theorem cumulantMobiusWeight_one : cumulantMobiusWeight 1 = 1 := by decide

@[simp, grind =] theorem cumulantMobiusWeight_two : cumulantMobiusWeight 2 = -1 := by decide

@[simp, grind =] theorem cumulantMobiusWeight_three : cumulantMobiusWeight 3 = 2 := by decide

theorem cumulantMobiusWeight_of_pos {m : ℕ} (hm : 0 < m) : cumulantMobiusWeight m = (-1 : ℤ) ^ (m -
  1) * ((m - 1).factorial : ℤ) := by rw [cumulantMobiusWeight_def, ite_eq_right hm.ne']

theorem cumulantMobiusWeight_eq (m : ℕ) : cumulantMobiusWeight m = (-1 : ℤ) ^ (m - 1) * ((m -
  1).factorial : ℤ) := by
  rcases eq_or_ne m 0 with rfl | hm
  exacts [by simp, cumulantMobiusWeight_of_pos (Nat.pos_of_ne_zero hm)]
variable {α β R R' : Type*} [DecidableEq α] [DecidableEq β] [CommRing R] [CommRing R']
/-- Combinatorial set cumulant of `ψ : Finset α → R` on `S : Finset α` valued in `R`. -/
def ringSetCumulant (S : Finset α) (ψ : Finset α → R) : R := ∑ P : Finpartition S,
  (cumulantMobiusWeight P.parts.card : R) * ∏ B ∈ P.parts, ψ B

theorem ringSetCumulant_def (S : Finset α) (ψ : Finset α → R) : ringSetCumulant S ψ =
    ∑ P : Finpartition S, (cumulantMobiusWeight P.parts.card : R) * ∏ B ∈ P.parts, ψ B := by rfl

private lemma fp_heq {S T : Finset α} {P : Finpartition S} {Q : Finpartition T} (hST : S = T)
    (hp : P.parts = Q.parts) : HEq P Q := by subst hST; exact heq_of_eq (Finpartition.ext hp)

private lemma fp_emp (P : Finpartition (∅ : Finset α)) : P = ⊥ := Finpartition.ext
  ((Finpartition.parts_eq_empty_iff.mpr rfl).trans (Finpartition.parts_eq_empty_iff.mpr rfl).symm)

private lemma fp_sing (a : α) (P : Finpartition ({a} : Finset α)) : P = ⊤ :=
  (Finpartition.card_parts_eq_one_iff (singleton_nonempty a).ne_empty).mp <| le_antisymm
    (by simpa using P.card_parts_le_card) (one_le_card.mpr (P.parts_nonempty (by simp)))

private lemma fp_univ_emp :
    (univ : Finset (Finpartition (∅ : Finset α))) = {⊥} := by ext P; simpa using fp_emp P

private lemma fp_univ_sing (a : α) :
    (univ : Finset (Finpartition ({a} : Finset α))) = {⊤} := by ext P; simpa using fp_sing a P

private lemma fp_univ_pair {a b : α} :
    (univ : Finset (Finpartition ({a, b} : Finset α))) = {⊤, ⊥} := by
  ext P; simpa [or_comm] using Finpartition.eq_bot_or_eq_top_of_card_le_two P card_le_two

private lemma fp_ne_pair {a b : α} (hab : a ≠ b) : (⊤ : Finpartition ({a, b} : Finset α)) ≠ ⊥ := by
  intro h; have := congrArg (·.parts.card) h; rw [Finpartition.parts_top (by simp), card_singleton,
    Finpartition.card_bot, card_pair hab] at this; omega

private def fpIns {S : Finset α} {a : α} (ha : a ∈ S) :
    Finpartition S ≃ (K : (S.erase a).powerset) × Finpartition (S.erase a \ K.val) where
  toFun P := ⟨⟨(P.part a).erase a, mem_powerset.mpr (erase_subset_erase a
      (P.le (P.part_mem.mpr ha)))⟩, P.ofSubset (erase_subset (P.part a) P.parts) (by
    ext x; simp only [mem_sup, id_eq, mem_erase, mem_sdiff]; exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦ ⟨⟨fun
      h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) (h ▸ hxI) (P.mem_part_self.mpr ha)), P.le
      hIP hxI⟩, fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩, fun ⟨⟨hxa,
      hxS⟩, hxnot⟩ ↦ ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part_self.mpr hxS⟩, P.part_mem.mpr
      hxS⟩, P.mem_part_self.mpr hxS⟩⟩)⟩
  invFun x := x.2.extend (insert_nonempty a x.1.val).ne_empty (disjoint_left.mpr fun _ hz hzi ↦
    (mem_insert.mp hzi).elim (mem_erase.mp (mem_sdiff.mp hz).1).1 (mem_sdiff.mp hz).2) (by
    ext z; simp only [mem_union, mem_sdiff, mem_erase, mem_insert]; exact ⟨fun h ↦ h.elim (·.1.2)
      (·.elim (· ▸ ha) fun hzK ↦ (mem_erase.mp (mem_powerset.mp x.1.property hzK)).2),
      fun hzS ↦ by by_cases hza : z = a <;> by_cases hzK : z ∈ x.1.val <;> tauto⟩)
  left_inv P := by
    ext I; simp [insert_erase (P.mem_part_self.mpr ha), insert_erase (P.part_mem.mpr ha)]
  right_inv x := by
    set P : Finpartition S :=
      x.2.extend (insert_nonempty a x.1.val).ne_empty _ _
    have hPa : P.part a = insert a x.1.val :=
      P.part_eq_of_mem (mem_insert_self _ _) (mem_insert_self a x.1.val)
    have hKval : (P.part a).erase a = x.1.val := by
      rw [hPa, erase_insert fun h ↦ (mem_erase.mp (mem_powerset.mp x.1.property h)).1 rfl]
    exact Sigma.ext (Subtype.ext hKval) (fp_heq
      (by change S.erase a \ (P.part a).erase a = S.erase a \ x.1.val; rw [hKval])
      (by change P.parts.erase (P.part a) = x.2.parts; rw [hPa]; exact erase_insert fun h ↦
          (mem_erase.mp (mem_sdiff.mp (x.2.le h (mem_insert_self a x.1.val))).1).1 rfl))

@[simp, grind =] theorem ringSetCumulant_empty (ψ : Finset α → R) :
    ringSetCumulant (∅ : Finset α) ψ = 1 := by rw [ringSetCumulant_def, fp_univ_emp]; simp

@[simp, grind =] theorem ringSetCumulant_singleton (a : α) (ψ : Finset α → R) : ringSetCumulant ({a}
  : Finset α) ψ = ψ {a} := by
  rw [ringSetCumulant_def, fp_univ_sing a]
  simp [Finpartition.parts_top (singleton_nonempty a).ne_empty]

theorem ringSetCumulant_pair {a b : α} (hab : a ≠ b) (ψ : Finset α → R) : ringSetCumulant ({a, b} :
  Finset α) ψ = ψ {a, b} - ψ {a} * ψ {b} := by
  rw [ringSetCumulant_def, fp_univ_pair, sum_pair (fp_ne_pair hab),
    Finpartition.parts_top (insert_nonempty a {b}).ne_empty, Finpartition.card_bot, card_pair hab]
  simp only [card_singleton, cumulantMobiusWeight_one, Int.cast_one, one_mul, prod_singleton,
    cumulantMobiusWeight_two, Int.cast_neg, Finpartition.parts_bot, prod_map,
    Function.Embedding.coeFn_mk, prod_pair hab]
  ring

theorem ringSetCumulant_congr {S : Finset α} {ψ₁ ψ₂ : Finset α → R} (h : ∀ B ⊆ S, B.Nonempty → ψ₁ B
  = ψ₂ B) : ringSetCumulant S ψ₁ = ringSetCumulant S ψ₂ := sum_congr rfl fun P _ ↦ congrArg _
  (prod_congr rfl fun B hB ↦ h B (P.le hB) (P.nonempty_of_mem_parts hB))

theorem ringSetCumulant_map (e : α ↪ β) (S : Finset α) (ψ : Finset β → R) : ringSetCumulant (S.map
  e) ψ = ringSetCumulant S (fun B ↦ ψ (B.map e)) := by
  rw [ringSetCumulant_def, ringSetCumulant_def]; have himg := (map_eq_image e S).symm; let mp :
    Finpartition (S.map e) → Finpartition S := fun Q ↦ (Q.copy himg.symm).comap e
  have hbij : Function.Bijective mp := ⟨fun _ _ h ↦ Finpartition.ext
    (by simpa using congrArg (·.parts) (Finpartition.comap_injective h)), fun P ↦ by
    have hle : (⊥ : Finpartition (S.image e)).comap e ≤ P :=
      Finpartition.le_iff_forall_part_subset.mpr fun x ↦ if hx : x ∈ S then by
          rw [Finpartition.part_comap_bot hx]; intro y hy; obtain rfl := e.injective (mem_filter.mp
            hy).2; exact P.mem_part_self.mpr hx
        else (Finpartition.part_eq_empty _).mpr hx ▸ empty_subset _
    exact ⟨(P.pushforward e hle).copy himg, (show mp ((P.pushforward e hle).copy himg) =
      (P.pushforward e hle).comap e from Finpartition.ext rfl).trans (Finpartition.comap_pushforward
      hle)⟩⟩
  refine Fintype.sum_bijective mp hbij _ _ fun Q ↦ ?_; have hmap {C} (hC : C ∈ Q.parts) : (S.filter
    (e · ∈ C)).map e = C := (map_eq_image e _).trans (Finpartition.image_filter_mem_of_mem_parts (P
    := Q.copy himg.symm) hC); have hinj : Set.InjOn (fun C ↦ S.filter (e · ∈ C)) (Q.parts : Set
    (Finset β)) :=
    fun _ h₁ _ h₂ hEq ↦ by dsimp only at hEq; rw [← hmap h₁, ← hmap h₂, hEq]
  rw [show (mp Q).parts = Q.parts.image (fun C ↦ S.filter (e · ∈ C)) from Finpartition.parts_comap e
    _, card_image_of_injOn hinj, prod_image hinj]; exact congrArg _ (prod_congr rfl fun C hC ↦
    congrArg ψ (hmap hC).symm)

theorem map_ringSetCumulant (f : R →+* R') (S : Finset α) (ψ : Finset α → R) : f (ringSetCumulant S
  ψ) = ringSetCumulant S (fun B ↦ f (ψ B)) := by
  rw [ringSetCumulant_def, ringSetCumulant_def, map_sum]
  exact sum_congr rfl fun P _ ↦ by rw [map_mul, map_intCast, map_prod]

theorem ringSetCumulant_real_eq_setCumulant (S : Finset α) (ψ : Finset α → ℝ) : ringSetCumulant S ψ
  = setCumulant S ψ := by
  rw [ringSetCumulant_def, setCumulant_eq_sum_finpartition]
  exact sum_congr rfl fun P _ ↦ by rw [cumulantMobiusWeight_eq]; push_cast; rfl

theorem sum_finpartition_cumulantMobiusWeight {Q : Finset β} (hQ : Q.Nonempty) : ∑ τ : Finpartition
  Q, cumulantMobiusWeight τ.parts.card = if Q.card = 1 then 1 else 0 := by
  apply Int.cast_injective (α := ℝ); rw [show ((∑ τ : Finpartition Q,
    cumulantMobiusWeight τ.parts.card : ℤ) : ℝ) = setCumulant Q 1 by
    rw [← ringSetCumulant_real_eq_setCumulant, ringSetCumulant_def, Int.cast_sum]; simp]
  by_cases h1 : Q.card = 1; · obtain ⟨q, rfl⟩ := card_eq_one.mp h1; simp
  have := one_le_card.mpr hQ; obtain ⟨q₀, hq₀⟩ := hQ; rw [ite_eq_right h1, Int.cast_zero,
    setCumulant_eq_zero_of_mul_disjoint (disjoint_singleton_left.mpr (notMem_erase q₀ Q))
    (singleton_nonempty q₀) (card_pos.mp (by rw [card_erase_of_mem hq₀]; omega))
    (by rw [singleton_union, insert_erase hq₀]) (fun _ _ _ _ ↦ by simp)]

theorem sum_finpartition_prod_cumulantMobiusWeight {Q : Finset β} (hQ : Q.Nonempty) : (∑ τ :
  Finpartition Q, ∏ C ∈ τ.parts, cumulantMobiusWeight C.card) = if Q.card = 1 then 1 else 0 := by
  apply Int.cast_injective (α := ℝ); rw [Int.cast_sum, show (∑ τ : Finpartition Q, ((∏ C ∈ τ.parts,
    cumulantMobiusWeight C.card : ℤ) : ℝ)) = ∑ τ : Finpartition Q, ∏ C ∈ τ.parts, ((-1 : ℝ) ^
    (C.card - 1) * ((C.card - 1).factorial : ℝ)) from sum_congr rfl fun _ _ ↦ by
      simp [cumulantMobiusWeight_eq]]
  by_cases h1 : Q.card = 1
  · rw [ite_eq_left h1, Int.cast_one]; exact sum_finpartition_prod_neg_one_pow_factorial_eq_one Q
      (by omega)
  · have := one_le_card.mpr hQ; rw [ite_eq_right h1, Int.cast_zero]; exact
      sum_finpartition_prod_neg_one_pow_factorial_eq_zero Q (by omega)

private def bindFwd {S : Finset α} : (P : Finpartition S) × ((I : P.parts) → Finpartition I.val) →
    (Q : Finpartition S) × Finpartition Q.parts := fun ⟨P, R'⟩ ↦ ⟨P.bind (fun I hI ↦ R' ⟨I, hI⟩),
  { parts := univ.image (fun I : P.parts ↦ (R' I).parts)
    supIndep := supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
      obtain ⟨I₁, _, rfl⟩ := mem_image.mp h₁; obtain ⟨I₂, _, rfl⟩ := mem_image.mp h₂; exact
        disjoint_left.mpr fun _ hB₁ hB₂ ↦ ((R' I₁).nonempty_of_mem_parts hB₁).ne_empty
        (disjoint_self.mp ((P.disjoint I₁.property I₂.property fun h ↦ hne
            (by rw [Subtype.ext h])).mono ((R'
        I₁).le hB₁) ((R' I₂).le hB₂)))
    sup_parts := Finset.ext fun B ↦ by
      simp only [mem_sup, id_eq, mem_image, mem_univ, true_and, Finpartition.mem_bind]; exact ⟨fun
        ⟨_, ⟨⟨I, hI⟩, rfl⟩, hB⟩ ↦ ⟨I, hI, hB⟩, fun ⟨I, hI, hB⟩ ↦ ⟨_, ⟨⟨I, hI⟩, rfl⟩, hB⟩⟩
    bot_notMem := by
      simp only [bot_eq_empty, mem_image, mem_univ, true_and]; rintro ⟨I, hE⟩
      exact ((R' I).parts_nonempty (P.nonempty_of_mem_parts I.property).ne_empty).ne_empty hE }⟩

private lemma bindFwd_parts_inj {S : Finset α} (P : Finpartition S) (R' : (I : P.parts) →
  Finpartition I.val) : Function.Injective (fun I : P.parts ↦ (R' I).parts) := fun I₁ I₂ h ↦
  Subtype.ext (by dsimp only at h; rw [← (R' I₁).sup_parts, h, (R' I₂).sup_parts])

private lemma bindFwd_bijective (S : Finset α) : Function.Bijective (bindFwd (S := S)) := by
  refine ⟨fun ⟨P₁, R₁⟩ ⟨P₂, R₂⟩ h ↦ ?_, fun ⟨Q, T⟩ ↦ ?_⟩
  · have hsup (P : Finpartition S) (R' : (I : P.parts) → Finpartition I.val) : (bindFwd ⟨P,
      R'⟩).2.parts.image (·.sup id) = P.parts := by ext J; simp [bindFwd, Finpartition.sup_parts]
    obtain rfl : P₁ = P₂ := Finpartition.ext
      (by rw [← hsup P₁ R₁, congrArg (·.2.parts) h, hsup P₂ R₂])
    refine Sigma.ext rfl (heq_of_eq (funext fun I ↦ ?_)); have h1 := congrArg (fun x ↦ x.1.restrict
      (P₁.le I.property)) h; dsimp only [bindFwd] at h1; rwa [Finpartition.restrict_bind I.property,
      Finpartition.restrict_bind I.property] at h1
  · let P : Finpartition S :=
      { parts := T.parts.image (·.sup id)
        supIndep := supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
          obtain ⟨C₁, hC₁, rfl⟩ := mem_image.mp h₁; obtain ⟨C₂, hC₂, rfl⟩ := mem_image.mp h₂; refine
            disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_; obtain ⟨B₁, hB₁, hx₁⟩ := mem_sup.mp hx₁; obtain
            ⟨B₂, hB₂, hx₂⟩ := mem_sup.mp hx₂; exact disjoint_left.mp (Q.disjoint (T.le hC₁ hB₁)
            (T.le hC₂ hB₂) fun h ↦ disjoint_left.mp (T.disjoint hC₁ hC₂ fun hc ↦ hne (congrArg _
            hc)) hB₁ (h ▸ hB₂)) hx₁ hx₂
        sup_parts := by
          rw [sup_image, Function.id_comp, ← sup_biUnion, ← sup_eq_biUnion]; change (T.parts.sup
            id).sup id = S; rw [T.sup_parts, Q.sup_parts]
        bot_notMem := by
          simp only [bot_eq_empty, mem_image]; rintro ⟨C, hC, hemp⟩; obtain ⟨B, hB⟩ :=
            T.nonempty_of_mem_parts hC
          exact (Q.nonempty_of_mem_parts (T.le hC hB)).ne_empty (subset_empty.mp (hemp ▸
            Finset.le_sup (f := id) hB)) }
    have hQP : Q ≤ P := fun B hB ↦ ⟨(T.part B).sup id, mem_image.mpr ⟨T.part B, T.part_mem.mpr hB,
      rfl⟩, Finset.le_sup (f := id) (T.mem_part_self.mpr hB)⟩; have hQ : (bindFwd ⟨P, fun I ↦
      Q.restrict (P.le I.property)⟩).1 = Q := Finpartition.bind_restrict hQP; refine ⟨⟨P, fun I ↦
      Q.restrict (P.le I.property)⟩, Sigma.ext hQ (fp_heq (congrArg _ hQ) ?_)⟩
    have hres {C} (hC : C ∈ T.parts) : (Q.restrict (P.le (mem_image_of_mem _ hC))).parts = C :=
      Finset.ext fun B ↦ by
        simp only [Finpartition.parts_restrict, mem_erase, mem_image, bot_eq_empty]; refine ⟨fun
          ⟨hne, D, hD, hEq⟩ ↦ ?_, fun hB ↦ ⟨Q.ne_empty (T.le hC hB), B, T.le hC hB,
          inter_eq_left.mpr (Finset.le_sup (f := id) hB)⟩⟩; obtain ⟨x, hx⟩ :=
          ne_empty_iff_nonempty.mp hne; obtain ⟨D', hD', hxD'⟩ := mem_sup.mp (mem_inter.mp (hEq ▸
          hx)).2; obtain rfl := Q.eq_of_mem_parts hD (T.le hC hD') (mem_inter.mp (hEq ▸ hx)).1 hxD';
          exact hEq ▸ (inter_eq_left.mpr (Finset.le_sup (f := id) hD')).symm ▸ hD'
    ext C; simp only [bindFwd, mem_image, mem_univ, true_and, Subtype.exists]
    exact ⟨by rintro ⟨I, hI, rfl⟩; obtain ⟨D, hD, rfl⟩ := mem_image.mp hI; rw [hres hD]; exact hD,
      fun hC ↦ ⟨C.sup id, mem_image_of_mem _ hC, hres hC⟩⟩

private lemma sum_bind_reindex {S : Finset α} (hS : S.Nonempty) (f : Finset α → R) (w : Finset
  (Finset (Finset α)) → ℤ) (hw : ∀ {Q : Finset (Finset α)}, Q.Nonempty → ∑ T : Finpartition Q, w
  T.parts = if Q.card = 1 then 1 else 0) : ∑ x : (P : Finpartition S) × ((I : P.parts) →
  Finpartition I.val), (w (bindFwd x).2.parts : R) * ∏ I : x.1.parts, ∏ B ∈ (x.2 I).parts, f B = f S
  := by
  rw [Fintype.sum_bijective bindFwd (bindFwd_bijective S) _
    (fun y ↦ (w y.2.parts : R) * ∏ B ∈ y.1.parts, f B) fun ⟨P, R'⟩ ↦ congrArg _ (by
      simp only [bindFwd]; rw [Finpartition.prod_parts_bind, univ_eq_attach]),
    Fintype.sum_sigma, sum_congr rfl fun Q _ ↦ (show ∑ T : Finpartition Q.parts, (w T.parts : R) * ∏
      B ∈ Q.parts, f B = if Q = ⊤ then f S else 0 by
      rw [← sum_mul, ← Int.cast_sum, hw (Q.parts_nonempty hS.ne_empty)]; by_cases hQ : Q = ⊤
      · rw [ite_eq_left hQ, hQ, Finpartition.parts_top hS.ne_empty]; simp
      · rw [ite_eq_right fun h1 ↦ hQ ((Finpartition.card_parts_eq_one_iff hS.ne_empty).mp h1),
          ite_eq_right hQ, Int.cast_zero, zero_mul])]; simp

theorem eq_sum_finpartition_prod_ringSetCumulant {S : Finset α} (hS : S.Nonempty) (ψ : Finset α → R)
  : ψ S = ∑ P : Finpartition S, ∏ B ∈ P.parts, ringSetCumulant B ψ := by
  rw [← sum_bind_reindex hS ψ (fun C ↦ ∏ D ∈ C, cumulantMobiusWeight D.card) (fun hQ ↦
    sum_finpartition_prod_cumulantMobiusWeight hQ), Fintype.sum_sigma]; refine sum_congr rfl fun P _
    ↦ ?_; rw [← prod_coe_sort P.parts (fun I ↦ ringSetCumulant I ψ), prod_congr rfl fun I _ ↦
    ringSetCumulant_def I.val ψ, Fintype.prod_sum]; exact sum_congr rfl fun R' _ ↦ by
    rw [prod_mul_distrib, show (∏ C ∈ (bindFwd ⟨P, R'⟩).2.parts, cumulantMobiusWeight C.card) = ∏ I
      : P.parts, cumulantMobiusWeight (R' I).parts.card from prod_image fun _ _ _ _ h ↦
      bindFwd_parts_inj P R' h, Int.cast_prod]

theorem ringSetCumulant_eq_of_forall_eq_sum_finpartition_prod {S : Finset α} {ψ κ : Finset α → R}
  (hψ : ∀ A ⊆ S, A.Nonempty → ψ A = ∑ P : Finpartition A, ∏ B ∈ P.parts, κ B) {A : Finset α} (hAS :
  A ⊆ S) (hA : A.Nonempty) : ringSetCumulant A ψ = κ A := by
  rw [← sum_bind_reindex hA κ (fun C ↦ cumulantMobiusWeight C.card) (fun hQ ↦
    sum_finpartition_cumulantMobiusWeight hQ), ringSetCumulant_def, Fintype.sum_sigma]; refine
    sum_congr rfl fun P _ ↦ ?_; rw [← prod_coe_sort P.parts (fun I ↦ ψ I), prod_congr rfl fun I _ ↦
    hψ I.val ((P.le I.property).trans hAS)
        (P.nonempty_of_mem_parts I.property), Fintype.prod_sum, mul_sum]
  exact sum_congr rfl fun R' _ ↦ by
    rw [show (bindFwd ⟨P, R'⟩).2.parts.card = P.parts.card by
      simp only [bindFwd]; rw [card_image_of_injective _ (bindFwd_parts_inj P R'), card_univ,
        Fintype.card_coe]]

theorem forall_ringSetCumulant_eq_iff {S : Finset α} {ψ κ : Finset α → R} : (∀ A ⊆ S, A.Nonempty →
  ringSetCumulant A ψ = κ A) ↔ (∀ A ⊆ S, A.Nonempty → ψ A = ∑ P : Finpartition A, ∏ B ∈ P.parts, κ
  B) := ⟨fun h _ hAS hA ↦ (eq_sum_finpartition_prod_ringSetCumulant hA ψ).trans (sum_congr rfl fun P
  _ ↦ prod_congr rfl fun B hB ↦ h B ((P.le hB).trans hAS) (P.nonempty_of_mem_parts hB)), fun h _ hAS
  hA ↦ ringSetCumulant_eq_of_forall_eq_sum_finpartition_prod h hAS hA⟩

theorem ringSetCumulant_triple {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ψ : Finset α →
  R) : ringSetCumulant ({a, b, c} : Finset α) ψ = ψ {a, b, c} - ψ {a, b} * ψ {c} - ψ {a, c} * ψ {b}
  - ψ {b, c} * ψ {a} + 2 * ψ {a} * ψ {b} * ψ {c} := by
  let e : Fin 3 ↪ α := ⟨![a, b, c], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let ψ₃ : Finset (Fin 3) → R := fun B ↦ ψ (B.map e); set S₀ : Finset (Fin 3) := {0, 1, 2}
  set T := S₀.erase 0; have haS : (0 : Fin 3) ∈ S₀ := by decide
  have hrec := eq_sum_finpartition_prod_ringSetCumulant ⟨0, haS⟩ ψ₃; rw [← Equiv.sum_comp (fpIns
    haS).symm, Fintype.sum_sigma] at hrec
  have hterm (K : T.powerset) : (∑ Q : Finpartition (T \ K.val), ∏ B ∈ ((fpIns haS).symm ⟨K,
    Q⟩).parts, ringSetCumulant B ψ₃) = ringSetCumulant (insert 0 K.val) ψ₃ * if (T \ K.val).Nonempty
    then ψ₃ (T \ K.val) else 1 := by
    simp_rw [show ∀ Q : Finpartition (T \ K.val), ∏ B ∈ ((fpIns haS).symm ⟨K, Q⟩).parts,
      ringSetCumulant B ψ₃ =
          ringSetCumulant (insert 0 K.val) ψ₃ * ∏ B ∈ Q.parts, ringSetCumulant B ψ₃
      from fun Q ↦ prod_insert fun h ↦ (mem_erase.mp (mem_sdiff.mp (Q.le h (mem_insert_self 0
      K.val))).1).1 rfl, ← mul_sum]
    split_ifs with hne; · rw [← eq_sum_finpartition_prod_ringSetCumulant hne ψ₃]
    rw [not_nonempty_iff_eq_empty.mp hne, fp_univ_emp]; simp
  rw [sum_congr rfl fun K _ ↦ hterm K, sum_coe_sort T.powerset (fun K ↦ ringSetCumulant (insert 0 K)
    ψ₃ * if (T \ K).Nonempty then ψ₃ (T \ K) else 1), show T = {1, 2} by decide,
    show ({1, 2} : Finset (Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} by decide, sum_insert
    (by decide), sum_insert (by decide), sum_pair (by decide), sdiff_empty, show ({1, 2} : Finset
    (Fin 3)) \ {1} = {2} by decide, show ({1, 2} : Finset (Fin 3)) \ {2} = {1} by decide,
    sdiff_self] at hrec; simp only [bot_eq_empty, show insert (0 : Fin 3) (∅ : Finset (Fin 3)) =
    {0} from rfl, insert_nonempty, singleton_nonempty, Finset.not_nonempty_empty, ↓reduceIte,
    ringSetCumulant_singleton, ringSetCumulant_pair (by decide : (0 : Fin 3) ≠ 1),
    ringSetCumulant_pair (by decide : (0 : Fin 3) ≠ 2), mul_one] at hrec
  conv_lhs => rw [← show S₀.map e = {a, b, c} by rw [map_insert, map_insert, map_singleton]; rfl,
    ringSetCumulant_map]
  change ringSetCumulant S₀ ψ₃ = _; set κ₃ := ringSetCumulant S₀ ψ₃; simp only [ψ₃, S₀, map_insert,
    map_singleton, show e 0 = a from rfl, show e 1 = b from rfl, show e 2 = c from rfl] at hrec;
    linear_combination -hrec

private def fpDisj {A₁ A₂ A : Finset α} (hdisj : Disjoint A₁ A₂) (hA : A₁ ∪ A₂ = A) :
    Finpartition A₁ × Finpartition A₂ ≃
      { P : Finpartition A // ∀ B ∈ P.parts, B ⊆ A₁ ∨ B ⊆ A₂ } where
  toFun x := ⟨{
    parts := x.1.parts ∪ x.2.parts
    supIndep := supIndep_iff_pairwiseDisjoint.mpr fun B₁ h₁ B₂ h₂ hne ↦ by
      rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
      exacts [x.1.disjoint h₁ h₂ hne, hdisj.mono (x.1.le h₁) (x.2.le h₂), hdisj.symm.mono (x.2.le
        h₁) (x.1.le h₂), x.2.disjoint h₁ h₂ hne]
    sup_parts := by rw [sup_union, x.1.sup_parts, x.2.sup_parts, ← hA]
    bot_notMem := by simp [bot_eq_empty, x.1.empty_notMem_parts, x.2.empty_notMem_parts] },
    fun B hB ↦ (mem_union.mp hB).imp (x.1.le ·) (x.2.le ·)⟩
  invFun P := (P.val.restrict (hA ▸ subset_union_left), P.val.restrict (hA ▸ subset_union_right))
  left_inv x := Prod.ext (Finpartition.ext_of_part fun a ha ↦ by
      rw [Finpartition.part_restrict _ _ ha, Finpartition.part_eq_of_mem _ (mem_union_left _
        (x.1.part_mem.mpr ha)) (x.1.mem_part_self.mpr ha), inter_eq_left.mpr (x.1.part_subset a)])
    (Finpartition.ext_of_part fun a ha ↦ by
      rw [Finpartition.part_restrict _ _ ha, Finpartition.part_eq_of_mem _ (mem_union_right _
        (x.2.part_mem.mpr ha)) (x.2.mem_part_self.mpr ha), inter_eq_left.mpr (x.2.part_subset a)])
  right_inv P := Subtype.ext (Finpartition.ext (Finset.ext fun B ↦ by
    simp only [mem_union, Finpartition.parts_restrict, mem_erase, mem_image, bot_eq_empty]; refine
      ⟨fun h ↦ h.elim (fun ⟨hne, C, hC, hEq⟩ ↦ ?_) (fun ⟨hne, C, hC, hEq⟩ ↦ ?_), fun hB ↦
          (P.property B
      hB).imp (fun h₁ ↦ ⟨P.val.ne_empty hB, B, hB, inter_eq_left.mpr h₁⟩) fun h₂ ↦ ⟨P.val.ne_empty
          hB,
      B, hB, inter_eq_left.mpr h₂⟩⟩
    · exact (P.property C hC).elim (fun h₁ ↦ (hEq ▸ inter_eq_left.mpr h₁) ▸ hC) fun h₂ ↦ absurd
        (hEq.symm.trans (disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h₂))) hne
    · exact (P.property C hC).elim (fun h₁ ↦ absurd (hEq.symm.trans (disjoint_iff_inter_eq_empty.mp
        (hdisj.mono_left h₁))) hne) fun h₂ ↦ (hEq ▸ inter_eq_left.mpr h₂) ▸ hC))

theorem ringSetCumulant_eq_zero_of_mul_split {S S₁ S₂ : Finset α} (hdisj : Disjoint S₁ S₂) (hS₁ :
  S₁.Nonempty) (hS₂ : S₂.Nonempty) (hS : S₁ ∪ S₂ = S) {ψ : Finset α → R} (hmul : ∀ B ⊆ S, (B ∩
  S₁).Nonempty → (B ∩ S₂).Nonempty → ψ B = ψ (B ∩ S₁) * ψ (B ∩ S₂)) : ringSetCumulant S ψ = 0 := by
  let κ (B : Finset α) : R := if (B ∩ S₁).Nonempty ∧ (B ∩ S₂).Nonempty then 0 else ringSetCumulant B
    ψ; rw [← show κ S = 0 from ite_eq_left ⟨by rwa [inter_eq_right.mpr (hS ▸ subset_union_left)],
    by rwa [inter_eq_right.mpr (hS ▸ subset_union_right)]⟩]; refine
    ringSetCumulant_eq_of_forall_eq_sum_finpartition_prod (fun A hAS hA ↦ ?_) Subset.rfl (hS₁.mono
    (hS ▸ subset_union_left)); by_cases hboth : (A ∩ S₁).Nonempty ∧ (A ∩ S₂).Nonempty
  · obtain ⟨hA₁, hA₂⟩ := hboth; have hA_un : (A ∩ S₁) ∪ (A ∩ S₂) = A := by
      rw [← inter_union_distrib_left, hS, inter_eq_left.mpr hAS]
    have hA_disj : Disjoint (A ∩ S₁) (A ∩ S₂) := hdisj.mono inter_subset_right inter_subset_right;
      let good (P : Finpartition A) : Prop := ∀ B ∈ P.parts, B ⊆ A ∩ S₁ ∨ B ⊆ A ∩ S₂
    rw [hmul A hAS hA₁ hA₂, eq_sum_finpartition_prod_ringSetCumulant hA₁ ψ,
      eq_sum_finpartition_prod_ringSetCumulant hA₂ ψ, Fintype.sum_mul_sum, ← Fintype.sum_prod_type
      (f := fun x : Finpartition (A ∩ S₁) × Finpartition (A ∩ S₂) ↦ (∏ B ∈ x.1.parts,
      ringSetCumulant B ψ) * ∏ B ∈ x.2.parts, ringSetCumulant B ψ), ← sum_filter_add_sum_filter_not
      univ good, show ∑ P ∈ univ.filter (¬ good ·), ∏ B ∈ P.parts, κ B = 0 from sum_eq_zero fun P hP
      ↦ by
        have hn := (mem_filter.mp hP).2; dsimp only [good] at hn; push Not at hn; obtain ⟨B, hB,
          hB₁, hB₂⟩ := hn; obtain ⟨x, hxB, hx2⟩ := not_subset.mp hB₂; obtain ⟨y, hyB, hy1⟩ :=
          not_subset.mp hB₁; exact prod_eq_zero hB (ite_eq_left ⟨⟨x, mem_inter.mpr ⟨hxB,
          (mem_inter.mp ((mem_union.mp (hA_un.symm ▸ P.le hB hxB)).resolve_right hx2)).2⟩⟩, ⟨y,
          mem_inter.mpr ⟨hyB, (mem_inter.mp ((mem_union.mp (hA_un.symm ▸ P.le hB hyB)).resolve_left
          hy1)).2⟩⟩⟩),
      add_zero, ← sum_coe_sort (s := univ.filter good)]
    refine Fintype.sum_equiv ((fpDisj hA_disj hA_un).trans
      (Equiv.subtypeEquivRight fun _ ↦ by simp [good])) _ _ fun ⟨P₁, P₂⟩ ↦ ?_; change (∏ B₁ ∈
      P₁.parts, ringSetCumulant B₁ ψ) * (∏ B₂ ∈ P₂.parts, ringSetCumulant B₂ ψ) = ∏ B ∈ P₁.parts ∪
      P₂.parts, κ B; rw [prod_union (disjoint_left.mpr fun B h₁ h₂ ↦ (P₁.nonempty_of_mem_parts
      h₁).ne_empty (inter_self B ▸ disjoint_iff_inter_eq_empty.mp (hA_disj.mono (P₁.le h₁) (P₂.le
      h₂))))]; exact congrArg₂ (· * ·) (prod_congr rfl fun B hB ↦ (ite_eq_right fun ⟨_, h2⟩ ↦
      h2.ne_empty (disjoint_iff_inter_eq_empty.mp (hdisj.mono ((P₁.le hB).trans inter_subset_right)
      Subset.rfl))).symm) (prod_congr rfl fun B hB ↦ (ite_eq_right fun ⟨h1, _⟩ ↦ h1.ne_empty
      (disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono ((P₂.le hB).trans inter_subset_right)
      Subset.rfl))).symm)
  · rw [eq_sum_finpartition_prod_ringSetCumulant hA ψ]; exact sum_congr rfl fun P _ ↦ prod_congr rfl
      fun B hB ↦ (ite_eq_right fun ⟨h1, h2⟩ ↦ hboth ⟨h1.mono (inter_subset_inter_right (P.le hB)),
      h2.mono (inter_subset_inter_right (P.le hB))⟩).symm
end RingSetCumulant
section ComplexJointCumulant
variable {ι ι' κ Ω : Type*} [MeasurableSpace Ω]
/-- Joint moment set function `B ↦ ∫ ω, ∏ i ∈ B, Z i ω ∂μ` (with `1` at `∅`) for `Z : ι → Ω → ℂ`. -/
noncomputable def complexJointMomentSetFun (Z : ι → Ω → ℂ) (μ : Measure Ω) (B : Finset ι) : ℂ := if
  B.Nonempty then ∫ ω, (∏ i ∈ B, Z i ω) ∂μ else 1

theorem complexJointMomentSetFun_def (Z : ι → Ω → ℂ) (μ : Measure Ω) (B : Finset ι) :
    complexJointMomentSetFun Z μ B = if B.Nonempty then ∫ ω, (∏ i ∈ B, Z i ω) ∂μ else 1 := by rfl

@[simp, grind =] theorem complexJointMomentSetFun_empty (Z : ι → Ω → ℂ) (μ : Measure Ω) :
    complexJointMomentSetFun Z μ ∅ = 1 := by simp [complexJointMomentSetFun_def]

theorem complexJointMomentSetFun_of_nonempty {B : Finset ι} (hB : B.Nonempty) (Z : ι → Ω → ℂ) (μ :
  Measure Ω) : complexJointMomentSetFun Z μ B = ∫ ω, (∏ i ∈ B, Z i ω) ∂μ := by
  rw [complexJointMomentSetFun_def, ite_eq_left hB]

@[simp, grind =] theorem complexJointMomentSetFun_singleton (i : ι) (Z : ι → Ω → ℂ) (μ : Measure Ω)
  : complexJointMomentSetFun Z μ {i} = ∫ ω, Z i ω ∂μ := by
  simp [complexJointMomentSetFun_of_nonempty (singleton_nonempty i)]

/-- Complex joint cumulant of a finite family `(Z i)_{i ∈ S}` under `μ : Measure Ω`. -/
noncomputable def complexJointCumulant [DecidableEq ι] (S : Finset ι) (Z : ι → Ω → ℂ) (μ : Measure
  Ω) : ℂ := ringSetCumulant S (complexJointMomentSetFun Z μ)

theorem complexJointCumulant_def [DecidableEq ι] (S : Finset ι) (Z : ι → Ω → ℂ) (μ : Measure Ω) :
    complexJointCumulant S Z μ = ringSetCumulant S (complexJointMomentSetFun Z μ) := by rfl

theorem complexJointCumulant_eq_sum_finpartition [DecidableEq ι] (S : Finset ι) (Z : ι → Ω → ℂ) (μ :
  Measure Ω) : complexJointCumulant S Z μ = ∑ P : Finpartition S, (cumulantMobiusWeight P.parts.card
  : ℂ) * ∏ B ∈ P.parts, ∫ ω, (∏ i ∈ B, Z i ω) ∂μ := by
  rw [complexJointCumulant_def, ringSetCumulant_def]; exact sum_congr rfl fun P _ ↦ congrArg _
    (prod_congr rfl fun B hB ↦ complexJointMomentSetFun_of_nonempty (P.nonempty_of_mem_parts hB) Z
    μ)

@[simp, grind =] theorem complexJointCumulant_empty [DecidableEq ι] (Z : ι → Ω → ℂ) (μ : Measure Ω)
  : complexJointCumulant (∅ : Finset ι) Z μ = 1 := ringSetCumulant_empty _

@[simp, grind =] theorem complexJointCumulant_singleton [DecidableEq ι] (i : ι) (Z : ι → Ω → ℂ) (μ :
  Measure Ω) : complexJointCumulant ({i} : Finset ι) Z μ = ∫ ω, Z i ω ∂μ := by
  rw [complexJointCumulant_def, ringSetCumulant_singleton, complexJointMomentSetFun_singleton]

theorem complexJointCumulant_pair [DecidableEq ι] {i j : ι} (hij : i ≠ j) (Z : ι → Ω → ℂ) (μ :
  Measure Ω) : complexJointCumulant ({i, j} : Finset ι) Z μ = (∫ ω, Z i ω * Z j ω ∂μ) - (∫ ω, Z i ω
  ∂μ) * (∫ ω, Z j ω ∂μ) := by
  rw [complexJointCumulant_def, ringSetCumulant_pair hij, complexJointMomentSetFun_of_nonempty ⟨i,
    mem_insert_self i {j}⟩, complexJointMomentSetFun_singleton, complexJointMomentSetFun_singleton];
    simp_rw [prod_pair hij]

theorem complexJointCumulant_triple [DecidableEq ι] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j
  ≠ k) (Z : ι → Ω → ℂ) (μ : Measure Ω) : complexJointCumulant ({i, j, k} : Finset ι) Z μ = (∫ ω, Z i
  ω * Z j ω * Z k ω ∂μ) - (∫ ω, Z i ω * Z j ω ∂μ) * (∫ ω, Z k ω ∂μ) - (∫ ω, Z i ω * Z k ω ∂μ) * (∫
  ω, Z j ω ∂μ) - (∫ ω, Z j ω * Z k ω ∂μ) * (∫ ω, Z i ω ∂μ) + 2 * (∫ ω, Z i ω ∂μ) * (∫ ω, Z j ω ∂μ) *
  (∫ ω, Z k ω ∂μ) := by
  rw [complexJointCumulant_def, ringSetCumulant_triple hij hik hjk]; simp only
    [complexJointMomentSetFun_singleton, complexJointMomentSetFun_of_nonempty (insert_nonempty _ _)]
  simp_rw [prod_insert (by simp [hij, hik] : i ∉ ({j, k} : Finset ι)), prod_pair hij,
    prod_pair hik, prod_pair hjk, mul_assoc]

theorem complexJointCumulant_congr [DecidableEq ι] {S : Finset ι} {Z₁ Z₂ : ι → Ω → ℂ} {μ : Measure
  Ω} (h : ∀ i ∈ S, ∀ ω, Z₁ i ω = Z₂ i ω) : complexJointCumulant S Z₁ μ = complexJointCumulant S Z₂ μ
  := ringSetCumulant_congr fun B hBS hB ↦ by
    rw [complexJointMomentSetFun_of_nonempty hB, complexJointMomentSetFun_of_nonempty hB]; exact
      integral_congr_ae (ae_of_all _ fun ω ↦ prod_congr rfl fun i hi ↦ h i (hBS hi) ω)

theorem complexJointCumulant_congr_ae [DecidableEq ι] {S : Finset ι} {Z₁ Z₂ : ι → Ω → ℂ} {μ :
  Measure Ω} (h : ∀ i ∈ S, Z₁ i =ᵐ[μ] Z₂ i) : complexJointCumulant S Z₁ μ = complexJointCumulant S
  Z₂ μ := ringSetCumulant_congr fun B hBS hB ↦ by
    rw [complexJointMomentSetFun_of_nonempty hB, complexJointMomentSetFun_of_nonempty hB]; exact
      integral_congr_ae (((ae_ball_iff (countable_toSet B)).mpr fun i hi ↦ h i (hBS hi)).mono fun ω
      hω ↦ prod_congr rfl fun i hi ↦ hω i hi)

theorem complexJointCumulant_map [DecidableEq ι'] [DecidableEq ι] (e : ι' ↪ ι) (S : Finset ι') (Z :
  ι → Ω → ℂ) (μ : Measure Ω) : complexJointCumulant (S.map e) Z μ = complexJointCumulant S (fun i ↦
  Z (e i)) μ := by
  rw [complexJointCumulant_def, complexJointCumulant_def, ringSetCumulant_map]; refine
    ringSetCumulant_congr fun B _ hB ↦ ?_; rw [complexJointMomentSetFun_of_nonempty hB.map,
    complexJointMomentSetFun_of_nonempty hB]; simp_rw [prod_map]

theorem complexJointCumulant_equiv [Fintype ι'] [Fintype ι] [DecidableEq ι'] [DecidableEq ι] (e : ι'
  ≃ ι) (Z : ι → Ω → ℂ) (μ : Measure Ω) : complexJointCumulant univ (fun i ↦ Z (e i)) μ =
  complexJointCumulant univ Z μ := by
  simpa only [show (univ : Finset ι').map e.toEmbedding = univ by ext j; simp,
    Equiv.toEmbedding_apply] using (complexJointCumulant_map e.toEmbedding univ Z μ).symm

theorem conj_complexJointCumulant [DecidableEq ι] (S : Finset ι) (Z : ι → Ω → ℂ) (μ : Measure Ω) :
  starRingEnd ℂ (complexJointCumulant S Z μ) = complexJointCumulant S (fun i ω ↦ starRingEnd ℂ (Z i
  ω)) μ := by
  rw [complexJointCumulant_def, complexJointCumulant_def, map_ringSetCumulant]; refine
    ringSetCumulant_congr fun B _ hB ↦ ?_; rw [complexJointMomentSetFun_of_nonempty hB,
    complexJointMomentSetFun_of_nonempty hB, ← integral_conj]; exact integral_congr_ae (ae_of_all _
    fun ω ↦ map_prod (starRingEnd ℂ) (fun i ↦ Z i ω) B)

theorem complexJointCumulant_ofReal_eq_jointCumulant [DecidableEq ι] (S : Finset ι) (X : ι → Ω → ℝ)
  (μ : Measure Ω) : complexJointCumulant S (fun i ω ↦ (X i ω : ℂ)) μ = (jointCumulant S X μ : ℂ) :=
  by
  rw [complexJointCumulant_def, jointCumulant_def, ← ringSetCumulant_real_eq_setCumulant]; change
    ringSetCumulant S _ = algebraMap ℝ ℂ (ringSetCumulant S (jointMomentSetFun X μ)); rw
    [map_ringSetCumulant (algebraMap ℝ ℂ)]; refine ringSetCumulant_congr fun B _ hB ↦ ?_; rw
    [complexJointMomentSetFun_of_nonempty hB, jointMomentSetFun_def]; change (∫ ω, ∏ i ∈ B, (X i ω :
    ℂ) ∂μ) = ((∫ ω, ∏ i ∈ B, X i ω ∂μ : ℝ) : ℂ); simp_rw [← Complex.ofReal_prod]; exact
    integral_complex_ofReal

theorem integral_prod_eq_sum_finpartition_complexJointCumulant [DecidableEq ι] {S : Finset ι} (hS :
  S.Nonempty) (Z : ι → Ω → ℂ) (μ : Measure Ω) : ∫ ω, (∏ i ∈ S, Z i ω) ∂μ = ∑ P : Finpartition S, ∏ B
  ∈ P.parts, complexJointCumulant B Z μ := by
  have h := eq_sum_finpartition_prod_ringSetCumulant hS (complexJointMomentSetFun Z μ); rwa
    [complexJointMomentSetFun_of_nonempty hS] at h

private lemma inv_sum_card_inv {B : Finset ι} (hB : B.Nonempty) : (1 : ℝ≥0∞) = (∑ _ ∈ B, ((B.card :
  ℝ≥0∞))⁻¹)⁻¹ := by
  rw [sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hB.card_pos.ne')
    (ENNReal.natCast_ne_top _), inv_one]

private lemma eLpNorm_fun_prod_le {μ : Measure Ω} {s : Finset ι} {f : ι → Ω → ℂ} {p : ι → ℝ≥0∞} (hf
  : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) : eLpNorm (fun ω ↦ ∏ i ∈ s, f i ω) (∑ i ∈ s, (p i)⁻¹)⁻¹ μ
  ≤ ∏ i ∈ s, eLpNorm (f i) (p i) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [sum_empty, prod_empty, ENNReal.inv_zero]; by_cases hμ : μ = 0; · simp [hμ]
    rw [eLpNorm_const (1 : ℂ) ENNReal.top_ne_zero hμ]; simp
  | cons a s ha ih =>
    simp_rw [prod_cons]; have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p a) (q := (∑ i ∈
      s, (p i)⁻¹)⁻¹) (r := (∑ i ∈ cons a s ha, (p i)⁻¹)⁻¹) (· * ·) 1 continuous_mul (hf a
      (mem_cons_self a s)) (s.aestronglyMeasurable_fun_prod fun i hi ↦ hf i (mem_cons_of_mem hi))
      (.of_forall fun _ ↦ by simp) (hpqr := ⟨by simp⟩); rw [ENNReal.coe_one, one_mul] at h1; exact
      h1.trans (mul_le_mul_right (ih fun i hi ↦ hf i (mem_cons_of_mem hi)) _)

theorem integrable_prod_of_memLp {μ : Measure Ω} [IsProbabilityMeasure μ] {S B : Finset ι} {Z : ι →
  Ω → ℂ} (hZ : ∀ i ∈ S, MemLp (Z i) (S.card : ℝ≥0∞) μ) (hBS : B ⊆ S) (hB : B.Nonempty) : Integrable
  (fun ω ↦ ∏ i ∈ B, Z i ω) μ := by
  rw [← memLp_one_iff_integrable, inv_sum_card_inv hB]; exact MemLp.fun_prod fun i hi ↦ (hZ i (hBS
    hi)).mono_exponent (Nat.cast_le.mpr (card_le_card hBS))

theorem norm_integral_prod_le_of_memLp {μ : Measure Ω} [IsProbabilityMeasure μ] {S B : Finset ι} {Z
  : ι → Ω → ℂ} (hZ : ∀ i ∈ S, MemLp (Z i) (S.card : ℝ≥0∞) μ) (hBS : B ⊆ S) (hB : B.Nonempty) : ‖∫ ω,
  (∏ i ∈ B, Z i ω) ∂μ‖ ≤ ∏ i ∈ B, (eLpNorm (Z i) (S.card : ℝ≥0∞) μ).toReal := by
  have heLp : eLpNorm (fun ω ↦ ∏ i ∈ B, Z i ω) 1 μ ≤ ∏ i ∈ B, eLpNorm (Z i) (S.card : ℝ≥0∞) μ := by
    rw [inv_sum_card_inv hB]; exact (eLpNorm_fun_prod_le fun i hi ↦ (hZ i (hBS
      hi)).aestronglyMeasurable).trans (prod_le_prod fun _ _ ↦ eLpNorm_le_eLpNorm_of_exponent_le
      (Nat.cast_le.mpr (card_le_card hBS)))
  have hm := (integrable_prod_of_memLp hZ hBS hB).aestronglyMeasurable; refine
    (norm_integral_le_integral_norm _).trans ?_; rw [integral_norm_eq_lintegral_eNorm hm, ←
    eLpNorm_one_eq_lintegral_eNorm hm, ← ENNReal.toReal_prod]; exact ENNReal.toReal_mono
    (ENNReal.prod_ne_top fun i hi ↦ (hZ i (hBS hi)).eLpNorm_lt_top.ne) heLp

theorem norm_complexJointCumulant_le [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Finset ι} {Z : ι → Ω → ℂ} (hZ : ∀ i ∈ S, MemLp (Z i) (S.card : ℝ≥0∞) μ) :
    ‖complexJointCumulant S Z μ‖ ≤ ((∑ P : Finpartition S, |cumulantMobiusWeight P.parts.card| :
      ℤ) : ℝ) * ∏ i ∈ S, (eLpNorm (Z i) (S.card : ℝ≥0∞) μ).toReal := by
  rw [complexJointCumulant_eq_sum_finpartition, Int.cast_sum, sum_mul]; refine (norm_sum_le _
    _).trans (sum_le_sum fun P _ ↦ ?_); rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    norm_prod]; exact mul_le_mul_of_nonneg_left ((prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun B hB ↦
    norm_integral_prod_le_of_memLp hZ (P.le hB) (P.nonempty_of_mem_parts hB)).trans_eq
    ((prod_biUnion P.disjoint).symm.trans (by rw [P.biUnion_parts]))) (by positivity)

private lemma update_prod_erase [DecidableEq ι] {μ : Measure Ω} {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈
  S) (Z : ι → Ω → ℂ) (W : Ω → ℂ) (P : Finpartition S) : (∏ B ∈ P.parts.erase (P.part i₀), ∫ ω, (∏ i
  ∈ B, Function.update Z i₀ W i ω) ∂μ) = ∏ B ∈ P.parts.erase (P.part i₀), ∫ ω, (∏ i ∈ B, Z i ω) ∂μ
  := prod_congr rfl fun B hB ↦ integral_congr_ae (ae_of_all _ fun ω ↦ prod_congr rfl fun i hi ↦
  congrFun (Function.update_of_ne (fun hEq ↦ by
      subst hEq; exact (mem_erase.mp hB).1 (P.eq_of_mem_parts (P.part_mem.mpr hi₀) (mem_of_mem_erase
        hB) (P.mem_part_self.mpr hi₀) hi).symm) W Z) ω)

private lemma update_prod_part {ι' Ω' : Type*} [DecidableEq ι'] {S : Finset ι'} {i₀ : ι'} (hi₀ : i₀
  ∈ S) (Z : ι' → Ω' → ℂ) (W : Ω' → ℂ) (P : Finpartition S) (ω : Ω') : ∏ i ∈ P.part i₀,
  Function.update Z i₀ W i ω = W ω * ∏ i ∈ (P.part i₀).erase i₀, Z i ω := by
  rw [← mul_prod_erase (P.part i₀) _ (P.mem_part_self.mpr hi₀), Function.update_self]; exact
    congrArg (W ω * ·) (prod_congr rfl fun i hi ↦ congrFun (Function.update_of_ne (mem_erase.mp
    hi).1 W Z) ω)

theorem complexJointCumulant_update_add [DecidableEq ι] {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S) (Z :
  ι → Ω → ℂ) (W₁ W₂ : Ω → ℂ) {μ : Measure Ω} (hW₁ : ∀ B ⊆ S, i₀ ∈ B → Integrable (fun ω ↦ W₁ ω * ∏ i
  ∈ B.erase i₀, Z i ω) μ) (hW₂ : ∀ B ⊆ S, i₀ ∈ B → Integrable (fun ω ↦ W₂ ω * ∏ i ∈ B.erase i₀, Z i
  ω) μ) : complexJointCumulant S (Function.update Z i₀ (fun ω ↦ W₁ ω + W₂ ω)) μ =
  complexJointCumulant S (Function.update Z i₀ W₁) μ + complexJointCumulant S (Function.update Z i₀
  W₂) μ := by
  simp only [complexJointCumulant_eq_sum_finpartition, ← sum_add_distrib]; refine sum_congr rfl fun
    P _ ↦ ?_; have hB₀ : P.part i₀ ∈ P.parts := P.part_mem.mpr hi₀; rw [← mul_prod_erase P.parts _
    hB₀, ← mul_prod_erase P.parts (fun B ↦ ∫ ω, (∏ i ∈ B, Function.update Z i₀ W₁ i ω) ∂μ) hB₀, ←
    mul_prod_erase P.parts (fun B ↦ ∫ ω, (∏ i ∈ B, Function.update Z i₀ W₂ i ω) ∂μ) hB₀,
    update_prod_erase hi₀ Z _ P, update_prod_erase hi₀ Z _ P, update_prod_erase hi₀ Z _ P]; simp_rw
    [update_prod_part hi₀ Z _ P, add_mul]; rw [integral_add (hW₁ _ (P.le hB₀) (P.mem_part_self.mpr
    hi₀)) (hW₂ _ (P.le hB₀) (P.mem_part_self.mpr hi₀))]; ring

theorem complexJointCumulant_update_smul [DecidableEq ι] {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S) (Z :
  ι → Ω → ℂ) (c : ℂ) (W : Ω → ℂ) (μ : Measure Ω) : complexJointCumulant S (Function.update Z i₀ (fun
  ω ↦ c * W ω)) μ = c * complexJointCumulant S (Function.update Z i₀ W) μ := by
  simp only [complexJointCumulant_eq_sum_finpartition, mul_sum]; refine sum_congr rfl fun P _ ↦ ?_;
    have hB₀ : P.part i₀ ∈ P.parts := P.part_mem.mpr hi₀; rw [← mul_prod_erase P.parts _ hB₀, ←
    mul_prod_erase P.parts (fun B ↦ ∫ ω, (∏ i ∈ B, Function.update Z i₀ W i ω) ∂μ) hB₀,
    update_prod_erase hi₀ Z _ P, update_prod_erase hi₀ Z _ P]; simp_rw [update_prod_part hi₀ Z _ P,
    mul_assoc, integral_const_mul]; ring

theorem complexJointCumulant_update_finsetSum [DecidableEq ι] {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S)
  (Z : ι → Ω → ℂ) (J : Finset κ) (c : κ → ℂ) (W : κ → Ω → ℂ) {μ : Measure Ω} (hW : ∀ k ∈ J, ∀ B ⊆ S,
  i₀ ∈ B → Integrable (fun ω ↦ W k ω * ∏ i ∈ B.erase i₀, Z i ω) μ) : complexJointCumulant S
  (Function.update Z i₀ (fun ω ↦ ∑ k ∈ J, c k * W k ω)) μ = ∑ k ∈ J, c k * complexJointCumulant S
  (Function.update Z i₀ (W k)) μ := by
  classical
  induction J using Finset.induction with
  | empty => simpa [zero_mul] using complexJointCumulant_update_smul hi₀ Z 0 0 μ
  | insert k₀ J hk₀ ih =>
    simp_rw [sum_insert hk₀]; rw [complexJointCumulant_update_add hi₀ Z _ _ (fun B hBS hiB ↦ by
        simpa only [mul_assoc] using (hW k₀ (mem_insert_self k₀ J) B hBS hiB).const_mul _)
      (fun B hBS hiB ↦ by
        simp_rw [sum_mul, mul_assoc]; exact integrable_finsetSum J fun k hk ↦
          (hW k (mem_insert_of_mem hk) B hBS hiB).const_mul (c k)),
      complexJointCumulant_update_smul hi₀ Z (c k₀) (W k₀) μ, ih fun k hk ↦ hW k
      (mem_insert_of_mem hk)]

theorem complexJointCumulant_finsetSum [Fintype ι] [DecidableEq ι] (J : ι → Finset κ) (c : ι → κ →
  ℂ) (W : ι → κ → Ω → ℂ) {μ : Measure Ω} (hW : ∀ f ∈ Fintype.piFinset J, ∀ B : Finset ι, B.Nonempty
  → Integrable (fun ω ↦ ∏ i ∈ B, W i (f i) ω) μ) : complexJointCumulant univ (fun i ω ↦ ∑ k ∈ J i, c
  i k * W i k ω) μ = ∑ f ∈ Fintype.piFinset J, (∏ i : ι, c i (f i)) * complexJointCumulant univ (fun
  i ↦ W i (f i)) μ := by
  classical
  by_cases hemp : ∃ i₀ : ι, J i₀ = ∅
  · obtain ⟨i₀, hi₀⟩ := hemp; rw [Fintype.piFinset_eq_empty.mpr ⟨i₀, hi₀⟩, sum_empty, show (fun i ω
      ↦ ∑ k ∈ J i, c i k * W i k ω) = Function.update (fun i ω ↦ ∑ k ∈ J i,
        c i k * W i k ω) i₀ (fun _ ↦ 0 * 0) by ext i ω; by_cases h : i = i₀ <;> simp_all,
      complexJointCumulant_update_smul (mem_univ i₀), zero_mul]
  · push Not at hemp; rw [complexJointCumulant_eq_sum_finpartition]
    have hblock (B : Finset ι) (hB : B.Nonempty) : ∫ ω, (∏ i ∈ B, ∑ k ∈ J i, c i k * W i k ω) ∂μ = ∑
      f : (i : B) → J i.val, (∏ i : B, c i.val (f i).val) * ∫ ω, (∏ i : B, W i.val
          (f i).val ω) ∂μ := by
      simp_rw [show ∀ ω, ∏ i ∈ B, ∑ k ∈ J i, c i k * W i k ω = ∑ f : (i : B) → J i.val, (∏ i : B, c
        i.val (f i).val) * ∏ i : B, W i.val (f i).val ω from fun _ ↦ by
        rw [← prod_coe_sort B, prod_congr rfl fun i _ ↦ (sum_coe_sort (J i.val) _).symm,
          Fintype.prod_sum]; exact sum_congr rfl fun _ _ ↦ prod_mul_distrib]
      rw [integral_finsetSum _ fun f _ ↦ Integrable.const_mul (by
        let ff (i : ι) : κ := if hi : i ∈ B then (f ⟨i, hi⟩).val else (hemp i).choose
        simp_rw [show ∀ ω, ∏ i : B, W i.val (f i).val ω = ∏ i ∈ B, W i (ff i) ω from fun _ ↦ by
          rw [← prod_coe_sort B]; exact prod_congr rfl fun i _ ↦ by simp [ff, i.property]]
        exact hW ff (Fintype.mem_piFinset.mpr fun i ↦ by
          dsimp [ff]; split_ifs with hi; exacts [(f ⟨i, hi⟩).property,
              (hemp i).choose_spec]) B hB) _]
      exact sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    have hP (P : Finpartition (univ : Finset ι)) : ∏ B ∈ P.parts, ∫ ω, (∏ i ∈ B, ∑ k ∈ J i, c i k *
      W i k ω) ∂μ = ∑ f ∈ Fintype.piFinset J, (∏ i : ι, c i (f i)) * ∏ B ∈ P.parts, ∫ ω, (∏ i ∈ B, W
      i (f i) ω) ∂μ := by
      rw [← prod_coe_sort P.parts, prod_congr rfl fun B _ ↦ hblock B.val (P.nonempty_of_mem_parts
        B.property), Fintype.prod_sum, ← sum_coe_sort (Fintype.piFinset J)]
      let ePi : ((B : P.parts) → (i : B.val) → J i.val) ≃ {f // f ∈ Fintype.piFinset J} :=
        { toFun := fun g ↦ ⟨fun i ↦ (g ⟨P.part i, P.part_mem.mpr (mem_univ i)⟩ ⟨i,
            P.mem_part_self.mpr (mem_univ i)⟩).val, Fintype.mem_piFinset.mpr fun _ ↦
                (g _ _).property⟩
          invFun := fun f _ i ↦ ⟨f.val i.val, Fintype.mem_piFinset.mp f.property i.val⟩
          left_inv := fun g ↦ funext fun ⟨B, hB⟩ ↦ funext fun ⟨i, hi⟩ ↦ Subtype.ext (by
            change (g ⟨P.part i, _⟩ ⟨i, _⟩).val = (g ⟨B, hB⟩ ⟨i, hi⟩).val
            cases P.part_eq_of_mem hB hi; rfl)
          right_inv := fun _ ↦ rfl }
      refine (Fintype.sum_equiv ePi.symm _ _ fun f ↦ ?_).symm; dsimp only [ePi,
        Equiv.coe_fn_symm_mk]; rw [prod_mul_distrib]; exact congrArg₂ (· * ·)
        (by rw [prod_coe_sort P.parts (fun B ↦ ∏ i : B, c i.val
            (f.val i.val)), prod_congr rfl fun B _ ↦
              prod_coe_sort B (fun i ↦ c i (f.val i))]
            exact (congrArg (∏ i ∈ ·, c i (f.val i)) P.biUnion_parts.symm).trans (prod_biUnion
              P.disjoint))
        (by rw [prod_coe_sort P.parts (fun B ↦ ∫ ω, (∏ i : B, W i.val (f.val i.val) ω) ∂μ)]
            exact prod_congr rfl fun B _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ (prod_coe_sort B
              _).symm))
    simp_rw [hP, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ by
      rw [complexJointCumulant_eq_sum_finpartition, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

theorem complexJointCumulant_finsetSum_of_memLp [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (J : ι → Finset κ) (c : ι → κ → ℂ) (W : ι → κ → Ω → ℂ) (hW : ∀ i, ∀ k ∈ J
  i, MemLp (W i k) (Fintype.card ι : ℝ≥0∞) μ) : complexJointCumulant univ (fun i ω ↦ ∑ k ∈ J i, c i
  k * W i k ω) μ = ∑ f ∈ Fintype.piFinset J, (∏ i : ι, c i (f i)) * complexJointCumulant univ (fun i
  ↦ W i (f i)) μ := complexJointCumulant_finsetSum J c W fun f hf B hB ↦ by
    simpa only [card_univ] using integrable_prod_of_memLp (S := univ) (fun i _ ↦ by
      simpa only [card_univ] using hW i (f i) (Fintype.mem_piFinset.mp hf i)) (subset_univ B) hB

theorem complexJointCumulant_eq_zero_of_indepFun [DecidableEq ι] {μ : Measure Ω} {S S₁ S₂ : Finset
  ι} {Z : ι → Ω → ℂ} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hS : S₁ ∪ S₂
  = S) (hmeas : ∀ i ∈ S, AEStronglyMeasurable (Z i) μ) (hindep : IndepFun (fun ω
      (i : S₁) ↦ Z i.val ω)
  (fun ω (j : S₂) ↦ Z j.val ω) μ) : complexJointCumulant S Z μ = 0 := by
  refine ringSetCumulant_eq_zero_of_mul_split hdisj hS₁ hS₂ hS fun B hBS hB₁ hB₂ ↦ ?_; rw
    [complexJointMomentSetFun_of_nonempty (hB₁.mono inter_subset_left),
    complexJointMomentSetFun_of_nonempty hB₁, complexJointMomentSetFun_of_nonempty hB₂]; let f₁ :
    (S₁ → ℂ) → ℂ :=
        fun u ↦ ∏ i ∈ (B ∩ S₁).attach, u ⟨i.val, (mem_inter.mp i.property).2⟩; let f₂ : (S₂ → ℂ)
    → ℂ := fun v ↦ ∏ j ∈ (B ∩ S₂).attach, v ⟨j.val, (mem_inter.mp j.property).2⟩
  simp_rw [show ∀ ω, ∏ i ∈ B, Z i ω = f₁ (fun i : S₁ ↦ Z i.val ω) * f₂ (fun j : S₂ ↦ Z j.val ω) from
    fun ω ↦ by rw [show B = (B ∩ S₁) ∪ (B ∩ S₂) by rw [← inter_union_distrib_left, hS,
      inter_eq_left.mpr hBS], prod_union (hdisj.mono inter_subset_right inter_subset_right),
      ← prod_attach (B ∩ S₁) (Z · ω), ← prod_attach (B ∩ S₂) (Z · ω)]]
  rw [hindep.integral_fun_comp_mul_comp (AEMeasurable.of_eval fun i ↦ (hmeas i.val (hS ▸
    mem_union_left S₂ i.property)).aemeasurable) (AEMeasurable.of_eval fun j ↦ (hmeas j.val (hS ▸
    mem_union_right S₁ j.property)).aemeasurable) (by fun_prop : Continuous f₁).aestronglyMeasurable
    (by fun_prop : Continuous f₂).aestronglyMeasurable]; exact congrArg₂ (· * ·) (integral_congr_ae
    (ae_of_all _ fun ω ↦ prod_attach (B ∩ S₁) (Z · ω))) (integral_congr_ae (ae_of_all _ fun ω ↦
    prod_attach (B ∩ S₂) (Z · ω)))

theorem complexJointCumulant_eq_zero_of_iIndepFun {γ : Type*} {E : γ → Type*} [DecidableEq ι] [∀ g,
  MeasurableSpace (E g)] {μ : Measure Ω} {S : Finset ι} {ε : ∀ g, Ω → E g} (hε_indep : iIndepFun ε
  μ) (hε_meas : ∀ g, AEMeasurable (ε g) μ) (idx : ι → γ) {f : ∀ i : ι, E (idx i) → ℂ} (hf_meas : ∀ i
  ∈ S, Measurable (f i)) (hsplit : ∃ i ∈ S, ∃ j ∈ S, idx i ≠ idx j) : complexJointCumulant S (fun i
  ω ↦ f i (ε (idx i) ω)) μ = 0 := by
  classical
  obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := hsplit; let S₁ := S.filter fun i ↦ idx i = idx i₀; let S₂ :=
    S.filter fun i ↦ idx i ≠ idx i₀; exact complexJointCumulant_eq_zero_of_indepFun (S₁ := S₁) (S₂
    := S₂) (disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁) ⟨i₀, mem_filter.mpr ⟨hi₀, rfl⟩⟩ ⟨j₀,
    mem_filter.mpr ⟨hj₀, hij.symm⟩⟩ (filter_union_filter_not_eq (fun i ↦ idx i = idx i₀) S) (fun i
    hi ↦ ((hf_meas i hi).comp_aemeasurable (hε_meas (idx i))).aestronglyMeasurable)
    ((iIndepFun.indepFun_set₀ (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂ h₁ : Disjoint {g | g = idx
    i₀} {g | g ≠ idx i₀}) hε_indep hε_meas).comp (Measurable.of_eval fun i : S₁ ↦ (hf_meas i.val
    (mem_filter.mp i.property).1).comp (measurable_pi_apply (⟨idx i.val,
        (mem_filter.mp i.property).2⟩ : {g | g =
    idx i₀}))) (Measurable.of_eval fun j : S₂ ↦ (hf_meas j.val (mem_filter.mp j.property).1).comp
    (measurable_pi_apply (⟨idx j.val, (mem_filter.mp j.property).2⟩ : {g | g ≠ idx i₀}))))

theorem complexJointCumulant_eq_zero_of_const [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure
  μ] {S : Finset ι} (hcard : 2 ≤ S.card) {i₀ : ι} (hi₀ : i₀ ∈ S) (Z : ι → Ω → ℂ) (c : ℂ) (hconst : Z
  i₀ =ᵐ[μ] fun _ ↦ c) : complexJointCumulant S Z μ = 0 := by
  let Z' := Function.update Z i₀ (fun _ ↦ c)
  rw [complexJointCumulant_congr_ae (Z₂ := Z') fun i _ ↦ by
    by_cases h : i = i₀; exacts [by subst h; simpa [Z'] using hconst, by simp [Z', h]]]
  refine ringSetCumulant_eq_zero_of_mul_split (disjoint_singleton_left.mpr (notMem_erase i₀ S))
    (singleton_nonempty i₀) (card_pos.mp (by rw [card_erase_of_mem hi₀]; omega))
    (by rw [singleton_union, insert_erase hi₀]) fun B hBS ⟨x, hx⟩ hB₂ ↦ ?_; have hi₀B : i₀ ∈ B :=
    (mem_singleton.mp (mem_inter.mp hx).2) ▸ (mem_inter.mp hx).1
  have hB_er : B ∩ S.erase i₀ = B.erase i₀ := Finset.ext fun j ↦ by
    simp only [mem_inter, mem_erase]; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, hBS h.2⟩⟩
  rw [inter_eq_right.mpr (singleton_subset_iff.mpr hi₀B), hB_er,
    complexJointMomentSetFun_of_nonempty ⟨i₀, hi₀B⟩, complexJointMomentSetFun_singleton,
    complexJointMomentSetFun_of_nonempty (hB_er ▸ hB₂)]
  simp_rw [show ∀ ω, ∏ i ∈ B, Z' i ω = c * ∏ i ∈ B.erase i₀, Z' i ω from fun _ ↦ by
    rw [← mul_prod_erase B _ hi₀B]; simp [Z'], integral_const_mul]; simp [Z']

theorem complexJointCumulant_update_add_const [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure
  μ] {S : Finset ι} (hcard : 2 ≤ S.card) {i₀ : ι} (hi₀ : i₀ ∈ S) (Z : ι → Ω → ℂ) (W : Ω → ℂ) (c : ℂ)
  (hW : ∀ B ⊆ S, i₀ ∈ B → Integrable (fun ω ↦ W ω * ∏ i ∈ B.erase i₀, Z i ω) μ) (hc : ∀ B ⊆ S,
  (B.erase i₀).Nonempty → Integrable (fun ω ↦ ∏ i ∈ B.erase i₀, Z i ω) μ) : complexJointCumulant S
  (Function.update Z i₀ (fun ω ↦ W ω + c)) μ = complexJointCumulant S (Function.update Z i₀ W) μ :=
  by
  rw [complexJointCumulant_update_add hi₀ Z W (fun _ ↦ c) hW (fun B hBS _ ↦ by
      by_cases hne : (B.erase i₀).Nonempty; · exact (hc B hBS hne).const_mul c
      rw [not_nonempty_iff_eq_empty.mp hne]; simp),
    complexJointCumulant_eq_zero_of_const hcard hi₀ (Function.update Z i₀ (fun _ ↦ c)) c (by simp),
    add_zero]
end ComplexJointCumulant
section IndecomposableAndLeonovShiryaev
variable {α ι R Ω : Type*} [DecidableEq α]
/-- `ν` is **indecomposable** relative to `ρ` if every nonempty `E ⊂ ρ.parts` is crossed by `ν`. -/
def IsIndecomposablePartition {S : Finset α} (ρ ν : Finpartition S) : Prop := ∀ E : Finset (Finset
  α), E ⊂ ρ.parts → E.Nonempty → ∃ B ∈ ν.parts, (B ∩ E.sup id).Nonempty ∧ (B \ E.sup id).Nonempty

theorem isIndecomposablePartition_iff {S : Finset α} (ρ ν : Finpartition S) :
  IsIndecomposablePartition ρ ν ↔ ∀ E : Finset (Finset α), E ⊂ ρ.parts → E.Nonempty → ∃ B ∈ ν.parts,
  (B ∩ E.sup id).Nonempty ∧ (B \ E.sup id).Nonempty := Iff.rfl

/-- Decidability of `IsIndecomposablePartition ρ ν` via quantification over `ρ.parts.powerset`. -/
instance instDecidablePredIsIndecomposablePartition {S : Finset α} (ρ : Finpartition S) :
    DecidablePred (IsIndecomposablePartition ρ) := fun ν ↦
  decidable_of_iff (∀ E ∈ ρ.parts.powerset, E ≠ ρ.parts → E.Nonempty →
      ∃ B ∈ ν.parts, (B ∩ E.sup id).Nonempty ∧ (B \ E.sup id).Nonempty) (by
    rw [isIndecomposablePartition_iff]; exact ⟨fun h E hEss hEne ↦ h E (mem_powerset.mpr
      hEss.subset) hEss.ne hEne, fun h E hE hEne hne ↦ h E (Finset.ssubset_iff_subset_ne.mpr
      ⟨mem_powerset.mp hE, hEne⟩) hne⟩)

/-- The **row-communication simple graph** on `ρ.parts` induced by `ν : Finpartition S`. -/
def partitionRowGraph {S : Finset α} (ρ ν : Finpartition S) : SimpleGraph ρ.parts where
  Adj r₁ r₂ := r₁ ≠ r₂ ∧ ∃ B ∈ ν.parts, (B ∩ r₁.val).Nonempty ∧ (B ∩ r₂.val).Nonempty
  symm := ⟨fun _ _ ⟨hne, B, hB, h₁, h₂⟩ ↦ ⟨hne.symm, B, hB, h₂, h₁⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem partitionRowGraph_adj {S : Finset α} (ρ ν : Finpartition S) (r₁ r₂ :
  ρ.parts) : (partitionRowGraph ρ ν).Adj r₁ r₂ ↔
      r₁ ≠ r₂ ∧ ∃ B ∈ ν.parts, (B ∩ r₁.val).Nonempty ∧ (B ∩
  r₂.val).Nonempty := Iff.rfl

private lemma exists_cross {S : Finset α} {ρ ν : Finpartition S} {E : Finset (Finset α)} (hE : E ⊆
  ρ.parts) {u v : ρ.parts} (h : (partitionRowGraph ρ ν).Reachable u v) (hu : u.val ∈ E)
      (hv : v.val ∉ E)
  : ∃ B ∈ ν.parts, (B ∩ E.sup id).Nonempty ∧ (B \ E.sup id).Nonempty := by
  obtain ⟨w⟩ := h; induction w with
  | nil => exact absurd hu hv
  | @cons u w v hadj _ ih =>
    by_cases hw : w.val ∈ E; · exact ih hw hv
    obtain ⟨_, B, hB, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hadj; exact ⟨B, hB, ⟨x, mem_inter.mpr ⟨(mem_inter.mp
      hx).1, mem_sup.mpr ⟨u.val, hu, (mem_inter.mp hx).2⟩⟩⟩, ⟨y, mem_sdiff.mpr ⟨(mem_inter.mp hy).1,
      fun hyU ↦ by obtain ⟨R, hRE, hyR⟩ := mem_sup.mp hyU; exact hw ((ρ.eq_of_mem_parts w.property
        (hE hRE) (mem_inter.mp hy).2 hyR) ▸ hRE)⟩⟩⟩

theorem isIndecomposablePartition_iff_connected_partitionRowGraph {S : Finset α} (hS : S.Nonempty)
  (ρ ν : Finpartition S) : IsIndecomposablePartition ρ ν ↔ (partitionRowGraph ρ ν).Connected := by
  classical
  have : Nonempty ρ.parts := (ρ.parts_nonempty hS.ne_empty).coe_sort; refine ⟨fun hind ↦
    SimpleGraph.Connected.mk fun r₀ r₁ ↦ ?_, fun hconn E hEss ⟨R₀, hR₀E⟩ ↦ ?_⟩
  · let E := (univ.filter fun r : ρ.parts ↦ (partitionRowGraph ρ ν).Reachable r₀ r).image
      Subtype.val; have hr₀E : r₀.val ∈ E :=
          mem_image.mpr ⟨r₀, mem_filter.mpr ⟨mem_univ _, .refl r₀⟩,
      rfl⟩; by_contra hnot
    have hr₁nE : r₁.val ∉ E := fun h ↦ by
      obtain ⟨r, hr, hEq⟩ := mem_image.mp h; exact hnot ((Subtype.ext hEq) ▸ (mem_filter.mp hr).2)
    obtain ⟨B, hB, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hind E (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun _ hR ↦ by obtain ⟨r, _, rfl⟩ := mem_image.mp hR; exact r.property,
       fun hEq ↦ hr₁nE (hEq.symm ▸ r₁.property)⟩) ⟨r₀.val, hr₀E⟩
    obtain ⟨Rx, hRxE, hxRx⟩ := mem_sup.mp (mem_inter.mp hx).2; obtain ⟨rx, hrx, rfl⟩ := mem_image.mp
      hRxE; have hyS : y ∈ S := ν.le hB (mem_sdiff.mp hy).1; let ry : ρ.parts := ⟨ρ.part y,
      ρ.part_mem.mpr hyS⟩; have hryNotE : ry.val ∉ E := fun h ↦ (mem_sdiff.mp hy).2 (mem_sup.mpr
      ⟨ry.val, h, ρ.mem_part_self.mpr hyS⟩); exact hryNotE (mem_image.mpr ⟨ry, mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hrx).2.trans (SimpleGraph.Adj.reachable ⟨fun hEq ↦ hryNotE (hEq ▸
      hRxE), B, hB, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hxRx⟩⟩, ⟨y, mem_inter.mpr ⟨(mem_sdiff.mp
      hy).1, ρ.mem_part_self.mpr hyS⟩⟩⟩)⟩, rfl⟩)
  · obtain ⟨R₁, hR₁ρ, hR₁nE⟩ := exists_of_ssubset hEss; exact exists_cross hEss.subset (hconn ⟨R₀,
      hEss.subset hR₀E⟩ ⟨R₁, hR₁ρ⟩) hR₀E hR₁nE

private def reachSetoid {β : Type*} (S : Finset α) (G : SimpleGraph β) (f : ∀ x, x ∈ S → β) :
    Setoid α where
  r x y := if hx : x ∈ S then if hy : y ∈ S then G.Reachable (f x hx) (f y hy) else False else y ∉ S
  iseqv :=
    { refl := fun _ ↦ by split_ifs <;> first | exact SimpleGraph.Reachable.refl _ | assumption
      symm := fun h ↦ by
        split_ifs at h ⊢; all_goals first | exact h.symm | assumption | contradiction
      trans := fun h₁ h₂ ↦ by
        split_ifs at h₁ h₂ ⊢; all_goals first | exact h₁.trans h₂ | exact h₂ }

/-- The **join partition** `ρ ∨ ν : Finpartition S` from components of `partitionRowGraph ρ ν`. -/
noncomputable def finpartitionJoin {S : Finset α} (ρ ν : Finpartition S) : Finpartition S := by
  classical exact Finpartition.ofSetSetoid (reachSetoid S (partitionRowGraph ρ ν) fun x hx ↦
    ⟨ρ.part x, ρ.part_mem.mpr hx⟩) S

private lemma join_part_iff {S : Finset α} (ρ ν : Finpartition S) {x y : α} (hx : x ∈ S) (hy : y ∈
  S) : y ∈ (finpartitionJoin ρ ν).part x ↔ (partitionRowGraph ρ ν).Reachable ⟨ρ.part x,
  ρ.part_mem.mpr hx⟩ ⟨ρ.part y, ρ.part_mem.mpr hy⟩ := by
  classical simp [finpartitionJoin, reachSetoid, Finpartition.mem_part_ofSetSetoid_iff_rel, hx, hy]

theorem le_finpartitionJoin_left {S : Finset α} (ρ ν : Finpartition S) : ρ ≤ finpartitionJoin ρ ν :=
  fun R hR ↦ by
  obtain ⟨x, hxR⟩ := ρ.nonempty_of_mem_parts hR; have hxS : x ∈ S := ρ.le hR hxR; refine
    ⟨(finpartitionJoin ρ ν).part x, (finpartitionJoin ρ ν).part_mem.mpr hxS, fun y hyR ↦ ?_⟩; have
    hyS : y ∈ S := ρ.le hR hyR; rw [join_part_iff ρ ν hxS hyS, show (⟨ρ.part x, ρ.part_mem.mpr hxS⟩
    : ρ.parts) = ⟨ρ.part y, ρ.part_mem.mpr hyS⟩ from Subtype.ext ((ρ.part_eq_of_mem hR hxR).trans
    (ρ.part_eq_of_mem hR hyR).symm)]

theorem le_finpartitionJoin_right {S : Finset α} (ρ ν : Finpartition S) : ν ≤ finpartitionJoin ρ ν
  := fun B hB ↦ by
  obtain ⟨x, hxB⟩ := ν.nonempty_of_mem_parts hB; have hxS : x ∈ S := ν.le hB hxB; refine
    ⟨(finpartitionJoin ρ ν).part x, (finpartitionJoin ρ ν).part_mem.mpr hxS, fun y hyB ↦ ?_⟩; have
    hyS : y ∈ S := ν.le hB hyB; rw [join_part_iff ρ ν hxS hyS]; by_cases hEq : (⟨ρ.part x,
    ρ.part_mem.mpr hxS⟩ : ρ.parts) = ⟨ρ.part y, ρ.part_mem.mpr hyS⟩
  · rw [hEq]
  · exact SimpleGraph.Adj.reachable ⟨hEq, B, hB, ⟨x, mem_inter.mpr ⟨hxB, ρ.mem_part_self.mpr hxS⟩⟩,
      ⟨y, mem_inter.mpr ⟨hyB, ρ.mem_part_self.mpr hyS⟩⟩⟩

theorem finpartitionJoin_le {S : Finset α} {ρ ν σ : Finpartition S} (hρ : ρ ≤ σ) (hν : ν ≤ σ) :
  finpartitionJoin ρ ν ≤ σ := fun C hC ↦ by
  obtain ⟨x, hxC⟩ := (finpartitionJoin ρ ν).nonempty_of_mem_parts hC; have hxS : x ∈ S :=
    (finpartitionJoin ρ ν).le hC hxC; refine ⟨σ.part x, σ.part_mem.mpr hxS, fun y hyC ↦ ?_⟩; have
    hyS : y ∈ S := (finpartitionJoin ρ ν).le hC hyC; have hreach := (join_part_iff ρ ν hxS hyS).mp
    (((finpartitionJoin ρ ν).part_eq_of_mem hC hxC).symm ▸ hyC)
  have hrow : ∀ {u v : ρ.parts}, (partitionRowGraph ρ ν).Reachable u v → ∀ a ∈ u.val, ∀ b ∈ v.val,
    σ.part a = σ.part b := by
    intro u v ⟨w⟩; induction w with
    | @nil u =>
      intro a ha b hb; obtain ⟨D, hD, huD⟩ :=
          hρ u.property; exact (σ.part_eq_of_mem hD (huD ha)).trans
        (σ.part_eq_of_mem hD (huD hb)).symm
    | @cons u w v hadj _ ih =>
      intro a ha b hb; obtain ⟨_, B, hB, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hadj; obtain ⟨D₁, hD₁, huD₁⟩ := hρ
        u.property; obtain ⟨D₂, hD₂, hBD₂⟩ := hν hB; exact (((σ.part_eq_of_mem hD₁ (huD₁ ha)).trans
        (σ.part_eq_of_mem hD₁ (huD₁ (mem_inter.mp hp).2)).symm).trans ((σ.part_eq_of_mem hD₂ (hBD₂
        (mem_inter.mp hp).1)).trans (σ.part_eq_of_mem hD₂ (hBD₂ (mem_inter.mp hq).1)).symm)).trans
        (ih q (mem_inter.mp hq).2 b hb)
  exact (hrow hreach x (ρ.mem_part_self.mpr hxS) y (ρ.mem_part_self.mpr hyS)) ▸ σ.mem_part_self.mpr
    hyS

theorem isLUB_finpartitionJoin {S : Finset α} (ρ ν : Finpartition S) : IsLUB {ρ, ν}
  (finpartitionJoin ρ ν) := ⟨fun _ hx ↦ hx.elim (· ▸ le_finpartitionJoin_left ρ ν) (fun h ↦
  (Set.mem_singleton_iff.mp h) ▸ le_finpartitionJoin_right ρ ν), fun _ hσ ↦ finpartitionJoin_le (hσ
  (Set.mem_insert _ _)) (hσ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

theorem isIndecomposablePartition_iff_finpartitionJoin_eq_top {S : Finset α} (ρ ν : Finpartition S)
  : IsIndecomposablePartition ρ ν ↔ finpartitionJoin ρ ν = ⊤ := by
  by_cases hS : S.Nonempty
  · rw [isIndecomposablePartition_iff_connected_partitionRowGraph hS]; refine ⟨fun hconn ↦
      le_antisymm le_top fun C hC ↦ ?_, fun htop ↦ ?_⟩
    · obtain ⟨x, hxS⟩ := hS; obtain rfl : C = S := mem_singleton.mp (Finpartition.parts_top_subset S
        hC); exact ⟨(finpartitionJoin ρ ν).part x, (finpartitionJoin ρ ν).part_mem.mpr hxS, fun y
        hyS ↦ (join_part_iff ρ ν hxS hyS).mpr (hconn ⟨ρ.part x, ρ.part_mem.mpr hxS⟩ ⟨ρ.part y,
        ρ.part_mem.mpr hyS⟩)⟩
    · have : Nonempty ρ.parts := (ρ.parts_nonempty hS.ne_empty).coe_sort; refine
        SimpleGraph.Connected.mk fun r₁ r₂ ↦ ?_; obtain ⟨x, hxr₁⟩ :=
            ρ.nonempty_of_mem_parts r₁.property;
        obtain ⟨y, hyr₂⟩ := ρ.nonempty_of_mem_parts r₂.property; have hxS : x ∈ S :=
            ρ.le r₁.property hxr₁; have
        hyS : y ∈ S := ρ.le r₂.property hyr₂; have hreach := (join_part_iff ρ ν hxS hyS).mp
        (by rw [htop, Finpartition.part_top hxS]; exact hyS); rwa [show (⟨ρ.part x, ρ.part_mem.mpr
        hxS⟩ : ρ.parts) = r₁ from Subtype.ext (ρ.part_eq_of_mem r₁.property hxr₁), show (⟨ρ.part y,
        ρ.part_mem.mpr hyS⟩ : ρ.parts) =
            r₂ from Subtype.ext (ρ.part_eq_of_mem r₂.property hyr₂)] at hreach
  · obtain rfl : S = ∅ := not_nonempty_iff_eq_empty.mp hS; exact ⟨fun _ ↦ (fp_emp _).trans (fp_emp
      ⊤).symm, fun _ E hEss hEne ↦ absurd (subset_empty.mp ((Finpartition.parts_eq_empty_iff.mpr rfl
      : ρ.parts = ∅) ▸ hEss.subset)) hEne.ne_empty⟩

theorem isIndecomposablePartition_iff_forall_le_eq_top {S : Finset α} (ρ ν : Finpartition S) :
  IsIndecomposablePartition ρ ν ↔ ∀ σ : Finpartition S, ρ ≤ σ → ν ≤ σ → σ = ⊤ := by
  rw [isIndecomposablePartition_iff_finpartitionJoin_eq_top]; exact ⟨fun h _ hρ hν ↦ le_antisymm
    le_top (h ▸ finpartitionJoin_le hρ hν), fun h ↦ h _ (le_finpartitionJoin_left ρ ν)
    (le_finpartitionJoin_right ρ ν)⟩

theorem isIndecomposablePartition_iff_isLUB_top {S : Finset α} (ρ ν : Finpartition S) :
  IsIndecomposablePartition ρ ν ↔ IsLUB {ρ, ν} (⊤ : Finpartition S) := by
  rw [isIndecomposablePartition_iff_finpartitionJoin_eq_top]; exact ⟨fun h ↦ h ▸
    isLUB_finpartitionJoin ρ ν, fun h ↦ (isLUB_finpartitionJoin ρ ν).unique h⟩

private lemma sum_indec_congr [AddCommMonoid R] {S₁ S₂ : Finset α} (hS : S₁ = S₂) {ρ₁ :
    Finpartition S₁} {ρ₂ : Finpartition S₂} (hρ : ρ₁.parts = ρ₂.parts) (g : Finset (Finset α) → R) :
    ∑ ν ∈ univ.filter (IsIndecomposablePartition ρ₁), g ν.parts = ∑ ν ∈ univ.filter
    (IsIndecomposablePartition ρ₂), g ν.parts := by subst hS; obtain rfl := Finpartition.ext hρ; rfl

private abbrev IndecSub {S : Finset α} (ρ : Finpartition S) {F : Finset (Finset α)} (hF : F ⊆
  ρ.parts) := { ν : Finpartition (F.sup id) // IsIndecomposablePartition (ρ.ofSubset hF rfl) ν }

private lemma sup_disj {S : Finset α} (ρ : Finpartition S) {E F₁ F₂ : Finset (Finset α)} (hE : E ⊆
  ρ.parts) (h₁ : F₁ ⊆ E) (h₂ : F₂ ⊆ E) (hd : Disjoint F₁ F₂) : Disjoint (F₁.sup id) (F₂.sup id) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
  obtain ⟨R₁, hR₁, hx₁⟩ := mem_sup.mp hx₁; obtain ⟨R₂, hR₂, hx₂⟩ := mem_sup.mp hx₂; exact
    disjoint_left.mp (ρ.disjoint (hE (h₁ hR₁)) (hE (h₂ hR₂)) fun hEq ↦ disjoint_left.mp hd hR₁ (hEq
    ▸ hR₂)) hx₁ hx₂

private noncomputable def decompFwd {S : Finset α} (ρ : Finpartition S) {E : Finset (Finset α)}
    (hE : E ⊆ ρ.parts) : (τ : Finpartition E) × ((F : τ.parts) →
        IndecSub ρ ((τ.le F.property).trans hE)) →
    Finpartition (E.sup id) := fun ⟨τ, νf⟩ ↦
  let hdisj : τ.parts.SupIndep (fun F ↦ F.sup id) := supIndep_iff_pairwiseDisjoint.mpr fun F₁ h₁ F₂
    h₂ hne ↦ sup_disj ρ hE (τ.le h₁) (τ.le h₂) (τ.disjoint h₁ h₂ hne)
  (Finpartition.combine (fun F : τ.parts ↦ (νf F).val) hdisj.attach).copy (by
    rw [sup_attach (f := fun F : Finset (Finset α) ↦ F.sup id), ← sup_biUnion, ← sup_eq_biUnion]
    change (τ.parts.sup id).sup id = E.sup id; rw [τ.sup_parts])

private lemma mem_decompFwd {S : Finset α} {ρ : Finpartition S} {E : Finset (Finset α)} (hE : E ⊆
  ρ.parts) {τ : Finpartition E} {νf : (F : τ.parts) →
      IndecSub ρ ((τ.le F.property).trans hE)} {B : Finset
  α} : B ∈ (decompFwd ρ hE ⟨τ, νf⟩).parts ↔
      ∃ F, ∃ hF : F ∈ τ.parts, B ∈ (νf ⟨F, hF⟩).val.parts := by
  simp [decompFwd, Finpartition.combine_parts]

private lemma decompFwd_bijective {S : Finset α} (ρ : Finpartition S) {E : Finset (Finset α)} (hE :
  E ⊆ ρ.parts) : Function.Bijective (decompFwd ρ hE) := by
  classical
  refine ⟨fun ⟨τ₁, νf₁⟩ ⟨τ₂, νf₂⟩ hEq ↦ ?_, fun ν ↦ ?_⟩
  · have hle {τa τb : Finpartition E} {νa : (F : τa.parts) →
      IndecSub ρ ((τa.le F.property).trans hE)} {νb
      : (G : τb.parts) →
          IndecSub ρ ((τb.le G.property).trans hE)} (h : decompFwd ρ hE ⟨τa, νa⟩ = decompFwd
      ρ hE ⟨τb, νb⟩) : τa ≤ τb := fun F hF ↦ by
      obtain ⟨R₀, hR₀F⟩ := τa.nonempty_of_mem_parts hF; have hR₀E : R₀ ∈ E := τa.le hF hR₀F; let G₀
        := τb.part R₀; have hG₀ : G₀ ∈ τb.parts := τb.part_mem.mpr hR₀E; refine ⟨G₀, hG₀, ?_⟩;
        by_contra hnot; obtain ⟨B, hB, ⟨x, hx⟩, ⟨y, hy⟩⟩ := (νa ⟨F, hF⟩).property (F ∩ G₀)
        (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hI ↦ hnot (inter_eq_left.mp hI)⟩)
        ⟨R₀, mem_inter.mpr ⟨hR₀F, τb.mem_part_self.mpr hR₀E⟩⟩; obtain ⟨G', hG', hBG'⟩ :=
        (mem_decompFwd hE).mp (h ▸ (mem_decompFwd hE).mpr ⟨F, hF, hB⟩ : B ∈ (decompFwd ρ hE ⟨τb,
        νb⟩).parts); obtain rfl : G' = G₀ := by_contra fun hne ↦ disjoint_left.mp (sup_disj ρ hE
        (τb.le hG') (τb.le hG₀) (τb.disjoint hG' hG₀ hne)) ((νb ⟨G', hG'⟩).val.le hBG' (mem_inter.mp
        hx).1) (sup_mono (f := (id : Finset α → Finset α)) inter_subset_right (mem_inter.mp hx).2);
        obtain ⟨R₁, hR₁F, hyR₁⟩ := mem_sup.mp ((νa ⟨F, hF⟩).val.le hB (mem_sdiff.mp hy).1); obtain
        ⟨R₂, hR₂G, hyR₂⟩ :=
            mem_sup.mp ((νb ⟨_, hG'⟩).val.le hBG' (mem_sdiff.mp hy).1); obtain rfl :=
        ρ.eq_of_mem_parts (hE (τa.le hF hR₁F)) (hE (τb.le hG' hR₂G)) hyR₁ hyR₂; exact (mem_sdiff.mp
        hy).2 (mem_sup.mpr ⟨R₁, mem_inter.mpr ⟨hR₁F, hR₂G⟩, hyR₁⟩)
    obtain rfl : τ₁ = τ₂ := le_antisymm (hle hEq) (hle hEq.symm); refine Sigma.ext rfl (heq_of_eq
      (funext fun F ↦ Subtype.ext (Finpartition.ext (Finset.ext fun B ↦ ?_))))
    have hmem (νf : (G : τ₁.parts) →
        IndecSub ρ ((τ₁.le G.property).trans hE)) : B ∈ (νf F).val.parts ↔ B ∈
      (decompFwd ρ hE ⟨τ₁, νf⟩).parts ∧ B ⊆ F.val.sup id := by
      rw [mem_decompFwd]; refine ⟨fun hB ↦ ⟨⟨F.val, F.property, hB⟩,
          (νf F).val.le hB⟩, fun ⟨⟨G, hG, hBG⟩, hBF⟩
        ↦ ?_⟩; obtain rfl : G = F.val := by_contra fun hne ↦ ((νf ⟨G, hG⟩).val.nonempty_of_mem_parts
        hBG).ne_empty (subset_empty.mp (disjoint_iff_inter_eq_empty.mp (sup_disj ρ hE (τ₁.le hG)
        (τ₁.le F.property) (τ₁.disjoint hG F.property hne)) ▸ subset_inter
            ((νf ⟨G, hG⟩).val.le hBG) hBF)); exact
        hBG
    rw [hmem νf₁, hmem νf₂, hEq]
  · set ρ₀ := ρ.ofSubset hE rfl; let τ : Finpartition E := Finpartition.ofSetSetoid (reachSetoid E
      (partitionRowGraph ρ₀ ν) fun R hR ↦ ⟨R, hR⟩) E
    have hτ_mem {F} (hF : F ∈ τ.parts) {r₁ r₂ : ρ₀.parts} (h₁ : r₁.val ∈ F) : r₂.val ∈ F ↔
      (partitionRowGraph ρ₀ ν).Reachable r₁ r₂ := by
      have hr₁E : r₁.val ∈ E := r₁.property; have hr₂E : r₂.val ∈ E :=
          r₂.property; rw [← τ.part_eq_of_mem hF h₁];
        simp [τ, reachSetoid, Finpartition.mem_part_ofSetSetoid_iff_rel, hr₁E, hr₂E]
    have hB_in_F {B} (hB : B ∈ ν.parts) {F} (hF : F ∈ τ.parts) (hm : (B ∩ F.sup id).Nonempty) : B ⊆
      F.sup id := fun y hyB ↦ by
      obtain ⟨x, hx⟩ := hm; obtain ⟨Rx, hRxF, hxRx⟩ := mem_sup.mp (mem_inter.mp hx).2; obtain ⟨Ry,
        hRyE, hyRy⟩ := mem_sup.mp (ν.le hB hyB); refine mem_sup.mpr ⟨Ry, (hτ_mem (r₁ := ⟨Rx, τ.le hF
        hRxF⟩) (r₂ := ⟨Ry, hRyE⟩) hF hRxF).mpr ?_, hyRy⟩
      by_cases hEq : (⟨Rx, τ.le hF hRxF⟩ : ρ₀.parts) = ⟨Ry, hRyE⟩; · rw [hEq]
      exact SimpleGraph.Adj.reachable ⟨hEq, B, hB, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hxRx⟩⟩,
        ⟨y, mem_inter.mpr ⟨hyB, hyRy⟩⟩⟩
    let νf : (F : τ.parts) → IndecSub ρ ((τ.le F.property).trans hE) :=
        fun F ↦ ⟨ν.ofSubset (filter_subset
      (· ⊆ F.val.sup id) ν.parts) (Finset.ext fun x ↦
        ⟨fun hx ↦ by obtain ⟨B, hB, hxB⟩ := mem_sup.mp hx; exact (mem_filter.mp hB).2 hxB,
         fun hxF ↦ by
          have hxU : x ∈ E.sup id := (sup_mono (f := id) (τ.le F.property)) hxF
          exact mem_sup.mpr ⟨ν.part x, mem_filter.mpr ⟨ν.part_mem.mpr hxU, hB_in_F (ν.part_mem.mpr
            hxU) F.property ⟨x, mem_inter.mpr ⟨ν.mem_part_self.mpr hxU, hxF⟩⟩⟩,
                ν.mem_part_self.mpr hxU⟩⟩),
       fun E' hE'ss ⟨R₀, hR₀⟩ ↦ by
        rw [Finpartition.ofSubset_parts] at hE'ss; obtain ⟨R₁, hR₁F, hR₁nE'⟩ := exists_of_ssubset
          hE'ss; obtain ⟨B, hB, ⟨x, hx⟩, h2⟩ := exists_cross (show E' ⊆ ρ₀.parts from
          hE'ss.subset.trans (τ.le F.property)) ((hτ_mem (r₁ :=
              ⟨R₀, τ.le F.property (hE'ss.subset hR₀)⟩) (r₂ :=
          ⟨R₁, τ.le F.property hR₁F⟩) F.property (hE'ss.subset hR₀)).mp hR₁F) hR₀ hR₁nE'
        exact ⟨B, mem_filter.mpr ⟨hB, hB_in_F hB F.property ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1,
          sup_mono (f := id) hE'ss.subset (mem_inter.mp hx).2⟩⟩⟩, ⟨x, hx⟩, h2⟩⟩
    refine ⟨⟨τ, νf⟩, Finpartition.ext (Finset.ext fun B ↦ ?_)⟩; simp only [mem_decompFwd, νf,
      Finpartition.ofSubset_parts, mem_filter]; refine ⟨fun ⟨_, _, hB, _⟩ ↦ hB, fun hB ↦ ?_⟩; obtain
      ⟨x, hxB⟩ := ν.nonempty_of_mem_parts hB; obtain ⟨R, hRE, hxR⟩ := mem_sup.mp (ν.le hB hxB);
      exact ⟨τ.part R, τ.part_mem.mpr hRE, hB, hB_in_F hB (τ.part_mem.mpr hRE) ⟨x, mem_inter.mpr
      ⟨hxB, mem_sup.mpr ⟨R, τ.mem_part_self.mpr hRE, hxR⟩⟩⟩⟩

/-- **Ring-level Leonov–Shiryaev theorem** (block-set form). -/
theorem ringSetCumulant_rowAgg_eq_sum_indecomposable [CommRing R] {S : Finset α} (hS : S.Nonempty)
  (ρ : Finpartition S) (ψ : Finset α → R) : ringSetCumulant ρ.parts (fun E ↦ if E = ∅ then 1 else ψ
  (E.sup id)) = ∑ ν ∈ univ.filter (IsIndecomposablePartition ρ), ∏ B ∈ ν.parts, ringSetCumulant B ψ
  := by
  classical
  let Λ : Finset (Finset α) → R := fun E ↦ if hE : E ⊆ ρ.parts then ∑ ν ∈ univ.filter
    (IsIndecomposablePartition (ρ.ofSubset hE rfl)), ∏ B ∈ ν.parts, ringSetCumulant B ψ else 0; rw
    [← show Λ ρ.parts = _ from (dite_eq_left Subset.rfl).trans (sum_indec_congr ρ.sup_parts
    (Finpartition.ofSubset_parts _ _ _) fun P ↦ ∏ B ∈ P, ringSetCumulant B ψ)]; refine
    ringSetCumulant_eq_of_forall_eq_sum_finpartition_prod (fun E hE ⟨R₀, hR₀E⟩ ↦ ?_) Subset.rfl
    (ρ.parts_nonempty hS.ne_empty); obtain ⟨x₀, hx₀⟩ := ρ.nonempty_of_mem_parts (hE hR₀E); change
    (if E = ∅ then 1 else ψ (E.sup id)) = ∑ τ : Finpartition E, ∏ F ∈ τ.parts, Λ F; rw [ite_eq_right
    (Finset.Nonempty.ne_empty ⟨R₀, hR₀E⟩), eq_sum_finpartition_prod_ringSetCumulant ⟨x₀, mem_sup.mpr
    ⟨R₀, hR₀E, hx₀⟩⟩ ψ, ← Fintype.sum_bijective (decompFwd ρ hE) (decompFwd_bijective ρ hE) _ _ fun
    _ ↦ rfl, Fintype.sum_sigma]; refine sum_congr rfl fun τ _ ↦ ?_
  rw [sum_congr rfl fun νf _ ↦ show ∏ B ∈ (decompFwd ρ hE ⟨τ, νf⟩).parts, ringSetCumulant B ψ = ∏ F
    : τ.parts, ∏ B ∈ (νf F).val.parts, ringSetCumulant B ψ by
      simp only [decompFwd, Finpartition.copy_parts, Finpartition.combine_parts]; rw [prod_biUnion
        fun F₁ _ F₂ _ hne ↦ disjoint_left.mpr fun B h₁ h₂ ↦ ((νf F₁).val.nonempty_of_mem_parts
        h₁).ne_empty (subset_empty.mp (disjoint_iff_inter_eq_empty.mp (sup_disj ρ hE
            (τ.le F₁.property)
        (τ.le F₂.property) (τ.disjoint F₁.property F₂.property
            (Subtype.coe_ne_coe.mpr hne))) ▸ subset_inter ((νf
        F₁).val.le h₁) ((νf F₂).val.le h₂))), univ_eq_attach],
    ← prod_coe_sort τ.parts Λ, prod_congr rfl fun F _ ↦ show Λ F.val = ∑ ν : IndecSub ρ ((τ.le
      F.property).trans hE), ∏ B ∈ ν.val.parts, ringSetCumulant B ψ by
      dsimp only [Λ]; rw [dite_eq_left ((τ.le F.property).trans hE), ← sum_coe_sort]
      exact (Fintype.sum_bijective (fun ν : IndecSub ρ ((τ.le F.property).trans hE) ↦
          (⟨ν.val, mem_filter.mpr
        ⟨mem_univ _, ν.property⟩⟩ : univ.filter (IsIndecomposablePartition (ρ.ofSubset
            ((τ.le F.property).trans
        hE) rfl)))) ⟨fun _ _ h ↦ Subtype.ext (congrArg (·.val) h), fun x ↦ ⟨⟨x.val, (mem_filter.mp
        x.property).2⟩, rfl⟩⟩ _ _ fun _ ↦ rfl).symm]
  exact (Fintype.prod_sum fun F : τ.parts ↦ fun ν : IndecSub ρ ((τ.le F.property).trans hE) ↦ ∏ B ∈
    ν.val.parts, ringSetCumulant B ψ).symm

/-- Construct the `Finpartition` of `Finset.univ.biUnion R` into pairwise disjoint nonempty rows. -/
def rowFinpartition [Fintype ι] (R : ι → Finset α) (hdisj : Pairwise fun a b ↦ Disjoint (R a) (R b))
    (hne : ∀ a, (R a).Nonempty) : Finpartition (univ.biUnion R) where
  parts := univ.image R
  supIndep := supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hneq ↦ by
    obtain ⟨a₁, _, rfl⟩ := mem_image.mp h₁; obtain ⟨a₂, _, rfl⟩ := mem_image.mp h₂; exact hdisj fun
      h ↦ hneq (congrArg R h)
  sup_parts := by rw [sup_image, Function.id_comp, sup_eq_biUnion]
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, mem_univ, true_and]; rintro ⟨a, ha⟩; exact (hne a).ne_empty
      ha

@[simp, grind =] theorem rowFinpartition_parts [Fintype ι] (R : ι → Finset α)
    (hdisj : Pairwise fun a b ↦ Disjoint (R a) (R b)) (hne : ∀ a, (R a).Nonempty) :
    (rowFinpartition R hdisj hne).parts = univ.image R := by rfl

theorem ringSetCumulant_biUnion_eq_sum_indecomposable [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [CommRing R] (rows : ι → Finset α) (hdisj : Pairwise fun a b ↦ Disjoint (rows a) (rows b)) (hne :
  ∀ a, (rows a).Nonempty) (ψ : Finset α → R) : ringSetCumulant (univ : Finset ι) (fun E ↦ if E = ∅
  then 1 else ψ (E.biUnion rows)) = ∑ ν ∈ univ.filter (IsIndecomposablePartition (rowFinpartition
  rows hdisj hne)), ∏ B ∈ ν.parts, ringSetCumulant B ψ := by
  have hS : (univ.biUnion rows).Nonempty :=
    let ⟨a₀⟩ := ‹Nonempty ι›; let ⟨x, hx⟩ := hne a₀; ⟨x, mem_biUnion.mpr ⟨a₀, mem_univ a₀, hx⟩⟩
  let emb : ι ↪ Finset α := ⟨rows, fun a b hEq ↦ by_contra fun hab ↦ (hne a).ne_empty
    (disjoint_iff_inter_eq_empty.mp (hdisj hab) ▸ by rw [hEq, inter_self])⟩
  rw [← ringSetCumulant_rowAgg_eq_sum_indecomposable hS (rowFinpartition rows hdisj hne) ψ, ← show
    (univ : Finset ι).map emb = (rowFinpartition rows hdisj hne).parts by
      ext A; simp only [mem_map, mem_univ, true_and, rowFinpartition_parts, mem_image]; rfl,
    ringSetCumulant_map]; refine ringSetCumulant_congr fun E _ hEne ↦ ?_
  rw [ite_eq_right hEne.map.ne_empty, ite_eq_right hEne.ne_empty, sup_map, Function.id_comp,
    sup_eq_biUnion]; rfl

private def rectRows (r m : ℕ) (a : Fin r) : Finset (Fin r × Fin m) := univ.map ⟨fun j ↦ (a, j), fun
  _ _ h ↦ (Prod.mk.inj h).2⟩

private lemma rectRows_disj (r m : ℕ) : Pairwise fun a b : Fin r ↦ Disjoint (rectRows r m a)
  (rectRows r m b) := fun _ _ hab ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ by
  obtain ⟨_, _, rfl⟩ := mem_map.mp h₁; obtain ⟨_, _, hEq⟩ := mem_map.mp h₂; exact hab (Prod.mk.inj
    hEq).1.symm

private lemma rectRows_cov (r m : ℕ) :
    univ.biUnion (rectRows r m) = (univ : Finset (Fin r × Fin m)) := by
  ext ⟨a, j⟩; simp only [rectRows, mem_biUnion, mem_univ, mem_map, true_and, iff_true]
  exact ⟨a, j, rfl⟩

/-- Rectangular row partition of `Fin r × Fin m` into `r` rows of width `m ≥ 1`. -/
def rectRowFinpartition (r m : ℕ) (hm : 0 < m) : Finpartition (univ : Finset (Fin r × Fin m)) :=
  (rowFinpartition (rectRows r m) (rectRows_disj r m) fun a ↦ ⟨(a, ⟨0, hm⟩), mem_map.mpr ⟨⟨0, hm⟩,
  mem_univ _, rfl⟩⟩).copy (rectRows_cov r m)

@[simp, grind =] theorem rectRowFinpartition_parts (r m : ℕ) (hm : 0 < m) :
    (rectRowFinpartition r m hm).parts = univ.image (fun a : Fin r ↦
      (univ : Finset (Fin m)).map ⟨fun j ↦ (a, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by rfl

theorem integrable_prod_rowProd [Fintype ι] [MeasurableSpace Ω] {rows : ι → Finset α} (hdisj :
  Pairwise fun a b ↦ Disjoint (rows a) (rows b)) (hne : ∀ a, (rows a).Nonempty) {Z : α → Ω → ℂ} {μ :
  Measure Ω} (hZ : ∀ B ⊆ univ.biUnion rows, B.Nonempty → Integrable (fun ω ↦ ∏ u ∈ B, Z u ω) μ) {E :
  Finset ι} (hE : E.Nonempty) : Integrable (fun ω ↦ ∏ a ∈ E, ∏ u ∈ rows a, Z u ω) μ := by
  simp_rw [show ∀ ω, ∏ a ∈ E, ∏ u ∈ rows a, Z u ω = ∏ u ∈ E.biUnion rows, Z u ω from fun _ ↦
    (prod_biUnion fun _ _ _ _ hab ↦ hdisj hab).symm]; obtain ⟨a₀, ha₀⟩ := hE; obtain ⟨u₀, hu₀⟩ :=
    hne a₀; exact hZ _ (biUnion_subset_biUnion_of_subset_left rows (subset_univ E)) ⟨u₀,
    mem_biUnion.mpr ⟨a₀, ha₀, hu₀⟩⟩

/-- **Leonov–Shiryaev product-cumulant identity for complex random variables**. -/
theorem complexJointCumulant_prod_eq_sum_indecomposable [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] (rows : ι → Finset α) (hdisj : Pairwise fun a b ↦ Disjoint (rows a) (rows b))
  (hne : ∀ a, (rows a).Nonempty) (Z : α → Ω → ℂ) (μ : Measure Ω) : complexJointCumulant (univ :
  Finset ι) (fun a ω ↦ ∏ u ∈ rows a, Z u ω) μ = ∑ ν ∈ univ.filter (IsIndecomposablePartition
  (rowFinpartition rows hdisj hne)), ∏ B ∈ ν.parts, complexJointCumulant B Z μ := by
  simp_rw [complexJointCumulant_def]; rw [← ringSetCumulant_biUnion_eq_sum_indecomposable rows hdisj
    hne (complexJointMomentSetFun Z μ)]; refine ringSetCumulant_congr fun E _ ⟨a₀, ha₀⟩ ↦ ?_; obtain
    ⟨u₀, hu₀⟩ := hne a₀; rw [ite_eq_right (Finset.Nonempty.ne_empty ⟨a₀, ha₀⟩),
    complexJointMomentSetFun_of_nonempty ⟨a₀, ha₀⟩, complexJointMomentSetFun_of_nonempty ⟨u₀,
    mem_biUnion.mpr ⟨a₀, ha₀, hu₀⟩⟩]; exact integral_congr_ae (ae_of_all _ fun _ ↦ (prod_biUnion fun
    _ _ _ _ h ↦ hdisj h).symm)

/-- **Leonov–Shiryaev product-cumulant identity for real random variables** (`jointCumulant`). -/
theorem jointCumulant_prod_eq_sum_indecomposable [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] (rows : ι → Finset α) (hdisj : Pairwise fun a b ↦ Disjoint (rows a) (rows b))
  (hne : ∀ a, (rows a).Nonempty) (X : α → Ω → ℝ) (μ : Measure Ω) : jointCumulant (univ : Finset ι)
  (fun a ω ↦ ∏ u ∈ rows a, X u ω) μ = ∑ ν ∈ univ.filter (IsIndecomposablePartition (rowFinpartition
  rows hdisj hne)), ∏ B ∈ ν.parts, jointCumulant B X μ := by
  apply Complex.ofReal_injective; rw [← complexJointCumulant_ofReal_eq_jointCumulant,
    Complex.ofReal_sum]; simp_rw [Complex.ofReal_prod, ←
    complexJointCumulant_ofReal_eq_jointCumulant]; exact
    complexJointCumulant_prod_eq_sum_indecomposable rows hdisj hne (fun u ω ↦ (X u ω : ℂ)) μ

theorem complexJointCumulant_prod_fin_eq_sum_indecomposable [MeasurableSpace Ω] {r m : ℕ} (hr : 0 <
  r) (hm : 0 < m) (Z : Fin r × Fin m → Ω → ℂ) (μ : Measure Ω) : complexJointCumulant (univ : Finset
  (Fin r)) (fun a ω ↦ ∏ j : Fin m, Z (a, j) ω) μ = ∑ ν ∈ univ.filter (IsIndecomposablePartition
  (rectRowFinpartition r m hm)), ∏ B ∈ ν.parts, complexJointCumulant B Z μ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩; have hne : ∀ a, (rectRows r m a).Nonempty := fun a ↦ ⟨(a,
    ⟨0, hm⟩), mem_map.mpr ⟨⟨0, hm⟩, mem_univ _, rfl⟩⟩
  rw [show (fun a ω ↦ ∏ j : Fin m, Z (a, j) ω) = fun a ω ↦ ∏ u ∈ rectRows r m a, Z u ω by
    ext a ω; simp only [rectRows, prod_map]; rfl,
    complexJointCumulant_prod_eq_sum_indecomposable (rectRows r m) (rectRows_disj r m) hne Z μ]
  exact sum_indec_congr (rectRows_cov r m) rfl fun P ↦ ∏ B ∈ P, complexJointCumulant B Z μ

theorem jointCumulant_prod_fin_eq_sum_indecomposable [MeasurableSpace Ω] {r m : ℕ} (hr : 0 < r) (hm
  : 0 < m) (X : Fin r × Fin m → Ω → ℝ) (μ : Measure Ω) : jointCumulant (univ : Finset (Fin r)) (fun
  a ω ↦ ∏ j : Fin m, X (a, j) ω) μ = ∑ ν ∈ univ.filter (IsIndecomposablePartition
  (rectRowFinpartition r m hm)), ∏ B ∈ ν.parts, jointCumulant B X μ := by
  apply Complex.ofReal_injective; rw [← complexJointCumulant_ofReal_eq_jointCumulant,
    Complex.ofReal_sum]; simp_rw [Complex.ofReal_prod, ←
    complexJointCumulant_ofReal_eq_jointCumulant]; exact
    complexJointCumulant_prod_fin_eq_sum_indecomposable hr hm (fun u ω ↦ (X u ω : ℂ)) μ

theorem diagCumulant_pow_eq_sum_indecomposable [MeasurableSpace Ω] {r m : ℕ} (hr : 0 < r) (hm : 0 <
  m) (f : Ω → ℝ) (μ : Measure Ω) : diagCumulant r (fun ω ↦ f ω ^ m) μ = ∑ ν ∈ univ.filter
  (IsIndecomposablePartition (rectRowFinpartition r m hm)), ∏ B ∈ ν.parts, diagCumulant B.card f μ
  := by
  rw [diagCumulant_def, show (fun (_ : Fin r) (ω : Ω) ↦ f ω ^ m) = fun _ ω ↦ ∏ _ : Fin m, f ω by
      ext _ ω; simp, jointCumulant_prod_fin_eq_sum_indecomposable hr hm (fun _ ↦ f) μ]
  exact sum_congr rfl fun _ _ ↦ prod_congr rfl fun B _ ↦ jointCumulant_const_eq_diagCumulant B f μ
end IndecomposableAndLeonovShiryaev
section Witnesses
open TauCeti.Probability
variable {α Ω : Type*} [DecidableEq α]
theorem isIndecomposablePartition_indiscrete {S : Finset α} (hS : S ≠ ⊥) (ν : Finpartition S) :
  IsIndecomposablePartition (Finpartition.indiscrete hS) ν := fun E hEss hEne ↦ by
  have hcard := card_lt_card hEss; rw [Finpartition.indiscrete_parts, card_singleton] at hcard; have
    := one_le_card.mpr hEne; omega

theorem filter_isIndecomposablePartition_indiscrete {S : Finset α} (hS : S ≠ ⊥) : univ.filter
  (IsIndecomposablePartition (Finpartition.indiscrete hS)) = univ := filter_eq_self.mpr fun ν _ ↦
  isIndecomposablePartition_indiscrete hS ν

theorem isIndecomposablePartition_bot_iff {S : Finset α} (ν : Finpartition S) :
  IsIndecomposablePartition (⊥ : Finpartition S) ν ↔ ν = ⊤ := by
  rw [isIndecomposablePartition_iff_forall_le_eq_top]; exact ⟨fun h ↦ h ν bot_le le_rfl, fun h _ _
    hνσ ↦ le_antisymm le_top (h ▸ hνσ)⟩

theorem filter_isIndecomposablePartition_bot (S : Finset α) : univ.filter (IsIndecomposablePartition
  (⊥ : Finpartition S)) = {⊤} := by ext ν; simp [isIndecomposablePartition_bot_iff]

private lemma card_fp_of_le_two {S : Finset α} (h : S.card ≤ 2) : Fintype.card (Finpartition S) = if
  S.card = 2 then 2 else 1 := by
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
  · obtain rfl := card_eq_zero.mp h0; rw [ite_eq_right (by omega), ← card_univ, fp_univ_emp,
      card_singleton]
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1; rw [ite_eq_right (by omega), ← card_univ, fp_univ_sing x,
      card_singleton]
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2; rw [ite_eq_left h2, ← card_univ, fp_univ_pair,
      card_pair (fp_ne_pair hab)]

theorem card_finpartition_fin_two_prod_fin_two : Fintype.card (Finpartition (univ : Finset (Fin 2 ×
  Fin 2))) = 15 := by
  rw [Fintype.card_congr (fpIns (mem_univ ((0 : Fin 2), (0 : Fin 2)))), Fintype.card_sigma]; set T
    := (univ : Finset (Fin 2 × Fin 2)).erase (0, 0)
  have hT5 : Fintype.card (Finpartition T) = 5 := by
    rw [Fintype.card_congr (fpIns (by decide : ((0 : Fin 2), (1 : Fin 2)) ∈ T)),
      Fintype.card_sigma]; set U := T.erase (0, 1); rw [sum_congr rfl fun L _ ↦ card_fp_of_le_two
      ((card_le_card sdiff_subset).trans (by decide : U.card ≤ 2)), sum_coe_sort U.powerset (fun L ↦
      if (U \ L).card = 2 then 2 else 1)]; decide
  have hterm (K : T.powerset) : Fintype.card (Finpartition (T \ K.val)) = if K.val =
      ∅ then 5 else if (T
    \ K.val).card = 2 then 2 else 1 := by
    by_cases hK : K.val = ∅; · rw [ite_eq_left hK, hK, sdiff_empty]; exact hT5
    rw [ite_eq_right hK]; refine card_fp_of_le_two ?_; have := one_le_card.mpr
      (ne_empty_iff_nonempty.mp hK); rw [card_sdiff, inter_eq_left.mpr
          (mem_powerset.mp K.property),
      show T.card = 3 by decide]; omega
  rw [sum_congr rfl fun K _ ↦ hterm K, sum_coe_sort T.powerset (fun K ↦ if K = ∅ then 5 else if (T \
    K).card = 2 then 2 else 1)]; decide

private lemma rectTwoTwo_parts : (rectRowFinpartition 2 2 (by omega)).parts = ({({(0, 0), (0, 1)} :
  Finset (Fin 2 × Fin 2)), {(1, 0), (1, 1)}} : Finset (Finset (Fin 2 × Fin 2))) := by
  rw [rectRowFinpartition_parts]; ext A; simp only [mem_image, mem_univ, true_and, mem_insert,
    mem_singleton]; exact ⟨fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a <;> [left; right] <;> decide,
    fun h ↦ h.elim (fun hA ↦ ⟨0, by rw [hA]; decide⟩) fun hA ↦ ⟨1, by rw [hA]; decide⟩⟩

private lemma not_indec_two_two (ν : Finpartition (univ : Finset (Fin 2 × Fin 2))) : ¬
  IsIndecomposablePartition (rectRowFinpartition 2 2 (by omega)) ν ↔ ∀ B ∈ ν.parts, B ⊆ {(0, 0), (0,
  1)} ∨ B ⊆ {(1, 0), (1, 1)} := by
  set ρ := rectRowFinpartition 2 2 (by omega)
  have hcard : ρ.parts.card = 2 := by rw [rectTwoTwo_parts]; decide
  have hiff : ¬ IsIndecomposablePartition ρ ν ↔ ν ≤ ρ := by
    rw [isIndecomposablePartition_iff_forall_le_eq_top]; push Not; refine ⟨fun ⟨σ, hρσ, hνσ, hne⟩ ↦
      ?_, fun hle ↦ ⟨ρ, le_rfl, hle, fun h ↦ ?_⟩⟩
    · have hle2 := Finpartition.card_mono hρσ; have h1 : σ.parts.card ≠ 1 := mt
        (Finpartition.card_parts_eq_one_iff (by decide)).mp hne; have := one_le_card.mpr
        (σ.parts_nonempty (by decide)); exact (Finpartition.eq_of_le_of_card_parts_le hρσ
        (by omega)) ▸ hνσ
    · rw [h, Finpartition.parts_top (by decide), card_singleton] at hcard; omega
  rw [Finpartition.le_def, show ρ.parts = _ from rectTwoTwo_parts] at hiff; simpa only [mem_insert,
    mem_singleton, exists_eq_or_imp, exists_eq_left] using hiff

theorem card_filter_not_isIndecomposablePartition_two_two : (univ.filter fun ν : Finpartition (univ
  : Finset (Fin 2 × Fin 2)) ↦ ¬ IsIndecomposablePartition (rectRowFinpartition 2 2 (by omega))
  ν).card = 4 := by
  let R₀ : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}; let R₁ : Finset (Fin 2 × Fin 2) := {(1, 0),
    (1, 1)}; rw [show (univ.filter fun ν : Finpartition (univ : Finset (Fin 2 × Fin 2)) ↦ ¬
    IsIndecomposablePartition (rectRowFinpartition 2 2 (by omega)) ν).card = Fintype.card { ν :
    Finpartition (univ : Finset (Fin 2 × Fin 2)) // ∀ B ∈ ν.parts, B ⊆ R₀ ∨ B ⊆ R₁ } by
      rw [← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.subtypeEquivRight
        not_indec_two_two),
    ← Fintype.card_congr (fpDisj (by decide : Disjoint R₀ R₁) (by decide : R₀ ∪ R₁ = univ)),
    Fintype.card_prod, card_fp_of_le_two (by decide : R₀.card ≤ 2), card_fp_of_le_two
    (by decide : R₁.card ≤ 2), show R₀.card = 2 by decide, show R₁.card = 2 by decide]; norm_num

theorem card_filter_isIndecomposablePartition_two_two : (univ.filter (IsIndecomposablePartition
  (rectRowFinpartition 2 2 (by omega)))).card = 11 := by
  let S₀ : Finset (Finpartition (univ : Finset (Fin 2 × Fin 2))) := univ; let p :=
    IsIndecomposablePartition (rectRowFinpartition 2 2 (by omega)); have h1 : (S₀.filter p).card +
    (S₀.filter fun a ↦ ¬ p a).card = S₀.card := card_filter_add_card_filter_not p; have h0 :
    (univ.filter (IsIndecomposablePartition (rectRowFinpartition 2 2 (by omega)))).card = (S₀.filter
    p).card := congrArg card (filter_congr fun _ _ ↦ Iff.rfl); have h2 : (S₀.filter fun a ↦ ¬ p
    a).card = 4 := (congrArg card (filter_congr fun _ _ ↦ Iff.rfl)).trans
    card_filter_not_isIndecomposablePartition_two_two; have h3 : S₀.card = 15 := card_univ.trans
    card_finpartition_fin_two_prod_fin_two; exact h0.trans (Nat.add_right_cancel ((congrArg₂ (· + ·)
    rfl h2).symm.trans (h1.trans (h3.trans (by decide : 15 = 11 + 4)))))

theorem complexJointCumulant_prod_two_two_of_centered [MeasurableSpace Ω] (Z : Fin 2 × Fin 2 → Ω →
  ℂ) (μ : Measure Ω) (hcenter : ∀ u : Fin 2 × Fin 2, ∫ ω, Z u ω ∂μ = 0) : complexJointCumulant (univ
  : Finset (Fin 2)) (fun a ω ↦ Z (a, 0) ω * Z (a, 1) ω) μ = complexJointCumulant (univ : Finset (Fin
  2 × Fin 2)) Z μ + complexJointCumulant ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) Z μ *
  complexJointCumulant ({(0, 1), (1, 1)} : Finset (Fin 2 × Fin 2)) Z μ + complexJointCumulant ({(0,
  0), (1, 1)} : Finset (Fin 2 × Fin 2)) Z μ * complexJointCumulant ({(0, 1), (1, 0)} : Finset (Fin 2
  × Fin 2)) Z μ := by
  rw [show (fun a : Fin 2 ↦ fun ω ↦ Z (a, 0) ω * Z (a, 1) ω) = fun a ω ↦ ∏ j : Fin 2, Z (a, j) ω by
      ext a ω; simp [Fin.prod_univ_two],
    complexJointCumulant_prod_fin_eq_sum_indecomposable (by omega) (by omega) Z μ]
  set S : Finset (Fin 2 × Fin 2) := univ; have hSne : S ≠ ⊥ := univ_nonempty.ne_empty
  set ρ := rectRowFinpartition 2 2 (by omega); let P₀ : Finpartition S := ⊤
  let P₁ := Finpartition.splitPartition S {(0, 0), (1, 0)}
  let P₂ := Finpartition.splitPartition S {(0, 0), (1, 1)}
  have hp₀ : P₀.parts = {S} := Finpartition.parts_top hSne
  have hp₁ : P₁.parts = {{(0, 0), (1, 0)}, {(0, 1), (1, 1)}} :=
    (Finpartition.parts_splitPartition S {(0, 0), (1, 0)}).trans (by decide)
  have hp₂ : P₂.parts = {{(0, 0), (1, 1)}, {(0, 1), (1, 0)}} :=
    (Finpartition.parts_splitPartition S {(0, 0), (1, 1)}).trans (by decide)
  have hclass (ν : Finpartition S) (hν : IsIndecomposablePartition ρ ν) (hnosing : ∀ B ∈ ν.parts,
    B.card ≠ 1) : ν = P₀ ∨ ν = P₁ ∨ ν = P₂ := by
    have hge2 (B) (hB : B ∈ ν.parts) : 2 ≤ B.card := by
      have := one_le_card.mpr (ν.nonempty_of_mem_parts hB); have := hnosing B hB; omega
    set B₀ := ν.part (0, 0); have hB₀m : B₀ ∈ ν.parts := ν.part_mem.mpr (mem_univ _); by_cases htop
      : B₀ = S
    · exact Or.inl (le_antisymm le_top fun _ _ ↦ ⟨S, Eq.mp (congrArg (· ∈ ν.parts) htop) hB₀m,
        subset_univ _⟩)
    · obtain ⟨u, hu⟩ := ne_empty_iff_nonempty.mp (sdiff_eq_empty_iff_subset.not.mpr fun h ↦ htop
        (eq_of_subset_of_card_le (subset_univ B₀) (card_le_card h))); set B₁ := ν.part u; have hB₁m
        : B₁ ∈ ν.parts := ν.part_mem.mpr (mem_univ u); have hd : Disjoint B₀ B₁ := ν.disjoint hB₀m
        hB₁m fun hEq ↦ (mem_sdiff.mp hu).2 (hEq ▸ ν.mem_part_self.mpr (mem_univ u))
      have hU : B₀ ∪ B₁ = univ := (by decide : ∀ A B : Finset (Fin 2 × Fin 2), 2 ≤ A.card →
        2 ≤ B.card → Disjoint A B → A ∪ B = univ) B₀ B₁ (hge2 B₀ hB₀m) (hge2 B₁ hB₁m) hd
      have hcov : ν.parts = {B₀, B₁} := le_antisymm (fun C hC ↦ by
        obtain ⟨x, hx⟩ := ν.nonempty_of_mem_parts hC; exact (mem_union.mp (hU.symm ▸
          mem_univ x)).elim (fun h0 ↦ by simp [ν.eq_of_mem_parts hC hB₀m hx h0]) fun h1 ↦ by
            simp [ν.eq_of_mem_parts hC hB₁m hx h1]) (insert_subset hB₀m (singleton_subset_iff.mpr
        hB₁m))
      rcases (by decide : ∀ A B : Finset (Fin 2 × Fin 2), (0, 0) ∈ A → 2 ≤ A.card → 2 ≤ B.card →
          Disjoint A B → (A = {(0, 0), (0, 1)} ∧ B = {(1, 0), (1, 1)}) ∨ (A = {(0, 0), (1, 0)} ∧
          B = {(0, 1), (1, 1)}) ∨ (A = {(0, 0), (1, 1)} ∧ B = {(0, 1), (1, 0)})) B₀ B₁
          (ν.mem_part_self.mpr (mem_univ _)) (hge2 B₀ hB₀m) (hge2 B₁ hB₁m) hd with h0 | h1 | h2
      exacts [absurd hν ((not_indec_two_two ν).mpr (by rw [hcov, h0.1, h0.2]; decide)),
        Or.inr (Or.inl (Finpartition.ext (by rw [hcov, h1.1, h1.2, hp₁]))),
        Or.inr (Or.inr (Finpartition.ext (by rw [hcov, h2.1, h2.2, hp₂])))]
  have hne01 : P₀ ≠ P₁ := ne_of_apply_ne (·.parts) (by rw [hp₀, hp₁]; decide); have hne02 : P₀ ≠ P₂
    := ne_of_apply_ne (·.parts) (by rw [hp₀, hp₂]; decide); have hne12 : P₁ ≠ P₂ := ne_of_apply_ne
    (·.parts) (by rw [hp₁, hp₂]; decide)
  rw [← sum_subset (s₁ := {P₀, P₁, P₂}) (fun ν hν ↦ by
    simp only [mem_filter, mem_univ, true_and]; by_contra hni; rw [not_indec_two_two] at hni
    rcases (by simpa using hν : ν = P₀ ∨ ν = P₁ ∨ ν = P₂) with rfl | rfl | rfl <;>
      [rw [hp₀] at hni; rw [hp₁] at hni; rw [hp₂] at hni] <;> revert hni <;> decide)]
  · rw [sum_insert (by simp [hne01, hne02]), sum_pair hne12, hp₀, hp₁, hp₂]
    simp only [prod_singleton, prod_pair
      (by decide : ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) ≠ {(0, 1), (1, 1)}), prod_pair
      (by decide : ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) ≠ {(0, 1), (1, 0)})]; ring
  · intro ν hν hnot; obtain ⟨B, hB, hB1⟩ : ∃ B ∈ ν.parts, B.card = 1 := by
      by_contra hall; push Not at hall
      rcases hclass ν (mem_filter.mp hν).2 hall with rfl | rfl | rfl <;> simp at hnot
    obtain ⟨u, rfl⟩ := card_eq_one.mp hB1; exact prod_eq_zero hB
      (by rw [complexJointCumulant_singleton, hcenter u])

theorem diagCumulant_two_sq_rademacherMeasure : diagCumulant 2 (fun x : ℝ ↦ x ^ 2) rademacherMeasure
  = 0 := by
  rw [diagCumulant_two]; have h4 := integral_pow_rademacherMeasure 4; have h2 :=
    integral_pow_rademacherMeasure 2; simp only [show Even 4 by decide, show Even 2 by decide,
    ↓reduceIte] at h4 h2; rw [show (∫ x : ℝ, (x ^ 2) ^ 2 ∂rademacherMeasure) = 1 by
    simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using h4, h2]; ring

theorem diagCumulant_two_sq_gaussianReal_std : diagCumulant 2 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1)
  = 2 := by
  rw [diagCumulant_two]; have h4 := integral_sub_pow_two_mul_gaussianReal 0 1 2; have h2 :=
    integral_sub_pow_two_mul_gaussianReal 0 1 1; rw [show (∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1) =
    3 by simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring, show (3 : ℕ)‼ = 3 by decide]
      using h4, show (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 by simpa [show (1 : ℕ)‼ = 1 by decide]
      using h2]; ring

theorem sum_indecomposable_rademacherMeasure_ne_sum_finpartition : (∑ ν ∈ univ.filter
  (IsIndecomposablePartition (rectRowFinpartition 2 2 (by omega))), ∏ B ∈ ν.parts, diagCumulant
  B.card id rademacherMeasure) = 0 ∧ (∑ ν : Finpartition (univ : Finset (Fin 2 × Fin 2)), ∏ B ∈
  ν.parts, diagCumulant B.card id rademacherMeasure) = 1 ∧ (∑ ν ∈ univ.filter
  (IsIndecomposablePartition (rectRowFinpartition 2 2 (by omega))), ∏ B ∈ ν.parts, diagCumulant
  B.card id rademacherMeasure) ≠ (∑ ν : Finpartition (univ : Finset (Fin 2 × Fin 2)), ∏ B ∈ ν.parts,
  diagCumulant B.card id rademacherMeasure) := by
  have hind := (diagCumulant_pow_eq_sum_indecomposable (r := 2) (m := 2) (by omega) (by omega) id
    rademacherMeasure).symm.trans diagCumulant_two_sq_rademacherMeasure
  have hfull : (∑ ν : Finpartition (univ : Finset (Fin 2 × Fin 2)), ∏ B ∈ ν.parts, diagCumulant
    B.card id rademacherMeasure) = 1 := by
    simp_rw [← jointCumulant_const_eq_diagCumulant (ι := Fin 2 × Fin 2), jointCumulant_def, ←
      eq_sum_finpartition_prod_setCumulant univ_nonempty, jointMomentSetFun_def]; simp [show Even 4
      by decide]
  exact ⟨hind, hfull, by rw [hind, hfull]; norm_num⟩
end Witnesses
end ProbabilityTheory
