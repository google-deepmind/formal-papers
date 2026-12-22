module

public import PaperLib.Combinatorics.Matroid.Catalan
public import PaperLib.Combinatorics.Matroid.Semimatroid

/-!
# Basis Activities and Simplicial Interval Decomposition of Semimatroids

Establishes fundamental circuits and fundamental cocircuits of a finite semimatroid `(E, C, rk)`,
internal and external basis activities with respect to a linear order on `α`, Ardila's disjoint
interval partition of the central complex `C = ⨆_{B ∈ B(C)} [B \ IA(B), B ∪ EA(B)]` (Ardila 2007,
Proposition 9.11), the rank formula `r(C) - rk((B \ I) ∪ S) = |I|` for `I ⊆ IA(B)` and
`S ⊆ EA(B)` (Ardila 2007, Lemma 9.12), and comparison bridges to matroid basis activities
(`Matroid.IsExternallyActive`, `Matroid.IsInternallyActive` in
`PaperLib.Combinatorics.Matroid.Catalan`).

In contrast to `Matroid.IsExternallyActive` on `Matroid α` (where every subset of the ground set
is present), `Matroid.Semimatroid.IsExternallyActive` additionally requires `insert e B ∈ S.C`.
This centrality constraint is strictly stronger on non-matroid semimatroids (witnessed on
`Matroid.Semimatroid.affineLineExample`) and specializes to `Matroid.IsExternallyActive` on
embedded finite matroids `Matroid.Semimatroid.ofMatroid M`.

## Main declarations

- `Matroid.Semimatroid.existsUnique_isCircuit_subset_insert`: fundamental circuit existence and
  uniqueness (Ardila 2007, Lemma 9.1).
- `Matroid.Semimatroid.fundCircuit`: the fundamental circuit `C(e, B)` of `e ∈ E \ B` with
  `insert e B ∈ C`.
- `Matroid.Semimatroid.fundCocircuit`: the fundamental cocircuit `C*(e, B)` of `e ∈ B` with
  respect to a basis `B`.
- `Matroid.Semimatroid.IsExternallyActive`, `Matroid.Semimatroid.externallyActive`: externally
  active elements `EA(B)` of a basis `B`.
- `Matroid.Semimatroid.IsInternallyActive`, `Matroid.Semimatroid.internallyActive`: internally
  active elements `IA(B)` of a basis `B`.
- `Matroid.Semimatroid.activityInterval`: the Boolean interval `[B \ IA(B), B ∪ EA(B)]`.
- `Matroid.Semimatroid.central_eq_biUnion_activityInterval` and
  `Matroid.Semimatroid.pairwiseDisjoint_activityInterval`: Ardila's disjoint basis-activity
  decomposition of `S.C`.
- `Matroid.Semimatroid.rk_base_sdiff_union_activity`: rank formula
  `S.totalRank - S.rk ((B \ I) ∪ A) = I.card` for `I ⊆ IA(B)` and `A ⊆ EA(B)`.
- `Matroid.Semimatroid.isExternallyActive_iff_insert_mem_C_and_matroid`,
  `Matroid.Semimatroid.isInternallyActive_iff_matroid`,
  `Matroid.Semimatroid.isIndep_ofMatroid_iff`, `Matroid.Semimatroid.isBase_ofMatroid_iff`,
  `Matroid.Semimatroid.ofMatroid_isExternallyActive_iff`,
  `Matroid.Semimatroid.ofMatroid_isInternallyActive_iff`,
  `Matroid.Semimatroid.ofMatroid_card_externallyActive`,
  `Matroid.Semimatroid.ofMatroid_card_internallyActive`: bridges to `Matroid` basis activities.
- `Matroid.Semimatroid.affineLineExample_not_isExternallyActive_zero`,
  `Matroid.Semimatroid.exists_matroid_isExternallyActive_and_not_semimatroid`,
  `Matroid.Semimatroid.exists_semimatroid_isExternallyActive`: separation and non-vacuity
  witnesses showing `Semimatroid.IsExternallyActive` is strictly stronger than matroid external
  activity on the associated matroid.

## References

* Houshan Fu, *Multivariate Tutte polynomials of semimatroids*, arXiv:2508.00561 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace Matroid.Semimatroid

section FundamentalCircuit

variable {α : Type*} [DecidableEq α] {S : Semimatroid α} {B K : Finset α} {e f : α}

/-- Circuit elimination for two distinct circuits inside a common central set: if `K₁, K₂` are
distinct circuits with `K₁ ∪ K₂ ∈ S.C` and `x ∈ K₁ ∩ K₂`, then `(K₁ ∪ K₂).erase x` is dependent. -/
lemma isDep_union_erase_of_isCircuit {K₁ K₂ : Finset α} {x : α}
    (hK₁ : S.IsCircuit K₁) (hK₂ : S.IsCircuit K₂) (hne : K₁ ≠ K₂)
    (huC : K₁ ∪ K₂ ∈ S.C) (hx : x ∈ K₁ ∩ K₂) :
    S.IsDep ((K₁ ∪ K₂).erase x) := by
  have hsub : (K₁ ∪ K₂).erase x ∈ S.C := S.lower_C huC (erase_subset x (K₁ ∪ K₂))
  have hx1 : x ∈ K₁ := (mem_inter.mp hx).1
  have hssub : K₁ ∩ K₂ ⊂ K₁ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq ↦ ?_⟩
    have hK₁K₂ : K₁ ⊆ K₂ := heq ▸ inter_subset_right
    exact hne (hK₂.eq_of_isDep_subset hK₁.isDep hK₁K₂)
  have hint_ind : S.IsIndep (K₁ ∩ K₂) := hK₁.isIndep_of_ssubset hssub
  have hsubmod := S.rk_submod hK₁.mem_C hK₂.mem_C huC
  rw [hint_ind.rk_eq_card, hK₁.rk_eq, hK₂.rk_eq] at hsubmod
  have hcard_u := card_union_add_card_inter K₁ K₂
  have hk1_pos : 0 < K₁.card := card_pos.mpr hK₁.nonempty
  have hk2_pos : 0 < K₂.card := card_pos.mpr hK₂.nonempty
  have hu_rk : S.rk (K₁ ∪ K₂) ≤ (K₁ ∪ K₂).card - 2 := by omega
  have herase_rk : S.rk ((K₁ ∪ K₂).erase x) ≤ S.rk (K₁ ∪ K₂) :=
    S.rk_mono hsub huC (erase_subset x (K₁ ∪ K₂))
  have hx_u : x ∈ K₁ ∪ K₂ := mem_union_left K₂ hx1
  have hcard_er : ((K₁ ∪ K₂).erase x).card = (K₁ ∪ K₂).card - 1 := card_erase_of_mem hx_u
  have hu_pos : 2 ≤ (K₁ ∪ K₂).card := by
    have hlt : (K₁ ∩ K₂).card < K₁.card := card_lt_card hssub
    have h1 : 1 ≤ (K₁ ∩ K₂).card := card_pos.mpr ⟨x, hx⟩
    omega
  exact (isDep_def S _).mpr ⟨hsub, by omega⟩

/-- Ardila (2007), Lemma 9.1: if `B` is a basis of `S`, `e ∉ B`, and `insert e B ∈ S.C`, then
`insert e B` contains a unique circuit `K` of `S`, and `e ∈ K`. -/
theorem existsUnique_isCircuit_subset_insert (hB : S.IsBase B) (heB : e ∉ B)
    (heBC : insert e B ∈ S.C) :
    ∃! K, K ⊆ insert e B ∧ S.IsCircuit K := by
  have hdep : S.IsDep (insert e B) := by
    rw [isDep_def]
    refine ⟨heBC, ?_⟩
    have hle := S.rk_le_totalRank (insert e B)
    rw [card_insert_of_notMem heB, hB.card_eq_totalRank]
    omega
  obtain ⟨K, hKsub, hK⟩ := S.exists_isCircuit_subset hdep
  refine ⟨K, ⟨hKsub, hK⟩, fun K' ⟨hK'sub, hK'⟩ ↦ ?_⟩
  by_contra hne
  have heK : e ∈ K := by
    by_contra heK
    have hsubB : K ⊆ B := fun x hx ↦
      (mem_insert.mp (hKsub hx)).resolve_left (fun h ↦ heK (h ▸ hx))
    exact (isDep_iff_not_isIndep hK.mem_C).mp hK.isDep (hB.isIndep.subset hsubB)
  have heK' : e ∈ K' := by
    by_contra heK'
    have hsubB : K' ⊆ B := fun x hx ↦
      (mem_insert.mp (hK'sub hx)).resolve_left (fun h ↦ heK' (h ▸ hx))
    exact (isDep_iff_not_isIndep hK'.mem_C).mp hK'.isDep (hB.isIndep.subset hsubB)
  have huC : K' ∪ K ∈ S.C := S.lower_C heBC (union_subset hK'sub hKsub)
  have hdep' := S.isDep_union_erase_of_isCircuit hK' hK hne huC (mem_inter.mpr ⟨heK', heK⟩)
  have hsubB : (K' ∪ K).erase e ⊆ B := by
    intro x hx
    rw [mem_erase, mem_union] at hx
    rcases hx.2 with hx1 | hx2
    · exact (mem_insert.mp (hK'sub hx1)).resolve_left hx.1
    · exact (mem_insert.mp (hKsub hx2)).resolve_left hx.1
  exact (isDep_iff_not_isIndep hdep'.mem_C).mp hdep' (hB.isIndep.subset hsubB)

/-- The fundamental circuit `C(e, B)` of `e` with respect to a basis `B` (defined as the unique
circuit contained in `insert e B` when `e ∉ B` and `insert e B ∈ S.C`, and `∅` otherwise). -/
noncomputable def fundCircuit (S : Semimatroid α) (e : α) (B : Finset α) : Finset α :=
  @dite _ (S.IsBase B ∧ e ∉ B ∧ insert e B ∈ S.C) (Classical.dec _)
    (fun h ↦ (S.existsUnique_isCircuit_subset_insert h.1 h.2.1 h.2.2).choose)
    (fun _ ↦ ∅)

lemma fundCircuit_isCircuit (hB : S.IsBase B) (heB : e ∉ B) (heBC : insert e B ∈ S.C) :
    S.IsCircuit (S.fundCircuit e B) := by
  have h : S.IsBase B ∧ e ∉ B ∧ insert e B ∈ S.C := ⟨hB, heB, heBC⟩
  rw [fundCircuit, dite_eq_left h]
  exact (S.existsUnique_isCircuit_subset_insert hB heB heBC).choose_spec.1.2

lemma fundCircuit_subset_insert (hB : S.IsBase B) (heB : e ∉ B) (heBC : insert e B ∈ S.C) :
    S.fundCircuit e B ⊆ insert e B := by
  have h : S.IsBase B ∧ e ∉ B ∧ insert e B ∈ S.C := ⟨hB, heB, heBC⟩
  rw [fundCircuit, dite_eq_left h]
  exact (S.existsUnique_isCircuit_subset_insert hB heB heBC).choose_spec.1.1

lemma mem_fundCircuit_self (hB : S.IsBase B) (heB : e ∉ B) (heBC : insert e B ∈ S.C) :
    e ∈ S.fundCircuit e B := by
  by_contra heK
  have hsubB : S.fundCircuit e B ⊆ B := fun x hx ↦
    (mem_insert.mp (S.fundCircuit_subset_insert hB heB heBC hx)).resolve_left (fun h ↦ heK (h ▸ hx))
  have hK := S.fundCircuit_isCircuit hB heB heBC
  exact (isDep_iff_not_isIndep hK.mem_C).mp hK.isDep (hB.isIndep.subset hsubB)

/-- Characterization of fundamental circuit membership via basis exchange: for a basis `B`,
`e ∉ B` with `insert e B ∈ S.C`, and `b ∈ B`, we have `b ∈ C(e, B)` iff
`insert e (B.erase b)` is a basis of `S`. -/
theorem mem_fundCircuit_iff_isBase_exchange (hB : S.IsBase B) (heB : e ∉ B)
    (heBC : insert e B ∈ S.C) {b : α} (hbB : b ∈ B) :
    b ∈ S.fundCircuit e B ↔ S.IsBase (insert e (B.erase b)) := by
  have hK := S.fundCircuit_isCircuit hB heB heBC
  have hKsub := S.fundCircuit_subset_insert hB heB heBC
  have hsub_C : insert e (B.erase b) ∈ S.C :=
    S.lower_C heBC (insert_subset_insert e (erase_subset b B))
  have hbe : b ≠ e := fun h ↦ heB (h ▸ hbB)
  have he_n : e ∉ B.erase b := fun h ↦ heB (mem_of_mem_erase h)
  have hpos : 0 < B.card := card_pos.mpr ⟨b, hbB⟩
  have hcard : (insert e (B.erase b)).card = S.totalRank := by
    rw [card_insert_of_notMem he_n, card_erase_of_mem hbB, ← hB.card_eq_totalRank]
    omega
  rw [isBase_iff_isIndep_card_eq_totalRank, and_iff_left hcard]
  constructor
  · intro hbK
    by_contra hnotind
    have hdep : S.IsDep (insert e (B.erase b)) := (isDep_iff_not_isIndep hsub_C).mpr hnotind
    obtain ⟨K', hK'sub, hK'⟩ := S.exists_isCircuit_subset hdep
    have hK'sub' : K' ⊆ insert e B := hK'sub.trans (insert_subset_insert e (erase_subset b B))
    have heq := (S.existsUnique_isCircuit_subset_insert hB heB heBC).choose_spec.2 K' ⟨hK'sub', hK'⟩
    have hK_eq : S.fundCircuit e B = K' := by
      have h : S.IsBase B ∧ e ∉ B ∧ insert e B ∈ S.C := ⟨hB, heB, heBC⟩
      rw [fundCircuit, dite_eq_left h]
      exact heq.symm
    have hb_in : b ∈ insert e (B.erase b) := hK'sub (hK_eq ▸ hbK)
    rw [mem_insert, mem_erase] at hb_in
    rcases hb_in with rfl | ⟨hneq, _⟩
    · exact hbe rfl
    · exact hneq rfl
  · intro hind
    by_contra hbK
    have hKsub' : S.fundCircuit e B ⊆ insert e (B.erase b) := by
      intro x hx
      rcases mem_insert.mp (hKsub hx) with rfl | hxB
      · exact mem_insert_self x _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hbK (h ▸ hx), hxB⟩)
    exact (isDep_iff_not_isIndep hK.mem_C).mp hK.isDep (hind.subset hKsub')

/-- The fundamental cocircuit `C*(b, B)` of `b ∈ B` with respect to a basis `B`: the set of all
`x ∈ S.E` that can replace `b` in `B` to form a basis (matching Ardila 2007 §9). -/
noncomputable def fundCocircuit (S : Semimatroid α) (b : α) (B : Finset α) : Finset α :=
  @Finset.filter _ (fun x ↦ S.IsBase (insert x (B.erase b))) (Classical.decPred _) S.E

/-- Membership in `S.fundCocircuit b B`: `x ∈ C*(b, B)` iff `x ∈ S.E` and
`insert x (B.erase b)` is a basis of `S`. -/
@[simp]
lemma mem_fundCocircuit_iff {b x : α} :
    x ∈ S.fundCocircuit b B ↔ x ∈ S.E ∧ S.IsBase (insert x (B.erase b)) := by
  classical
  simp [fundCocircuit]

lemma mem_fundCocircuit_self (hB : S.IsBase B) {b : α} (hbB : b ∈ B) :
    b ∈ S.fundCocircuit b B := by
  rw [mem_fundCocircuit_iff, insert_erase hbB]
  exact ⟨S.subset_ground hB.mem_C hbB, hB⟩

/-- Duality relation between fundamental circuits and fundamental cocircuits: for a basis `B`,
`b ∈ B`, and `e ∈ S.E \ B` with `insert e B ∈ S.C`, `e ∈ C*(b, B)` iff `b ∈ C(e, B)`. -/
lemma mem_fundCocircuit_iff_mem_fundCircuit (hB : S.IsBase B) {b : α} (hbB : b ∈ B)
    (heE : e ∈ S.E) (heB : e ∉ B) (heBC : insert e B ∈ S.C) :
    e ∈ S.fundCocircuit b B ↔ b ∈ S.fundCircuit e B := by
  rw [mem_fundCocircuit_iff, and_iff_right heE,
    S.mem_fundCircuit_iff_isBase_exchange hB heB heBC hbB]

end FundamentalCircuit

/-! ### Internal and External Basis Activities -/

section Activity

variable {α : Type*} [DecidableEq α] [LinearOrder α] {S : Semimatroid α} {B X Y : Finset α}
  {e f : α}

/-- An element `e ∈ S.E \ B` is *externally active* for a basis `B` if `insert e B ∈ S.C` and
`e` is the minimum element of the fundamental circuit `C(e, B)` with respect to the linear order
on `α`. Unlike `Matroid.IsExternallyActive` on `Matroid α` (where every subset of the ground set
is present), semimatroid external activity genuinely requires `insert e B ∈ S.C` (compare
`isExternallyActive_iff_insert_mem_C_and_matroid`, `ofMatroid_isExternallyActive_iff`, and
`exists_matroid_isExternallyActive_and_not_semimatroid`). -/
def IsExternallyActive (S : Semimatroid α) (B : Finset α) (e : α) : Prop :=
  e ∈ S.E \ B ∧ insert e B ∈ S.C ∧ ∀ x ∈ S.fundCircuit e B, e ≤ x

/-- Definitional unfolding of `Semimatroid.IsExternallyActive`. -/
lemma isExternallyActive_def (S : Semimatroid α) (B : Finset α) (e : α) :
    S.IsExternallyActive B e ↔
      e ∈ S.E \ B ∧ insert e B ∈ S.C ∧ ∀ x ∈ S.fundCircuit e B, e ≤ x := Iff.rfl

/-- Exchange characterization of external activity: for a basis `B`, `e` is externally active for
`B` iff `e ∈ S.E \ B`, `insert e B ∈ S.C`, and no `b ∈ B` with `b < e` satisfies
`S.IsBase (insert e (B.erase b))`. -/
theorem isExternallyActive_iff_forall_lt (hB : S.IsBase B) :
    S.IsExternallyActive B e ↔
      e ∈ S.E \ B ∧ insert e B ∈ S.C ∧ ∀ b ∈ B, b < e → ¬ S.IsBase (insert e (B.erase b)) := by
  rw [isExternallyActive_def]
  refine and_congr_right fun he ↦ and_congr_right fun heBC ↦ ?_
  have heB : e ∉ B := (mem_sdiff.mp he).2
  constructor
  · intro hmin b hbB hlt hbase
    have hbK := (S.mem_fundCircuit_iff_isBase_exchange hB heB heBC hbB).mpr hbase
    exact not_lt_of_ge (hmin b hbK) hlt
  · intro hno x hxK
    rcases mem_insert.mp (S.fundCircuit_subset_insert hB heB heBC hxK) with rfl | hxB
    · exact le_rfl
    · by_contra hlt
      push Not at hlt
      exact hno x hxB hlt ((S.mem_fundCircuit_iff_isBase_exchange hB heB heBC hxB).mp hxK)

/-- An element `b ∈ B` is *internally active* in a basis `B` if `b` is the minimum element of
the fundamental cocircuit `C*(b, B)` with respect to the linear order on `α`. -/
def IsInternallyActive (S : Semimatroid α) (B : Finset α) (b : α) : Prop :=
  b ∈ B ∧ ∀ x ∈ S.fundCocircuit b B, b ≤ x

/-- Definitional unfolding of `Semimatroid.IsInternallyActive`. -/
lemma isInternallyActive_def (S : Semimatroid α) (B : Finset α) (b : α) :
    S.IsInternallyActive B b ↔ b ∈ B ∧ ∀ x ∈ S.fundCocircuit b B, b ≤ x := Iff.rfl

/-- Exchange characterization of internal activity: `b` is internally active in `B` iff `b ∈ B`
and no `x ∈ S.E` with `x < b` satisfies `S.IsBase (insert x (B.erase b))`. -/
theorem isInternallyActive_iff_forall_lt :
    S.IsInternallyActive B e ↔
      e ∈ B ∧ ∀ x ∈ S.E, x < e → ¬ S.IsBase (insert x (B.erase e)) := by
  rw [isInternallyActive_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin x hxE hlt hbase
    exact not_lt_of_ge (hmin x (mem_fundCocircuit_iff.mpr ⟨hxE, hbase⟩)) hlt
  · intro hno x hx
    rw [mem_fundCocircuit_iff] at hx
    by_contra hlt
    push Not at hlt
    exact hno x hx.1 hlt hx.2

/-- The finset `EA(B)` of externally active elements for `B`. -/
noncomputable def externallyActive (S : Semimatroid α) (B : Finset α) : Finset α :=
  @Finset.filter _ (S.IsExternallyActive B) (Classical.decPred _) S.E

/-- The finset `IA(B)` of internally active elements in `B`. -/
noncomputable def internallyActive (S : Semimatroid α) (B : Finset α) : Finset α :=
  @Finset.filter _ (S.IsInternallyActive B) (Classical.decPred _) B

@[simp]
lemma mem_externallyActive_iff :
    e ∈ S.externallyActive B ↔ S.IsExternallyActive B e := by
  classical
  simp only [externallyActive, mem_filter, and_iff_right_iff_imp]
  intro h
  exact (mem_sdiff.mp h.1).1

@[simp]
lemma mem_internallyActive_iff :
    e ∈ S.internallyActive B ↔ S.IsInternallyActive B e := by
  classical
  simp only [internallyActive, mem_filter, and_iff_right_iff_imp]
  intro h
  exact h.1

lemma externallyActive_disjoint (S : Semimatroid α) (B : Finset α) :
    Disjoint (S.externallyActive B) B := by
  rw [disjoint_left]
  intro e he
  exact (mem_sdiff.mp (mem_externallyActive_iff.mp he).1).2

lemma internallyActive_subset (S : Semimatroid α) (B : Finset α) :
    S.internallyActive B ⊆ B := fun _ he ↦ (mem_internallyActive_iff.mp he).1

/-- The Boolean interval `[B \ IA(B), B ∪ EA(B)]` associated with a basis `B`. -/
noncomputable def activityInterval (S : Semimatroid α) (B : Finset α) : Finset (Finset α) :=
  (B ∪ S.externallyActive B).powerset.filter fun A ↦ B \ S.internallyActive B ⊆ A

@[simp]
lemma mem_activityInterval_iff {A : Finset α} :
    A ∈ S.activityInterval B ↔ B \ S.internallyActive B ⊆ A ∧ A ⊆ B ∪ S.externallyActive B := by
  simp only [activityInterval, mem_filter, mem_powerset, and_comm]

/-! ### Key Properties of Activity Intervals (Ardila 2007, Prop. 9.11 & Lemma 9.12) -/

/-- For a basis `B`, `B ∪ EA(B)` is contained in `S.closure B`. -/
lemma union_externallyActive_subset_closure (hB : S.IsBase B) :
    B ∪ S.externallyActive B ⊆ S.closure B := by
  intro x hx
  rcases mem_union.mp hx with hxB | hxEA
  · exact S.subset_closure hB.mem_C hxB
  · have hEA := mem_externallyActive_iff.mp hxEA
    have hxE : x ∈ S.E := (mem_sdiff.mp hEA.1).1
    have hle := S.rk_le_totalRank (insert x B)
    have hge := S.rk_le_rk_insert hB.mem_C hEA.2.1
    rw [hB.rk_eq_totalRank] at hge
    rw [mem_closure_iff]
    exact ⟨hxE, hEA.2.1, by rw [hB.rk_eq_totalRank]; omega⟩

/-- Every set in the activity interval `[B \ IA(B), B ∪ EA(B)]` is central. -/
theorem activityInterval_subset_C (hB : S.IsBase B) :
    S.activityInterval B ⊆ S.C := by
  intro A hA
  rw [mem_activityInterval_iff] at hA
  exact S.lower_C (S.closure_mem hB.mem_C)
    (hA.2.trans (S.union_externallyActive_subset_closure hB))

/-- Ardila (2007), Lemma 9.12: for a basis `B`, any `I ⊆ IA(B)` and any `A ⊆ EA(B)`,
`S.rk ((B \ I) ∪ A) = S.totalRank - I.card` and
`S.totalRank - S.rk ((B \ I) ∪ A) = I.card`. -/
theorem rk_base_sdiff_union_activity (hB : S.IsBase B) {I A : Finset α}
    (hI : I ⊆ S.internallyActive B) (hA : A ⊆ S.externallyActive B) :
    S.rk ((B \ I) ∪ A) = S.totalRank - I.card ∧
      S.totalRank - S.rk ((B \ I) ∪ A) = I.card := by
  have hIB : I ⊆ B := hI.trans (S.internallyActive_subset B)
  have hI_le : I.card ≤ S.totalRank := by
    rw [← hB.card_eq_totalRank]; exact card_le_card hIB
  have hX_mem : (B \ I) ∪ A ∈ S.C := by
    refine S.lower_C (S.closure_mem hB.mem_C) ?_
    exact (union_subset_union sdiff_subset hA).trans (S.union_externallyActive_subset_closure hB)
  have hBI_ind : S.IsIndep (B \ I) := hB.isIndep.subset sdiff_subset
  have hBI_card : (B \ I).card = S.totalRank - I.card := by
    rw [card_sdiff_of_subset hIB, hB.card_eq_totalRank]
  have hge : S.totalRank - I.card ≤ S.rk ((B \ I) ∪ A) := by
    rw [← hBI_card, ← hBI_ind.rk_eq_card]
    exact S.rk_mono hBI_ind.mem_C hX_mem subset_union_left
  have hA_cl : A ⊆ S.closure (B \ I) := by
    intro e heA
    have heEA := mem_externallyActive_iff.mp (hA heA)
    have heE : e ∈ S.E := (mem_sdiff.mp heEA.1).1
    have heB : e ∉ B := (mem_sdiff.mp heEA.1).2
    have heBC : insert e B ∈ S.C := heEA.2.1
    have hK_sub : S.fundCircuit e B ⊆ insert e (B \ I) := by
      intro x hxK
      rcases mem_insert.mp (S.fundCircuit_subset_insert hB heB heBC hxK) with rfl | hxB
      · exact mem_insert_self x _
      · refine mem_insert_of_mem (mem_sdiff.mpr ⟨hxB, fun hxI ↦ ?_⟩)
        have hxIA := mem_internallyActive_iff.mp (hI hxI)
        have he_coc : e ∈ S.fundCocircuit x B :=
          (S.mem_fundCocircuit_iff_mem_fundCircuit hB hxB heE heB heBC).mpr hxK
        have h1 : x ≤ e := hxIA.2 e he_coc
        have h2 : e ≤ x := heEA.2.2 x hxK
        have hxe : x = e := le_antisymm h1 h2
        exact heB (hxe ▸ hxB)
    have hK := S.fundCircuit_isCircuit hB heB heBC
    have heBI_C : insert e (B \ I) ∈ S.C :=
      S.lower_C heBC (insert_subset_insert e sdiff_subset)
    have hdep : S.IsDep (insert e (B \ I)) := by
      rw [isDep_iff_not_isIndep heBI_C]
      intro hind
      exact (isDep_iff_not_isIndep hK.mem_C).mp hK.isDep (hind.subset hK_sub)
    have hge' := S.rk_le_rk_insert hBI_ind.mem_C heBI_C
    have henotBI : e ∉ B \ I := fun h ↦ heB (mem_sdiff.mp h).1
    have hlt' : S.rk (insert e (B \ I)) < (insert e (B \ I)).card := hdep.rk_lt_card
    rw [card_insert_of_notMem henotBI, ← hBI_ind.rk_eq_card] at hlt'
    rw [mem_closure_iff]
    exact ⟨heE, heBI_C, by omega⟩
  have hsub_cl : (B \ I) ∪ A ⊆ S.closure (B \ I) :=
    union_subset (S.subset_closure hBI_ind.mem_C) hA_cl
  have hle : S.rk ((B \ I) ∪ A) ≤ S.totalRank - I.card := by
    have h1 := S.rk_mono hX_mem (S.closure_mem hBI_ind.mem_C) hsub_cl
    rw [S.rk_closure hBI_ind.mem_C, hBI_ind.rk_eq_card, hBI_card] at h1
    exact h1
  exact ⟨by omega, by omega⟩

/-! ### Disjoint Basis-Activity Interval Decomposition (Ardila 2007, Prop. 9.11) -/

/-- Disjointness of activity intervals: if `B₁, B₂` are distinct bases of `S`, then
`[B₁ \ IA(B₁), B₁ ∪ EA(B₁)]` and `[B₂ \ IA(B₂), B₂ ∪ EA(B₂)]` are disjoint. -/
theorem disjoint_activityInterval_of_ne {B₁ B₂ : Finset α}
    (hB₁ : S.IsBase B₁) (hB₂ : S.IsBase B₂) (hne : B₁ ≠ B₂) :
    Disjoint (S.activityInterval B₁) (S.activityInterval B₂) := by
  rw [disjoint_left]
  intro A hA₁ hA₂
  have hsd_ne : (symmDiff B₁ B₂).Nonempty := symmDiff_nonempty.mpr hne
  let m := (symmDiff B₁ B₂).max' hsd_ne
  have hm_mem : m ∈ symmDiff B₁ B₂ := max'_mem _ hsd_ne
  have hm_max : ∀ x ∈ symmDiff B₁ B₂, x ≤ m := fun x hx ↦ le_max' _ x hx
  suffices ∀ {P Q : Finset α}, S.IsBase P → S.IsBase Q →
      A ∈ S.activityInterval P → A ∈ S.activityInterval Q →
      (hPQ : (symmDiff P Q).Nonempty) →
      (symmDiff P Q).max' hPQ ∈ P \ Q → False by
    rcases mem_symmDiff.mp hm_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact this hB₁ hB₂ hA₁ hA₂ hsd_ne (mem_sdiff.mpr ⟨h1, h2⟩)
    · have hsd_ne' : (symmDiff B₂ B₁).Nonempty := symmDiff_nonempty.mpr hne.symm
      have hcomm : symmDiff B₂ B₁ = symmDiff B₁ B₂ := symmDiff_comm B₂ B₁
      have hmax_eq : (symmDiff B₂ B₁).max' hsd_ne' = m := by
        refine le_antisymm ?_ ?_
        · exact hm_max _ (hcomm ▸ max'_mem _ hsd_ne')
        · exact le_max' _ m (hcomm.symm ▸ hm_mem)
      exact this hB₂ hB₁ hA₂ hA₁ hsd_ne' (hmax_eq ▸ mem_sdiff.mpr ⟨h1, h2⟩)
  intro P Q hP hQ hAP hAQ hPQ hmP
  rw [mem_activityInterval_iff] at hAP hAQ
  set e := (symmDiff P Q).max' hPQ
  have he_max : ∀ x ∈ symmDiff P Q, x ≤ e := fun x hx ↦ le_max' _ x hx
  have heP : e ∈ P := (mem_sdiff.mp hmP).1
  have heQ : e ∉ Q := (mem_sdiff.mp hmP).2
  by_cases heA : e ∈ A
  · have heEA : S.IsExternallyActive Q e := by
      rcases mem_union.mp (hAQ.2 heA) with hQ' | hEA'
      · exact (heQ hQ').elim
      · exact mem_externallyActive_iff.mp hEA'
    have heQC : insert e Q ∈ S.C := heEA.2.1
    have hK := S.fundCircuit_isCircuit hQ heQ heQC
    have hK_not_sub : ¬ S.fundCircuit e Q ⊆ P := fun hsub ↦
      (isDep_iff_not_isIndep hK.mem_C).mp hK.isDep (hP.isIndep.subset hsub)
    obtain ⟨f, hfK, hfP⟩ := Finset.not_subset.mp hK_not_sub
    have hfQ : f ∈ Q := by
      rcases mem_insert.mp (S.fundCircuit_subset_insert hQ heQ heQC hfK) with rfl | hfQ
      · exact (hfP heP).elim
      · exact hfQ
    have hf_sd : f ∈ symmDiff P Q := mem_symmDiff.mpr (Or.inr ⟨hfQ, hfP⟩)
    have hfe_le : f ≤ e := he_max f hf_sd
    have hef_le : e ≤ f := heEA.2.2 f hfK
    have hfe : f = e := le_antisymm hfe_le hef_le
    exact heQ (hfe ▸ hfQ)
  · have heIA : S.IsInternallyActive P e := by
      by_contra hnot
      have he_in : e ∈ P \ S.internallyActive P :=
        mem_sdiff.mpr ⟨heP, fun h ↦ hnot (mem_internallyActive_iff.mp h)⟩
      exact heA (hAP.1 he_in)
    obtain ⟨f, hf, hbase⟩ := hP.exchange hQ (mem_sdiff.mpr ⟨heP, heQ⟩)
    have hfQ : f ∈ Q := (mem_sdiff.mp hf).1
    have hfP : f ∉ P := (mem_sdiff.mp hf).2
    have hfE : f ∈ S.E := S.subset_ground hQ.mem_C hfQ
    have hf_sd : f ∈ symmDiff P Q := mem_symmDiff.mpr (Or.inr ⟨hfQ, hfP⟩)
    have hfe_le : f ≤ e := he_max f hf_sd
    have hfe_ne : f ≠ e := fun h ↦ hfP (h ▸ heP)
    have hlt : f < e := lt_of_le_of_ne hfe_le hfe_ne
    exact (isInternallyActive_iff_forall_lt.mp heIA).2 f hfE hlt hbase

/-- Pairwise disjointness of `S.activityInterval` over `S.bases`. -/
theorem pairwiseDisjoint_activityInterval (S : Semimatroid α) :
    (S.bases : Set (Finset α)).PairwiseDisjoint S.activityInterval := by
  intro B₁ hB₁ B₂ hB₂ hne
  exact S.disjoint_activityInterval_of_ne (mem_bases_iff.mp hB₁) (mem_bases_iff.mp hB₂) hne

private def RevLexLe (A B : Finset α) : Prop :=
  A = B ∨ ∃ h : (symmDiff A B).Nonempty, (symmDiff A B).max' h ∈ B

private lemma revLexLe_refl (A : Finset α) : RevLexLe A A := Or.inl rfl

private lemma revLexLe_total (A B : Finset α) : RevLexLe A B ∨ RevLexLe B A := by
  by_cases h : A = B
  · exact Or.inl (Or.inl h)
  · have hne : (symmDiff A B).Nonempty := symmDiff_nonempty.mpr h
    rcases mem_symmDiff.mp (max'_mem _ hne) with ⟨hmA, _⟩ | ⟨hmB, _⟩
    · right; right
      have hne' : (symmDiff B A).Nonempty := symmDiff_nonempty.mpr (Ne.symm h)
      have hcomm : symmDiff B A = symmDiff A B := symmDiff_comm B A
      have heq : (symmDiff B A).max' hne' = (symmDiff A B).max' hne := by
        refine le_antisymm (le_max' _ _ (hcomm ▸ max'_mem _ hne'))
          (le_max' _ _ (hcomm.symm ▸ max'_mem _ hne))
      exact ⟨hne', heq ▸ hmA⟩
    · exact Or.inl (Or.inr ⟨hne, hmB⟩)

private lemma revLexLe_trans {A B C : Finset α} (hAB : RevLexLe A B) (hBC : RevLexLe B C) :
    RevLexLe A C := by
  rcases hAB with rfl | ⟨hneAB, hmAB⟩
  · exact hBC
  rcases hBC with rfl | ⟨hneBC, hmBC⟩
  · exact Or.inr ⟨hneAB, hmAB⟩
  by_cases hAC : A = C
  · exact Or.inl hAC
  have hneAC : (symmDiff A C).Nonempty := symmDiff_nonempty.mpr hAC
  set m1 := (symmDiff A B).max' hneAB
  set m2 := (symmDiff B C).max' hneBC
  have hm1_notA : m1 ∉ A := by
    rcases mem_symmDiff.mp (max'_mem _ hneAB) with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
    · exact (hnotB hmAB).elim
    · exact hnotA
  have hm2_notB : m2 ∉ B := by
    rcases mem_symmDiff.mp (max'_mem _ hneBC) with ⟨_, hnotC⟩ | ⟨_, hnotB⟩
    · exact (hnotC hmBC).elim
    · exact hnotB
  have hsd_sub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
    intro x hx
    simp only [mem_union, mem_symmDiff] at hx ⊢
    by_cases hxB : x ∈ B <;> tauto
  have hle_max : ∀ x ∈ symmDiff A C, x ≤ max m1 m2 := by
    intro x hx
    rcases mem_union.mp (hsd_sub hx) with h1 | h2
    · exact (le_max' _ x h1).trans (le_max_left m1 m2)
    · exact (le_max' _ x h2).trans (le_max_right m1 m2)
  rcases lt_trichotomy m1 m2 with hlt | heq | hgt
  · have hm2_notAB : m2 ∉ symmDiff A B := fun h ↦ not_lt_of_ge (le_max' _ m2 h) hlt
    have hm2_notA : m2 ∉ A := fun hA ↦ hm2_notAB (mem_symmDiff.mpr (Or.inl ⟨hA, hm2_notB⟩))
    have hm2_AC : m2 ∈ symmDiff A C := mem_symmDiff.mpr (Or.inr ⟨hmBC, hm2_notA⟩)
    have hmax_eq : (symmDiff A C).max' hneAC = m2 := by
      refine le_antisymm ?_ (le_max' _ m2 hm2_AC)
      have := hle_max _ (max'_mem _ hneAC)
      rwa [max_eq_right hlt.le] at this
    exact Or.inr ⟨hneAC, hmax_eq ▸ hmBC⟩
  · exact (hm2_notB (heq ▸ hmAB)).elim
  · have hm1_notBC : m1 ∉ symmDiff B C := fun h ↦ not_lt_of_ge (le_max' _ m1 h) hgt
    have hm1_C : m1 ∈ C := by
      by_contra hnotC
      exact hm1_notBC (mem_symmDiff.mpr (Or.inl ⟨hmAB, hnotC⟩))
    have hm1_AC : m1 ∈ symmDiff A C := mem_symmDiff.mpr (Or.inr ⟨hm1_C, hm1_notA⟩)
    have hmax_eq : (symmDiff A C).max' hneAC = m1 := by
      refine le_antisymm ?_ (le_max' _ m1 hm1_AC)
      have := hle_max _ (max'_mem _ hneAC)
      rwa [max_eq_left hgt.le] at this
    exact Or.inr ⟨hneAC, hmax_eq ▸ hm1_C⟩

private lemma exists_revLex_min (F : Finset (Finset α)) (hF : F.Nonempty) :
    ∃ M ∈ F, ∀ X ∈ F, RevLexLe M X := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (not_nonempty_empty hF).elim
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨M, hM, hmin⟩ := ih hs
      rcases revLexLe_total a M with haM | hMa
      · refine ⟨a, mem_insert_self a s, fun X hX ↦ ?_⟩
        rcases mem_insert.mp hX with rfl | hXs
        · exact revLexLe_refl X
        · exact revLexLe_trans haM (hmin X hXs)
      · refine ⟨M, mem_insert_of_mem hM, fun X hX ↦ ?_⟩
        rcases mem_insert.mp hX with rfl | hXs
        · exact hMa
        · exact hmin X hXs
    · rw [not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, mem_singleton_self a, fun X hX ↦ by
        rw [mem_singleton.mp hX]; exact revLexLe_refl a⟩

private lemma exists_revLex_max (F : Finset (Finset α)) (hF : F.Nonempty) :
    ∃ M ∈ F, ∀ X ∈ F, RevLexLe X M := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (not_nonempty_empty hF).elim
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨M, hM, hmax⟩ := ih hs
      rcases revLexLe_total M a with hMa | haM
      · refine ⟨a, mem_insert_self a s, fun X hX ↦ ?_⟩
        rcases mem_insert.mp hX with rfl | hXs
        · exact revLexLe_refl X
        · exact revLexLe_trans (hmax X hXs) hMa
      · refine ⟨M, mem_insert_of_mem hM, fun X hX ↦ ?_⟩
        rcases mem_insert.mp hX with rfl | hXs
        · exact haM
        · exact hmax X hXs
    · rw [not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, mem_singleton_self a, fun X hX ↦ by
        rw [mem_singleton.mp hX]; exact revLexLe_refl a⟩

/-- Covering of `S.C` by activity intervals: every central set `A ∈ S.C` belongs to
`[B \ IA(B), B ∪ EA(B)]` for some basis `B` of `S`. -/
theorem exists_isBase_mem_activityInterval {A : Finset α} (hA : A ∈ S.C) :
    ∃ B, S.IsBase B ∧ A ∈ S.activityInterval B := by
  classical
  let indA := A.powerset.filter fun I ↦ S.IsIndep I ∧ I.card = S.rk A
  have hindA_ne : indA.Nonempty := by
    obtain ⟨I, hIA, hI, hIcard⟩ := S.exists_isIndep_subset_card_eq_rk hA
    exact ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIA, hI, hIcard⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := exists_revLex_max indA hindA_ne
  rw [mem_filter, mem_powerset] at hI_mem
  obtain ⟨hIA, hI_ind, hI_card⟩ := hI_mem
  let basesI := S.bases.filter fun B ↦ I ⊆ B
  have hbasesI_ne : basesI.Nonempty := by
    obtain ⟨B, hIB, hB⟩ := S.exists_isBase_superset_of_isIndep hI_ind
    exact ⟨B, mem_filter.mpr ⟨mem_bases_iff.mpr hB, hIB⟩⟩
  obtain ⟨B, hB_mem, hB_min⟩ := exists_revLex_min basesI hbasesI_ne
  rw [mem_filter, mem_bases_iff] at hB_mem
  obtain ⟨hB, hIB⟩ := hB_mem
  have hAB_res := S.union_mem_and_rk_eq_of_rk_eq hI_ind.mem_C hA hB.mem_C hIA hIB
    (by rw [hI_ind.rk_eq_card, hI_card])
  refine ⟨B, hB, mem_activityInterval_iff.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    rw [mem_sdiff] at hb
    by_contra hbA
    have hbI : b ∉ I := fun h ↦ hbA (hIA h)
    refine hb.2 (mem_internallyActive_iff.mpr (isInternallyActive_iff_forall_lt.mpr ⟨hb.1, ?_⟩))
    intro x hxE hxb hB'
    have hIB' : I ⊆ insert x (B.erase b) := by
      intro y hyI
      have hyB : y ∈ B := hIB hyI
      have hyb : y ≠ b := fun h ↦ hbI (h ▸ hyI)
      exact mem_insert_of_mem (mem_erase.mpr ⟨hyb, hyB⟩)
    have hB'_mem : insert x (B.erase b) ∈ basesI :=
      mem_filter.mpr ⟨mem_bases_iff.mpr hB', hIB'⟩
    have hle := hB_min (insert x (B.erase b)) hB'_mem
    have hxB : x ∉ B := by
      intro hxB
      have hsub : insert x (B.erase b) ⊆ B := insert_subset hxB (erase_subset b B)
      have heq : B = insert x (B.erase b) := hB'.eq_of_isIndep_subset hB.isIndep hsub
      have hb_in : b ∈ insert x (B.erase b) := heq ▸ hb.1
      rw [mem_insert, mem_erase] at hb_in
      rcases hb_in with hxb' | ⟨hne, _⟩
      · exact hxb.ne' hxb'
      · exact hne rfl
    have hsd : symmDiff B (insert x (B.erase b)) = {b, x} := by
      ext y
      simp only [mem_symmDiff, mem_insert, mem_erase, mem_singleton]
      by_cases hyb : y = b
      · subst hyb; simp [hb.1, hxb.ne']
      · by_cases hyx : y = x
        · subst hyx; simp [hxB, hxb.ne]
        · simp [hyb, hyx]
    rcases hle with heq | ⟨hne, hmax_in⟩
    · have hb_in : b ∈ insert x (B.erase b) := heq ▸ hb.1
      rw [mem_insert, mem_erase] at hb_in
      rcases hb_in with hxb' | ⟨hne', _⟩
      · exact hxb.ne' hxb'
      · exact hne' rfl
    · have hmax_eq : (symmDiff B (insert x (B.erase b))).max' hne = b := by
        refine le_antisymm ?_ (le_max' _ b (by rw [hsd]; simp))
        have hm : (symmDiff B (insert x (B.erase b))).max' hne ∈ ({b, x} : Finset α) :=
          hsd ▸ max'_mem _ hne
        rcases mem_insert.mp hm with h1 | hm'
        · exact h1.le
        · rw [mem_singleton.mp hm']; exact hxb.le
      rw [hmax_eq, mem_insert, mem_erase] at hmax_in
      rcases hmax_in with hbx | ⟨hne', _⟩
      · exact hxb.ne' hbx
      · exact hne' rfl
  · intro e heA
    by_cases heB : e ∈ B
    · exact mem_union_left _ heB
    · refine mem_union_right _ (mem_externallyActive_iff.mpr
        ((S.isExternallyActive_iff_forall_lt hB).mpr ⟨mem_sdiff.mpr ⟨S.subset_ground hA heA, heB⟩,
          S.lower_C hAB_res.1 (insert_subset (mem_union_left B heA) subset_union_right), ?_⟩))
      intro b hbB hbe hB'
      by_cases hbI : b ∈ I
      · have heI : e ∉ I := fun h ↦ heB (hIB h)
        have hI'_sub_B' : insert e (I.erase b) ⊆ insert e (B.erase b) :=
          insert_subset_insert e (erase_subset_erase b hIB)
        have hI'_ind : S.IsIndep (insert e (I.erase b)) := hB'.isIndep.subset hI'_sub_B'
        have hI'_sub_A : insert e (I.erase b) ⊆ A :=
          insert_subset heA ((erase_subset b I).trans hIA)
        have hI'_card : (insert e (I.erase b)).card = S.rk A := by
          have he_n : e ∉ I.erase b := fun h ↦ heI (mem_of_mem_erase h)
          have hpos : 0 < I.card := card_pos.mpr ⟨b, hbI⟩
          rw [card_insert_of_notMem he_n, card_erase_of_mem hbI, hI_card]
          omega
        have hI'_mem : insert e (I.erase b) ∈ indA :=
          mem_filter.mpr ⟨mem_powerset.mpr hI'_sub_A, hI'_ind, hI'_card⟩
        have hle := hI_max (insert e (I.erase b)) hI'_mem
        have hsd : symmDiff (insert e (I.erase b)) I = {e, b} := by
          ext y
          simp only [mem_symmDiff, mem_insert, mem_erase, mem_singleton]
          by_cases hye : y = e
          · subst hye; simp [heI, hbe.ne']
          · by_cases hyb : y = b
            · subst hyb; simp [hbI, hbe.ne]
            · simp [hye, hyb]
        rcases hle with heq | ⟨hne, hmax_in⟩
        · have he_in : e ∈ I := heq ▸ mem_insert_self e _
          exact heI he_in
        · have hmax_eq : (symmDiff (insert e (I.erase b)) I).max' hne = e := by
            refine le_antisymm ?_ (le_max' _ e (by rw [hsd]; simp))
            have hm : (symmDiff (insert e (I.erase b)) I).max' hne ∈ ({e, b} : Finset α) :=
              hsd ▸ max'_mem _ hne
            rcases mem_insert.mp hm with h1 | hm'
            · exact h1.le
            · rw [mem_singleton.mp hm']; exact hbe.le
          exact heI (hmax_eq ▸ hmax_in)
      · have heI : e ∉ I := fun h ↦ heB (hIB h)
        have hsub : insert e I ⊆ insert e (B.erase b) :=
          insert_subset_insert e (subset_erase.mpr ⟨hIB, hbI⟩)
        have hind : S.IsIndep (insert e I) := hB'.isIndep.subset hsub
        have hsubA : insert e I ⊆ A := insert_subset heA hIA
        have hle := S.rk_mono hind.mem_C hA hsubA
        rw [hind.rk_eq_card, card_insert_of_notMem heI, hI_card] at hle
        omega

/-- Ardila (2007), Proposition 9.11: the central complex `S.C` equals the disjoint union of the
activity intervals `[B \ IA(B), B ∪ EA(B)]` over all bases `B ∈ S.bases`. -/
theorem central_eq_biUnion_activityInterval (S : Semimatroid α) :
    S.C = S.bases.biUnion S.activityInterval := by
  ext A
  simp only [mem_biUnion, mem_bases_iff]
  constructor
  · exact S.exists_isBase_mem_activityInterval
  · rintro ⟨B, hB, hA⟩
    exact S.activityInterval_subset_C hB hA

end Activity

/-! ### Comparison and Separation from Matroid Basis Activities -/

section MatroidBridge

variable {α : Type*} [DecidableEq α]

/-- Comparison between semimatroid and matroid external activity: whenever `M : Matroid α` shares
ground set `(S.E : Set α)` and finset bases with `S`, an element `e` is externally active for a
basis `B` in `S` iff `insert e B ∈ S.C` and `e` is externally active for `(B : Set α)` in `M`. -/
theorem isExternallyActive_iff_insert_mem_C_and_matroid [LinearOrder α] {S : Semimatroid α}
    {M : Matroid α} {B : Finset α} {e : α} (hE : M.E = (S.E : Set α))
    (hBases : ∀ B' : Finset α, M.IsBase (B' : Set α) ↔ S.IsBase B') (hB : S.IsBase B) :
    S.IsExternallyActive B e ↔ insert e B ∈ S.C ∧ M.IsExternallyActive (B : Set α) e := by
  rw [S.isExternallyActive_iff_forall_lt hB, Matroid.isExternallyActive_iff, hE]
  have hmem : e ∈ (S.E : Set α) \ (B : Set α) ↔ e ∈ S.E \ B := by
    simp only [Set.mem_sdiff, Finset.mem_coe, mem_sdiff]
  have hexch : (∀ b ∈ (B : Set α), b < e → ¬ M.IsBase (insert e ((B : Set α) \ {b}))) ↔
      ∀ b ∈ B, b < e → ¬ S.IsBase (insert e (B.erase b)) := by
    refine forall_congr' fun b ↦ ?_
    simp only [Finset.mem_coe, ← Finset.coe_erase, ← Finset.coe_insert, hBases]
  rw [hmem, hexch]
  tauto

/-- Comparison between semimatroid and matroid internal activity: whenever `M : Matroid α` shares
ground set `(S.E : Set α)` and finset bases with `S`, `S.IsInternallyActive B e` coincides with
`M.IsInternallyActive (B : Set α) e`. -/
theorem isInternallyActive_iff_matroid [LinearOrder α] {S : Semimatroid α} {M : Matroid α}
    {B : Finset α} {e : α} (hE : M.E = (S.E : Set α))
    (hBases : ∀ B' : Finset α, M.IsBase (B' : Set α) ↔ S.IsBase B') :
    S.IsInternallyActive B e ↔ M.IsInternallyActive (B : Set α) e := by
  rw [isInternallyActive_iff_forall_lt, Matroid.isInternallyActive_iff, hE]
  refine and_congr Finset.mem_coe (forall_congr' fun x ↦ ?_)
  simp only [Finset.mem_coe, ← Finset.coe_erase, ← Finset.coe_insert, hBases]

/-- Independence in `Semimatroid.ofMatroid M` coincides with independence in `M`. -/
theorem isIndep_ofMatroid_iff {M : Matroid α} [M.Finite] {I : Finset α} :
    (ofMatroid M).IsIndep I ↔ M.Indep (I : Set α) :=
  Semimatroid.ofMatroid_isIndep_iff

/-- Bases of `Semimatroid.ofMatroid M` coincide with finite bases of `M`. -/
theorem isBase_ofMatroid_iff {M : Matroid α} [M.Finite] {B : Finset α} :
    (ofMatroid M).IsBase B ↔ M.IsBase (B : Set α) :=
  Semimatroid.ofMatroid_isBase_iff

/-- For any finite matroid `M` and basis `B`, semimatroid external activity in `ofMatroid M`
coincides with `Matroid.IsExternallyActive`. -/
theorem ofMatroid_isExternallyActive_iff [LinearOrder α] {M : Matroid α} [M.Finite]
    {B : Finset α} {e : α} (hB : M.IsBase (B : Set α)) :
    (ofMatroid M).IsExternallyActive B e ↔ M.IsExternallyActive (B : Set α) e := by
  have hE : M.E = ((ofMatroid M).E : Set α) := by simp
  have hB' : (ofMatroid M).IsBase B := isBase_ofMatroid_iff.mpr hB
  rw [isExternallyActive_iff_insert_mem_C_and_matroid hE (fun _ ↦ isBase_ofMatroid_iff.symm) hB']
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rw [mem_ofMatroid_C_iff, Finset.coe_insert]
  exact Set.insert_subset h.1.1 hB.subset_ground

/-- For any finite matroid `M`, semimatroid internal activity in `ofMatroid M` coincides with
`Matroid.IsInternallyActive`. -/
theorem ofMatroid_isInternallyActive_iff [LinearOrder α] {M : Matroid α} [M.Finite]
    {B : Finset α} {e : α} :
    (ofMatroid M).IsInternallyActive B e ↔ M.IsInternallyActive (B : Set α) e :=
  isInternallyActive_iff_matroid (by simp) (fun _ ↦ isBase_ofMatroid_iff.symm)

/-- External activity count of `ofMatroid M` agrees with `Matroid.externalActivity`. -/
theorem ofMatroid_card_externallyActive [LinearOrder α] {M : Matroid α} [M.Finite]
    {B : Finset α} (hB : M.IsBase (B : Set α)) :
    ((ofMatroid M).externallyActive B).card = M.externalActivity (B : Set α) := by
  rw [Matroid.externalActivity_def, ← Set.ncard_coe_finset]
  congr 1
  ext e
  rw [Finset.mem_coe, mem_externallyActive_iff, Set.mem_ofPred_eq]
  exact ofMatroid_isExternallyActive_iff hB

/-- Internal activity count of `ofMatroid M` agrees with `Matroid.internalActivity`. -/
theorem ofMatroid_card_internallyActive [LinearOrder α] {M : Matroid α} [M.Finite]
    {B : Finset α} :
    ((ofMatroid M).internallyActive B).card = M.internalActivity (B : Set α) := by
  rw [Matroid.internalActivity_def, ← Set.ncard_coe_finset]
  congr 1
  ext e
  rw [Finset.mem_coe, mem_internallyActive_iff, Set.mem_ofPred_eq]
  exact ofMatroid_isInternallyActive_iff

/-- Concrete separation witness on `Semimatroid.affineLineExample`: `{1, 2}` is a basis,
`0 ∈ affineLineExample.E \ {1, 2}`, and no `b ∈ {1, 2}` has `b < 0`, yet `0` fails
`affineLineExample.IsExternallyActive {1, 2} 0` because `insert 0 {1, 2} ∉ affineLineExample.C`. -/
theorem affineLineExample_not_isExternallyActive_zero :
    affineLineExample.IsBase ({1, 2} : Finset (Fin 3)) ∧
      (0 : Fin 3) ∈ affineLineExample.E \ ({1, 2} : Finset (Fin 3)) ∧
      (∀ b ∈ ({1, 2} : Finset (Fin 3)), b < 0 →
        ¬ affineLineExample.IsBase (insert 0 (({1, 2} : Finset (Fin 3)).erase b))) ∧
      insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) ∉ affineLineExample.C ∧
      ¬ affineLineExample.IsExternallyActive ({1, 2} : Finset (Fin 3)) 0 := by
  have hB : affineLineExample.IsBase ({1, 2} : Finset (Fin 3)) := by
    rw [isBase_iff_isIndep_card_eq_totalRank, isIndep_def, affineLineExample_C,
      affineLineExample_totalRank]
    simp only [affineLineExample_rk]
    decide
  have hmem : (0 : Fin 3) ∈ affineLineExample.E \ ({1, 2} : Finset (Fin 3)) := by
    rw [affineLineExample_E]
    decide
  have hnotC : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) ∉ affineLineExample.C := by
    rw [affineLineExample_C]
    decide
  refine ⟨hB, hmem, fun b _ hb ↦ (Fin.not_lt_zero b hb).elim, hnotC, fun h ↦ hnotC h.2.1⟩

/-- Genuine mathematical distinction between semimatroid and matroid external activity: there
exists a finite semimatroid `S` (namely `affineLineExample`), a matroid `M` sharing its ground set
and bases, a basis `B`, and `e ∈ S.E \ B` such that `M.IsExternallyActive (B : Set _) e` holds
whereas `S.IsExternallyActive B e` fails. -/
theorem exists_matroid_isExternallyActive_and_not_semimatroid :
    ∃ (S : Semimatroid (Fin 3)) (M : Matroid (Fin 3)) (B : Finset (Fin 3)) (e : Fin 3),
      M.E = (S.E : Set (Fin 3)) ∧
      (∀ B' : Finset (Fin 3), M.IsBase (B' : Set (Fin 3)) ↔ S.IsBase B') ∧
      S.IsBase B ∧ M.IsExternallyActive (B : Set (Fin 3)) e ∧ ¬ S.IsExternallyActive B e := by
  have hdisjE : Disjoint (Matroid.unifOn ({0, 1} : Set (Fin 3)) 1).E
      (Matroid.freeOn ({2} : Set (Fin 3))).E := by
    rw [Matroid.unifOn_ground, Matroid.freeOn_ground, Set.disjoint_left]
    intro x hx
    rcases hx with rfl | rfl <;> decide
  let M : Matroid (Fin 3) :=
    (Matroid.unifOn ({0, 1} : Set (Fin 3)) 1).disjointSum
      (Matroid.freeOn ({2} : Set (Fin 3))) hdisjE
  have hE : M.E = (affineLineExample.E : Set (Fin 3)) := by
    simp only [M, Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.freeOn_ground,
      affineLineExample_E, Finset.coe_univ]
    ext x
    fin_cases x <;> simp
  have h12 : (1 : ℕ∞) ≤ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)).encard := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.encard_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  have hBases : ∀ B' : Finset (Fin 3),
      M.IsBase (B' : Set (Fin 3)) ↔ affineLineExample.IsBase B' := by
    intro B'
    rw [Matroid.disjointSum_isBase_iff, Matroid.unifOn_ground, Matroid.freeOn_ground,
      show ({0, 1} : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) by simp,
      show ({2} : Set (Fin 3)) = (({2} : Finset (Fin 3)) : Set (Fin 3)) by simp,
      Matroid.unifOn_isBase_iff_of_le h12, Matroid.freeOn_isBase_iff,
      ← Finset.coe_inter, ← Finset.coe_inter, ← Finset.coe_union,
      Finset.coe_subset, Finset.coe_inj, Finset.coe_subset,
      Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj,
      isBase_iff_isIndep_card_eq_totalRank, isIndep_def,
      affineLineExample_C, affineLineExample_totalRank]
    simp only [affineLineExample_rk]
    revert B'
    decide
  refine ⟨affineLineExample, M, {1, 2}, 0, hE, hBases,
    affineLineExample_not_isExternallyActive_zero.1, ?_,
    affineLineExample_not_isExternallyActive_zero.2.2.2.2⟩
  rw [Matroid.isExternallyActive_iff, hE, affineLineExample_E]
  refine ⟨by simp, fun b _ hlt ↦ (Fin.not_lt_zero b hlt).elim⟩

end MatroidBridge

section Witnesses

/-- Positive witness for `Matroid.Semimatroid.IsExternallyActive` on any nontrivial linear
order: embedding the rank-`1` uniform matroid on `{x, y}` (`x < y`) via `ofMatroid` yields a
finite semimatroid with basis `{y}` and externally active element `x`. -/
theorem exists_semimatroid_isExternallyActive (α : Type*) [DecidableEq α] [LinearOrder α]
    [Nontrivial α] :
    ∃ (S : Semimatroid α) (B : Finset α) (e : α), S.IsBase B ∧ S.IsExternallyActive B e := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm (lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm)
  let M := Matroid.unifOn ({x, y} : Set α) 1
  have : M.Finite :=
    ⟨by rw [Matroid.unifOn_ground]; exact (Set.finite_singleton y).insert x⟩
  have h12 : (1 : ℕ∞) ≤ ({x, y} : Set α).encard := by
    rw [Set.encard_pair hlt.ne]
    norm_num
  have hBy : M.IsBase (({y} : Finset α) : Set α) := by
    rw [Finset.coe_singleton, Matroid.unifOn_isBase_iff_of_le h12]
    exact ⟨Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem x rfl), Set.encard_singleton y⟩
  have hact : M.IsExternallyActive (({y} : Finset α) : Set α) x := by
    rw [Matroid.isExternallyActive_iff, Matroid.unifOn_ground, Finset.coe_singleton]
    refine ⟨⟨Set.mem_insert x {y}, fun h ↦ hlt.ne (Set.mem_singleton_iff.mp h)⟩,
      fun b hb hbx _ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hb] at hbx
    exact (hlt.trans hbx).false
  exact ⟨ofMatroid M, {y}, x, isBase_ofMatroid_iff.mpr hBy,
    (ofMatroid_isExternallyActive_iff hBy).mpr hact⟩

end Witnesses

end Matroid.Semimatroid
