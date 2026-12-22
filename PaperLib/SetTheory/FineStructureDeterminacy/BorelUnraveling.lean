module

public import PaperLib.SetTheory.FineStructureDeterminacy.BorelCovering

/-!
# Closed-Unraveling Tree and Least Fixed Points for Borel Determinacy

Core tree combinatorics for Martin's closed-unraveling theorem
(Martin 1985, J. Symbolic Logic 50(4), 926–937; Kechris §20.B, Lemma 20.7):
1. **Least fixed points of monotone set operators (`lfp`, `lfpRank`)**: Hartogs stabilization and
   strict ordinal-rank descent on `Set X` (`X : Type 0`).
2. **Closed-unraveling tree (`unravelTree`)**: for every pruned tree `T`, subtree `S ≤ T.tree`,
   and depth `k : ℕ`, constructs the pruned tree `unravelTree T S k` (strictly in `Type 0`), proves
   that `Tree.body S` pulls back to a clopen set `isClopenIn_unravelTree`, and provides lifting
   and strategy-move lemmas used by the Player I and Player II pushforward constructions.

## Main declarations
* `Descriptive.lfp`, `Descriptive.lfpRank`, `Descriptive.lfpRank_step`.
* `Descriptive.IsQuasiOne`, `Descriptive.IsQuasiTwo`.
* `Descriptive.UnravelAlpha`, `Descriptive.unravelProj`, `Descriptive.unravelTree`.
* `Descriptive.isClopenIn_unravelTree`, `Descriptive.liftWord`.
-/

@[expose] public section

open Cardinal Function Order PiNat Set

namespace Descriptive

section LeastFixedPoint

variable {X : Type 0}

/-- Transfinite ordinal iterate of a set operator `F : Set X → Set X`. -/
noncomputable def lfpStage (F : Set X → Set X) (α : Ordinal.{0}) : Set X :=
  Ordinal.limitRecOn α ∅ (fun _ S ↦ S ∪ F S) (fun o _ f ↦ ⋃ β : Iio o, f β.val β.property)

private lemma lfpStage_zero (F : Set X → Set X) : lfpStage F 0 = ∅ :=
  Ordinal.limitRecOn_zero _ _ _

private lemma lfpStage_add_one (F : Set X → Set X) (α : Ordinal.{0}) :
    lfpStage F (α + 1) = lfpStage F α ∪ F (lfpStage F α) :=
  Ordinal.limitRecOn_add_one α _ _ _

private lemma lfpStage_limit (F : Set X → Set X) {o : Ordinal.{0}} (ho : IsSuccLimit o) :
    lfpStage F o = ⋃ β < o, lfpStage F β := by
  rw [lfpStage, Ordinal.limitRecOn_limit _ _ _ _ ho]; ext x; simp [lfpStage]

private lemma lfpStage_mono (F : Set X → Set X) {α β : Ordinal.{0}} (h : α ≤ β) :
    lfpStage F α ⊆ lfpStage F β := by
  induction β using Ordinal.limitRecOn with
  | zero => obtain rfl : α = 0 := nonpos_iff_eq_zero.mp h; exact Subset.rfl
  | add_one _ ih =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (ih (Order.lt_succ_iff.mp hlt)).trans
        (by rw [lfpStage_add_one]; exact subset_union_left)
    · exact Subset.rfl
  | limit _ hlim _ =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · intro x hx; rw [lfpStage_limit F hlim]; exact mem_iUnion₂.mpr ⟨α, hlt, hx⟩
    · exact Subset.rfl

/-- Least fixed point of a set operator `F : Set X → Set X`, defined as the union of its
transfinite ordinal iterates. -/
def lfp (F : Set X → Set X) : Set X :=
  { x : X | ∃ α : Ordinal.{0}, x ∈ lfpStage F α }

private lemma lfpStage_eq_of_stabilize (F : Set X → Set X) {α : Ordinal.{0}}
    (hst : lfpStage F (α + 1) = lfpStage F α) {β : Ordinal.{0}} (hαβ : α ≤ β) :
    lfpStage F β = lfpStage F α := by
  induction β using Ordinal.limitRecOn with
  | zero => obtain rfl : α = 0 := nonpos_iff_eq_zero.mp hαβ; rfl
  | add_one _ ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · rw [lfpStage_add_one, ih (Order.lt_succ_iff.mp hlt), ← lfpStage_add_one, hst]
    · rfl
  | limit _ hlim ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · refine Subset.antisymm ?_ (lfpStage_mono F hlt.le)
      rw [lfpStage_limit F hlim]; refine iUnion₂_subset fun δ hδ ↦ ?_
      rcases le_total α δ with hαδ | hδα
      · rw [ih δ hδ hαδ]
      · exact lfpStage_mono F hδα
    · rfl

private lemma exists_lfpStage_stabilize (F : Set X → Set X) :
    ∃ α : Ordinal.{0}, lfpStage F (α + 1) = lfpStage F α ∧ lfp F = lfpStage F α := by
  classical
  let Ω : Ordinal.{0} := (Order.succ (#X)).ord
  by_contra hno
  let val : Ω.ToType → Ordinal.{0} := fun x ↦ (Ordinal.ToType.mk.symm x).val
  have hstep (x : Ω.ToType) : (lfpStage F (val x + 1) \ lfpStage F (val x)).Nonempty := by
    rw [← ne_empty_iff_nonempty]; intro hemp
    have heq : lfpStage F (val x + 1) = lfpStage F (val x) :=
      Subset.antisymm (sdiff_eq_empty.mp hemp)
        (by rw [lfpStage_add_one]; exact subset_union_left)
    have hinf : lfp F = lfpStage F (val x) := by
      refine Subset.antisymm (fun z ⟨β, hz⟩ ↦ ?_) (fun z hz ↦ ⟨val x, hz⟩)
      rcases le_total (val x) β with hle | hle
      · rwa [lfpStage_eq_of_stabilize F heq hle] at hz
      · exact lfpStage_mono F hle hz
    exact hno ⟨val x, heq, hinf⟩
  let g : Ω.ToType → X := fun x ↦ (hstep x).choose
  have hg_inj : Injective g := fun x₁ x₂ h ↦ by
    rcases lt_trichotomy (val x₁) (val x₂) with hlt | heq | hgt
    · have h1 : g x₁ ∈ lfpStage F (val x₂) :=
        lfpStage_mono F (Order.succ_le_iff.mpr hlt) (hstep x₁).choose_spec.1
      rw [h] at h1
      exact False.elim ((hstep x₂).choose_spec.2 h1)
    · exact Ordinal.ToType.mk.symm.injective (Subtype.ext heq)
    · have h2 : g x₂ ∈ lfpStage F (val x₁) :=
        lfpStage_mono F (Order.succ_le_iff.mpr hgt) (hstep x₂).choose_spec.1
      rw [← h] at h2
      exact False.elim ((hstep x₁).choose_spec.2 h2)
  have hcard : Order.succ (#X) ≤ #X := by
    simpa [Ω, Cardinal.mk_toType, Cardinal.card_ord] using Cardinal.mk_le_of_injective hg_inj
  exact not_lt_of_ge hcard (Order.lt_succ (#X))

/-- Closure of `lfp F` under `F`. -/
lemma apply_subset_lfp (F : Set X → Set X) : F (lfp F) ⊆ lfp F := by
  obtain ⟨α, hst, hinf⟩ := exists_lfpStage_stabilize F
  rw [hinf]
  intro x hx
  rw [← hst, lfpStage_add_one]
  exact Or.inr hx

/-- Least ordinal stage at which `x` enters `lfp F`. -/
noncomputable def lfpRank (F : Set X → Set X) (x : X) : Ordinal.{0} :=
  sInf { α : Ordinal.{0} | x ∈ lfpStage F α }

/-- Strict ordinal-rank descent for elements of `lfp F` when `F` is monotone. -/
lemma lfpRank_step {F : Set X → Set X} (hF : Monotone F) {x : X} (hx : x ∈ lfp F) :
    x ∈ F { y : X | y ∈ lfp F ∧ lfpRank F y < lfpRank F x } := by
  let η : Ordinal.{0} := lfpRank F x
  have hmem : x ∈ lfpStage F η := csInf_mem (s := { α : Ordinal.{0} | x ∈ lfpStage F α }) hx
  rcases Ordinal.zero_or_succ_or_isSuccLimit η with hzero | ⟨β, hsucc⟩ | hlim
  · rw [hzero, lfpStage_zero] at hmem; exact False.elim hmem
  · have hη : η = β + 1 := hsucc.symm
    have hβ_lt : β < η := by rw [hη]; exact Order.lt_succ β
    have hnot : x ∉ lfpStage F β := fun h ↦ not_le_of_gt hβ_lt (csInf_le' h)
    rw [hη, lfpStage_add_one] at hmem
    have hxF : x ∈ F (lfpStage F β) := hmem.resolve_left hnot
    have hsub : lfpStage F β ⊆ { y : X | y ∈ lfp F ∧ lfpRank F y < lfpRank F x } :=
      fun y hy ↦ ⟨⟨β, hy⟩,
        (csInf_le' (s := { α : Ordinal.{0} | y ∈ lfpStage F α }) hy).trans_lt hβ_lt⟩
    exact hF hsub hxF
  · rw [lfpStage_limit F hlim] at hmem
    rcases mem_iUnion₂.mp hmem with ⟨β, hβη, hβ⟩
    exact False.elim
      (not_le_of_gt hβη (csInf_le' (s := { α : Ordinal.{0} | x ∈ lfpStage F α }) hβ))

end LeastFixedPoint

section QuasistrategiesAndUnravelTree

/-- A quasistrategy `Q ≤ T.tree` for Player I in `T` starting at a node `r ∈ T.tree`. -/
def IsQuasiOne (T : PrunedTree) (r : List T.Alpha) (Q : Descriptive.tree T.Alpha) : Prop :=
  Q ≤ T.tree ∧ r ∈ Q ∧
    (∀ w ∈ Q, w <+: r ∨ r <+: w) ∧
    (∀ w ∈ Q, r <+: w → Even w.length → ∃ a : T.Alpha, w ++ [a] ∈ Q) ∧
    (∀ w ∈ Q, r <+: w → Odd w.length → ∀ b : T.Alpha, w ++ [b] ∈ T.tree → w ++ [b] ∈ Q)

/-- A quasistrategy `Q' ≤ Q` for Player II inside `Q` starting at a node `q ∈ Q`. -/
def IsQuasiTwo {α : Type 0} (Q : Descriptive.tree α) (q : List α)
    (Q' : Descriptive.tree α) : Prop :=
  Q' ≤ Q ∧ q ∈ Q' ∧
    (∀ w ∈ Q', w <+: q ∨ q <+: w) ∧
    (∀ w ∈ Q', q <+: w → Even w.length → ∀ a : α, w ++ [a] ∈ Q → w ++ [a] ∈ Q') ∧
    (∀ w ∈ Q', q <+: w → Odd w.length → ∃ b : α, w ++ [b] ∈ Q')

private lemma IsQuasiOne.exists_ext {T : PrunedTree} {r : List T.Alpha}
    {Q : Descriptive.tree T.Alpha} (hQ : IsQuasiOne T r Q) {w : List T.Alpha}
    (hw : w ∈ Q) (hrw : r <+: w) : ∃ a : T.Alpha, w ++ [a] ∈ Q := by
  rcases Nat.even_or_odd w.length with he | ho
  · exact hQ.2.2.2.1 w hw hrw he
  · obtain ⟨b, hb⟩ := T.pruned (hQ.1 hw)
    exact ⟨b, hQ.2.2.2.2 w hw hrw ho b hb⟩

private lemma IsQuasiTwo.exists_ext {T : PrunedTree} {r q : List T.Alpha}
    {Q Q' : Descriptive.tree T.Alpha} (hQ : IsQuasiOne T r Q) (hrq : r <+: q)
    (hQ' : IsQuasiTwo Q q Q') {w : List T.Alpha} (hw : w ∈ Q') (hqw : q <+: w) :
    ∃ a : T.Alpha, w ++ [a] ∈ Q' := by
  rcases Nat.even_or_odd w.length with he | ho
  · obtain ⟨a, ha⟩ := hQ.exists_ext (hQ'.1 hw) (hrq.trans hqw)
    exact ⟨a, hQ'.2.2.2.1 w hw hqw he a ha⟩
  · exact hQ'.2.2.2.2 w hw hqw ho

lemma prefix_or_prefix_of_prefix_append {α : Type*} {x y z : List α}
    (hx : x <+: z) (hy : y <+: z) : x <+: y ∨ y <+: x := by
  rcases le_total x.length y.length with hle | hle
  · left
    rw [List.prefix_iff_eq_take] at hx hy ⊢
    calc x = z.take x.length := hx
      _ = (z.take y.length).take x.length := by rw [List.take_take, Nat.min_eq_left hle]
      _ = y.take x.length := by rw [← hy]
  · right
    rw [List.prefix_iff_eq_take] at hx hy ⊢
    calc y = z.take y.length := hy
      _ = (z.take x.length).take y.length := by rw [List.take_take, Nat.min_eq_left hle]
      _ = x.take y.length := by rw [← hx]

private def fullSubtree {α : Type 0} (U : Descriptive.tree α) (r : List α) :
    Descriptive.tree α where
  val := { w : List α | w ∈ U ∧ (w <+: r ∨ r <+: w) }
  property := fun w a ⟨hwa, hcomp⟩ ↦ by
    refine ⟨Tree.mem_of_append hwa, ?_⟩
    rcases hcomp with hle | hge
    · exact Or.inl ((List.prefix_append w [a]).trans hle)
    · exact prefix_or_prefix_of_prefix_append (List.prefix_append w [a]) hge

private lemma isQuasiOne_fullSubtree (T : PrunedTree) {r : List T.Alpha} (hr : r ∈ T.tree) :
    IsQuasiOne T r (fullSubtree T.tree r) := by
  refine ⟨fun _ h ↦ h.1, ⟨hr, Or.inl List.prefix_rfl⟩, fun _ h ↦ h.2, ?_, ?_⟩
  · intro w hw hrw _
    obtain ⟨a, ha⟩ := T.pruned hw.1
    exact ⟨a, ha, Or.inr (hrw.trans (List.prefix_append w [a]))⟩
  · intro w _ hrw _ b hb
    exact ⟨hb, Or.inr (hrw.trans (List.prefix_append w [b]))⟩

/-- Alphabet of the closed-unraveling tree for a pruned tree `T`. Lives strictly in `Type 0`. -/
inductive UnravelAlpha (T : PrunedTree) : Type 0
  | base (a : T.Alpha)
  | move1 (a : T.Alpha) (Q : Descriptive.tree T.Alpha)
  | move2A (a : T.Alpha) (u : List T.Alpha)
  | move2B (a : T.Alpha) (Q' : Descriptive.tree T.Alpha)

/-- Letter projection forgetting the auxiliary unraveling annotations at moves `2k` and `2k + 1`. -/
def unravelProj {T : PrunedTree} : UnravelAlpha T → T.Alpha
  | .base a => a
  | .move1 a _ => a
  | .move2A a _ => a
  | .move2B a _ => a

@[simp] lemma unravelProj_base {T : PrunedTree} (a : T.Alpha) :
    unravelProj (.base a : UnravelAlpha T) = a := rfl

@[simp] lemma unravelProj_move1 {T : PrunedTree} (a : T.Alpha) (Q : Descriptive.tree T.Alpha) :
    unravelProj (.move1 a Q : UnravelAlpha T) = a := rfl

@[simp] lemma unravelProj_move2A {T : PrunedTree} (a : T.Alpha) (u : List T.Alpha) :
    unravelProj (.move2A a u : UnravelAlpha T) = a := rfl

@[simp] lemma unravelProj_move2B {T : PrunedTree} (a : T.Alpha) (Q' : Descriptive.tree T.Alpha) :
    unravelProj (.move2B a Q' : UnravelAlpha T) = a := rfl

/-- Membership predicate of the closed-unraveling tree `unravelTree T S k` (Kechris Lemma 20.7). -/
def UnravelNode (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (s : List (UnravelAlpha T)) : Prop :=
  let t := s.map unravelProj
  t ∈ T.tree ∧
  (∀ i : ℕ, (hi : i < s.length) → i ≠ 2 * k → i ≠ 2 * k + 1 →
    s[i] = .base (t[i]'(by simpa [t] using hi))) ∧
  (∀ h2k : 2 * k < s.length, ∃ Q : Descriptive.tree T.Alpha,
    s[2 * k] = .move1 (t[2 * k]'(by simpa [t] using h2k)) Q ∧
    IsQuasiOne T (t.take (2 * k + 1)) Q ∧
    (∀ h2k1 : 2 * k + 1 < s.length,
      (∃ u : List T.Alpha,
        s[2 * k + 1] = .move2A (t[2 * k + 1]'(by simpa [t] using h2k1)) u ∧
        u ∈ Q ∧ t.take (2 * k + 2) <+: u ∧ u ∉ S ∧ t ∈ Q ∧ (t <+: u ∨ u <+: t)) ∨
      (∃ Q' : Descriptive.tree T.Alpha,
        s[2 * k + 1] = .move2B (t[2 * k + 1]'(by simpa [t] using h2k1)) Q' ∧
        IsQuasiTwo Q (t.take (2 * k + 2)) Q' ∧ Q' ≤ S ∧ t ∈ Q')))

lemma unravelNode_append {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {s : List (UnravelAlpha T)} {c : UnravelAlpha T} (h : UnravelNode T S k (s ++ [c])) :
    UnravelNode T S k s := by
  rcases h with ⟨ht', hbase', h2k'⟩
  have hts : (s ++ [c]).map unravelProj = s.map unravelProj ++ [unravelProj c] := by simp
  refine ⟨Tree.mem_of_append (hts ▸ ht'), ?_, ?_⟩
  · intro i hi hne1 hne2
    have h1 := hbase' i (by simp; omega) hne1 hne2
    simp only [List.getElem_map, List.getElem_append_left hi] at h1 ⊢
    exact h1
  · intro h2k
    obtain ⟨Q, hm1, hQ1, h2k1'⟩ := h2k' (by simp; omega)
    have htake1 : ((s ++ [c]).map unravelProj).take (2 * k + 1) =
        (s.map unravelProj).take (2 * k + 1) := by
      rw [hts, List.take_append_of_le_length (by simp; omega)]
    refine ⟨Q, ?_, htake1 ▸ hQ1, ?_⟩
    · simp only [List.getElem_map, List.getElem_append_left h2k] at hm1 ⊢; exact hm1
    intro h2k1
    have htake2 : ((s ++ [c]).map unravelProj).take (2 * k + 2) =
        (s.map unravelProj).take (2 * k + 2) := by
      rw [hts, List.take_append_of_le_length (by simp; omega)]
    rcases h2k1' (by simp; omega) with ⟨u, hm2, huQ, hpre, huS, ht'Q, hcomp⟩ |
        ⟨Q', hm2, hQ2, hQ'S, ht'Q'⟩
    · refine Or.inl ⟨u, ?_,
        huQ, htake2 ▸ hpre, huS, Tree.mem_of_append (hts ▸ ht'Q), ?_⟩
      · simp only [List.getElem_map, List.getElem_append_left h2k1] at hm2 ⊢; exact hm2
      rcases hcomp with hle | hge
      · exact Or.inl ((List.prefix_append _ _).trans (hts ▸ hle))
      · exact prefix_or_prefix_of_prefix_append (List.prefix_append _ _) (hts ▸ hge)
    · refine Or.inr ⟨Q', ?_, htake2 ▸ hQ2, hQ'S, Tree.mem_of_append (hts ▸ ht'Q')⟩
      simp only [List.getElem_map, List.getElem_append_left h2k1] at hm2 ⊢; exact hm2

/-- Underlying descriptive tree of the closed unraveling. -/
def unravelRawTree (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ) :
    Descriptive.tree (UnravelAlpha T) :=
  ⟨{ s | UnravelNode T S k s }, fun _ _ h ↦ unravelNode_append h⟩

lemma unravelNode_le_iff {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {s : List (UnravelAlpha T)} (hlen : s.length ≤ 2 * k) :
    s ∈ unravelRawTree T S k ↔
      s.map unravelProj ∈ T.tree ∧ s = (s.map unravelProj).map .base := by
  refine ⟨fun ⟨ht, hbase, _⟩ ↦ ⟨ht, List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_⟩,
    fun ⟨ht, hseq⟩ ↦ ?_⟩
  · simpa using hbase i hi₁ (by omega) (by omega)
  · refine ⟨ht, fun i hi _ _ ↦ ?_, fun h2k ↦ absurd h2k (by omega)⟩
    have := congrArg (fun l ↦ l[i]?) hseq
    simpa [List.getElem?_eq_getElem, hi] using this

lemma unravelRawTree_nonempty (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ) :
    [] ∈ unravelRawTree T S k :=
  (unravelNode_le_iff (by simp)).mpr ⟨T.nonempty, rfl⟩

lemma unravelRawTree_isPruned (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ) :
    Tree.IsPruned (unravelRawTree T S k) := by
  intro s hs
  rcases lt_trichotomy s.length (2 * k) with hlt | heq | hgt
  · obtain ⟨ht, hseq⟩ := (unravelNode_le_iff hlt.le).mp hs
    obtain ⟨a, ha⟩ := T.pruned ht
    refine ⟨.base a, (unravelNode_le_iff (by simp; omega)).mpr ⟨by simpa using ha, ?_⟩⟩
    simp [← hseq]
  · obtain ⟨ht, hseq⟩ := (unravelNode_le_iff heq.le).mp hs
    obtain ⟨a, ha⟩ := T.pruned ht
    let Q := fullSubtree T.tree (s.map unravelProj ++ [a])
    refine ⟨.move1 a Q, ?_⟩
    have hmap : (s ++ [UnravelAlpha.move1 a Q]).map unravelProj = s.map unravelProj ++ [a] := by
      simp
    refine ⟨hmap ▸ ha, ?_, ?_⟩
    · intro i hi hne1 hne2
      have hilt : i < s.length := by simp at hi; omega
      have h1 := congrArg (fun l ↦ l[i]?) hseq
      simp only [List.getElem?_eq_getElem, hilt, List.length_map, List.getElem_map] at h1
      simp only [List.getElem_map, List.getElem_append_left hilt]
      exact Option.some.inj h1
    · intro _
      refine ⟨Q, ?_, ?_, fun h2k1 ↦ absurd h2k1 (by simp [heq])⟩
      · simp [← heq]
      · have htake : ((s ++ [UnravelAlpha.move1 a Q]).map unravelProj).take (2 * k + 1) =
            s.map unravelProj ++ [a] := by
          rw [hmap, List.take_of_length_le (by simp [heq])]
        rw [htake]; exact isQuasiOne_fullSubtree T ha
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
    · rcases hs with ⟨ht, hbase, h2k⟩
      obtain ⟨Q, hm1, hQ1, _⟩ := h2k (by omega)
      have ht_len : (s.map unravelProj).length = 2 * k + 1 := by simp [← heq1]
      have htake_eq : (s.map unravelProj).take (2 * k + 1) = s.map unravelProj :=
        List.take_of_length_le (by omega)
      rw [htake_eq] at hQ1
      by_cases hex : ∃ u ∈ Q, s.map unravelProj <+: u ∧ 2 * k + 2 ≤ u.length ∧ u ∉ S
      · rcases hex with ⟨u, huQ, hpre, hulen, huS⟩
        let b : T.Alpha := u[2 * k + 1]'(by omega)
        have hpre2 : s.map unravelProj ++ [b] <+: u := by
          rw [List.prefix_iff_eq_take] at hpre ⊢
          have h1 : u.take (2 * k + 1) = s.map unravelProj := by simpa [ht_len] using hpre.symm
          rw [show (s.map unravelProj ++ [b]).length = (2 * k + 1) + 1 by simp [ht_len],
            List.take_succ_eq_append_getElem (by omega), h1]
        have htbQ : s.map unravelProj ++ [b] ∈ Q := Tree.mem_of_prefix hpre2 huQ
        have hmap : (s ++ [UnravelAlpha.move2A b u]).map unravelProj =
            s.map unravelProj ++ [b] := by simp
        refine ⟨.move2A b u, hmap ▸ hQ1.1 htbQ, ?_, ?_⟩
        · intro i hi hne1 hne2
          have hilt : i < s.length := by simp at hi; omega
          have h1 := hbase i hilt hne1 hne2
          simp only [List.getElem_map, List.getElem_append_left hilt] at h1 ⊢
          exact h1
        · intro _
          have htake1 : ((s ++ [UnravelAlpha.move2A b u]).map unravelProj).take (2 * k + 1) =
              s.map unravelProj := by rw [hmap, ← ht_len, List.take_left]
          have htake2 : ((s ++ [UnravelAlpha.move2A b u]).map unravelProj).take (2 * k + 2) =
              s.map unravelProj ++ [b] := by
            rw [hmap, List.take_of_length_le (by simp [ht_len])]
          have h2k_lt : 2 * k < s.length := by omega
          refine ⟨Q, ?_,
            htake1 ▸ hQ1, fun _ ↦ Or.inl ⟨u, ?_, huQ, htake2 ▸ hpre2, huS, hmap ▸ htbQ,
              Or.inl (hmap ▸ hpre2)⟩⟩
          · simp only [List.getElem_map, List.getElem_append_left h2k_lt] at hm1 ⊢; exact hm1
          · simp [← heq1]
      · push Not at hex
        obtain ⟨b, hbT⟩ := T.pruned ht
        have htbQ : s.map unravelProj ++ [b] ∈ Q :=
          hQ1.2.2.2.2 _ hQ1.2.1 List.prefix_rfl ⟨k, by omega⟩ b hbT
        let Q' := fullSubtree Q (s.map unravelProj ++ [b])
        have hQ'S : Q' ≤ S := by
          intro w ⟨hwQ, hcomp⟩
          have htbS : s.map unravelProj ++ [b] ∈ S :=
            hex _ htbQ (List.prefix_append _ _) (by simp [ht_len])
          rcases hcomp with hle | hge
          · exact Tree.mem_of_prefix hle htbS
          · exact hex w hwQ ((List.prefix_append _ _).trans hge)
              (by have := hge.length_le; simp [ht_len] at this; omega)
        have hQ2 : IsQuasiTwo Q (s.map unravelProj ++ [b]) Q' := by
          refine ⟨fun _ h ↦ h.1, ⟨htbQ, Or.inl List.prefix_rfl⟩, fun _ h ↦ h.2, ?_, ?_⟩
          · intro w _ hqw _ a haQ
            exact ⟨haQ, Or.inr (hqw.trans (List.prefix_append w [a]))⟩
          · intro w hw hqw _
            obtain ⟨a, ha⟩ := hQ1.exists_ext hw.1 ((List.prefix_append _ _).trans hqw)
            exact ⟨a, ha, Or.inr (hqw.trans (List.prefix_append w [a]))⟩
        have hmap : (s ++ [UnravelAlpha.move2B b Q']).map unravelProj =
            s.map unravelProj ++ [b] := by simp
        refine ⟨.move2B b Q', hmap ▸ hbT, ?_, ?_⟩
        · intro i hi hne1 hne2
          have hilt : i < s.length := by simp at hi; omega
          have h1 := hbase i hilt hne1 hne2
          simp only [List.getElem_map, List.getElem_append_left hilt] at h1 ⊢
          exact h1
        · intro _
          have htake1 : ((s ++ [UnravelAlpha.move2B b Q']).map unravelProj).take (2 * k + 1) =
              s.map unravelProj := by rw [hmap, ← ht_len, List.take_left]
          have htake2 : ((s ++ [UnravelAlpha.move2B b Q']).map unravelProj).take (2 * k + 2) =
              s.map unravelProj ++ [b] := by
            rw [hmap, List.take_of_length_le (by simp [ht_len])]
          have h2k_lt : 2 * k < s.length := by omega
          refine ⟨Q, ?_,
            htake1 ▸ hQ1, fun _ ↦ Or.inr ⟨Q', ?_, htake2 ▸ hQ2, hQ'S, hmap ▸ hQ2.2.1⟩⟩
          · simp only [List.getElem_map, List.getElem_append_left h2k_lt] at hm1 ⊢; exact hm1
          · simp [← heq1]
    · rcases hs with ⟨ht, hbase, h2k⟩
      obtain ⟨Q, hm1, hQ1, h2k1⟩ := h2k (by omega)
      have htake1_pre : (s.map unravelProj).take (2 * k + 1) <+: s.map unravelProj :=
        List.take_prefix _ _
      have htake2_pre : (s.map unravelProj).take (2 * k + 2) <+: s.map unravelProj :=
        List.take_prefix _ _
      have h2k_lt : 2 * k < s.length := by omega
      have h2k1_lt : 2 * k + 1 < s.length := by omega
      rcases h2k1 (by omega) with ⟨u, hm2, huQ, hpre, huS, htQ, hcomp⟩ |
          ⟨Q', hm2, hQ2, hQ'S, htQ'⟩
      · have hex_a : ∃ a : T.Alpha, s.map unravelProj ++ [a] ∈ Q ∧
            (s.map unravelProj ++ [a] <+: u ∨ u <+: s.map unravelProj ++ [a]) := by
          rcases lt_or_ge (s.map unravelProj).length u.length with hlt_u | hge_u
          · have htu : s.map unravelProj <+: u := hcomp.elim id fun h ↦
              False.elim (not_le_of_gt hlt_u h.length_le)
            refine ⟨u[(s.map unravelProj).length]'hlt_u, ?_, ?_⟩
            · have hnext : s.map unravelProj ++ [u[(s.map unravelProj).length]'hlt_u] <+: u := by
                rw [List.prefix_iff_eq_take] at htu ⊢
                rw [List.length_append, List.length_singleton,
                  List.take_succ_eq_append_getElem hlt_u, ← htu]
              exact Tree.mem_of_prefix hnext huQ
            · left
              rw [List.prefix_iff_eq_take] at htu ⊢
              rw [List.length_append, List.length_singleton,
                List.take_succ_eq_append_getElem hlt_u, ← htu]
          · have hut : u <+: s.map unravelProj := hcomp.elim
              (fun h ↦ by
                have heq_l : (s.map unravelProj).length = u.length :=
                  le_antisymm h.length_le hge_u
                rw [List.prefix_iff_eq_take] at h
                have h' : s.map unravelProj = u := by simpa [heq_l] using h
                rw [h']) id
            obtain ⟨a, ha⟩ := hQ1.exists_ext htQ htake1_pre
            exact ⟨a, ha, Or.inr (hut.trans (List.prefix_append _ _))⟩
        rcases hex_a with ⟨a, haQ, hcomp'⟩
        have hmap : (s ++ [UnravelAlpha.base a]).map unravelProj = s.map unravelProj ++ [a] := by
          simp
        refine ⟨.base a, hmap ▸ hQ1.1 haQ, ?_, ?_⟩
        · intro i hi hne1 hne2
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
          · have h1 := hbase i hilt hne1 hne2
            simp only [List.getElem_map, List.getElem_append_left hilt] at h1 ⊢
            exact h1
          · simp
        · intro _
          have htake1 : ((s ++ [UnravelAlpha.base a]).map unravelProj).take (2 * k + 1) =
              (s.map unravelProj).take (2 * k + 1) := by
            rw [hmap, List.take_append_of_le_length (by simp; omega)]
          have htake2 : ((s ++ [UnravelAlpha.base a]).map unravelProj).take (2 * k + 2) =
              (s.map unravelProj).take (2 * k + 2) := by
            rw [hmap, List.take_append_of_le_length (by simp; omega)]
          refine ⟨Q, ?_, htake1 ▸ hQ1, fun _ ↦ Or.inl ⟨u, ?_,
              huQ, htake2 ▸ hpre, huS, hmap ▸ haQ, hmap ▸ hcomp'⟩⟩
          · simp only [List.getElem_map, List.getElem_append_left h2k_lt] at hm1 ⊢; exact hm1
          · simp only [List.getElem_map, List.getElem_append_left h2k1_lt] at hm2 ⊢; exact hm2
      · have hrq : (s.map unravelProj).take (2 * k + 1) <+:
            (s.map unravelProj).take (2 * k + 2) := by
          rw [List.prefix_iff_eq_take, List.length_take, Nat.min_eq_left (by simp; omega),
            List.take_take, Nat.min_eq_left (by omega)]
        obtain ⟨a, haQ'⟩ := hQ2.exists_ext hQ1 hrq htQ' htake2_pre
        have hmap : (s ++ [UnravelAlpha.base a]).map unravelProj = s.map unravelProj ++ [a] := by
          simp
        refine ⟨.base a, hmap ▸ hQ1.1 (hQ2.1 haQ'), ?_, ?_⟩
        · intro i hi hne1 hne2
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
          · have h1 := hbase i hilt hne1 hne2
            simp only [List.getElem_map, List.getElem_append_left hilt] at h1 ⊢
            exact h1
          · simp
        · intro _
          have htake1 : ((s ++ [UnravelAlpha.base a]).map unravelProj).take (2 * k + 1) =
              (s.map unravelProj).take (2 * k + 1) := by
            rw [hmap, List.take_append_of_le_length (by simp; omega)]
          have htake2 : ((s ++ [UnravelAlpha.base a]).map unravelProj).take (2 * k + 2) =
              (s.map unravelProj).take (2 * k + 2) := by
            rw [hmap, List.take_append_of_le_length (by simp; omega)]
          refine ⟨Q, ?_, htake1 ▸ hQ1, fun _ ↦ Or.inr ⟨Q', ?_,
              htake2 ▸ hQ2, hQ'S, hmap ▸ haQ'⟩⟩
          · simp only [List.getElem_map, List.getElem_append_left h2k_lt] at hm1 ⊢; exact hm1
          · simp only [List.getElem_map, List.getElem_append_left h2k1_lt] at hm2 ⊢; exact hm2

/-- The pruned closed-unraveling tree `unravelTree T S k`. -/
abbrev unravelTree (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ) : PrunedTree where
  Alpha := UnravelAlpha T
  tree := unravelRawTree T S k
  nonempty := unravelRawTree_nonempty T S k
  pruned := unravelRawTree_isPruned T S k

/-- Lifting a word `w` in `T` to `unravelTree T S k` by placing `c1` at index `2k` and `c2` at
index `2k + 1` and `.base` elsewhere. -/
def liftWord {T : PrunedTree} (k : ℕ) (c1 c2 : UnravelAlpha T) (w : List T.Alpha) :
    List (UnravelAlpha T) :=
  List.ofFn fun i : Fin w.length ↦
    if i.val = 2 * k then c1 else if i.val = 2 * k + 1 then c2 else .base w[i.val]

@[simp] lemma length_liftWord {T : PrunedTree} (k : ℕ) (c1 c2 : UnravelAlpha T)
    (w : List T.Alpha) : (liftWord k c1 c2 w).length = w.length := by
  simp [liftWord]

lemma liftWord_map_proj {T : PrunedTree} (k : ℕ) (c1 c2 : UnravelAlpha T)
    {w : List T.Alpha} (hc1 : ∀ h : 2 * k < w.length, unravelProj c1 = w[2 * k])
    (hc2 : ∀ h : 2 * k + 1 < w.length, unravelProj c2 = w[2 * k + 1]) :
    (liftWord k c1 c2 w).map unravelProj = w := by
  refine List.ext_getElem (by simp [liftWord]) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, liftWord, List.getElem_ofFn]
  split_ifs with h1 h2
  · subst h1; exact hc1 hi₂
  · subst h2; exact hc2 hi₂
  · rfl

lemma liftWord_append {T : PrunedTree} (k : ℕ) (c1 c2 : UnravelAlpha T)
    {w : List T.Alpha} (hw : 2 * k + 2 ≤ w.length) (a : T.Alpha) :
    liftWord k c1 c2 (w ++ [a]) = liftWord k c1 c2 w ++ [.base a] := by
  refine List.ext_getElem (by simp [liftWord]) fun i hi₁ hi₂ ↦ ?_
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [liftWord] using hi₁)) with hlt | heq
  · rw [List.getElem_append_left (by simpa [length_liftWord] using hlt)]
    simp only [liftWord, List.getElem_ofFn, List.getElem_append_left hlt]
  · subst heq
    rw [List.getElem_append_right (by simp [length_liftWord])]
    simp only [liftWord, List.getElem_ofFn, List.length_ofFn, Nat.sub_self,
      List.getElem_singleton, show w.length ≠ 2 * k by omega,
      show w.length ≠ 2 * k + 1 by omega, ite_false]
    simp

lemma liftWord_take_le {T : PrunedTree} (k : ℕ) (c1 c2 : UnravelAlpha T)
    (w : List T.Alpha) (n : ℕ) :
    (liftWord k c1 c2 w).take n = liftWord k c1 c2 (w.take n) := by
  refine List.ext_getElem (by simp [liftWord]) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_take, liftWord, List.getElem_ofFn]

private lemma liftWord_prefix_eq {T : PrunedTree} {k : ℕ} {p : List T.Alpha}
    (hp : p.length = 2 * k) (c1 c2 : UnravelAlpha T) {w : List T.Alpha}
    (hpw : p ++ [unravelProj c1, unravelProj c2] <+: w) :
    (liftWord k c1 c2 w).map unravelProj = w ∧
    w.take (2 * k + 1) = p ++ [unravelProj c1] ∧
    w.take (2 * k + 2) = p ++ [unravelProj c1, unravelProj c2] ∧
    (∀ h : 2 * k < w.length, w[2 * k] = unravelProj c1) ∧
    (∀ h : 2 * k + 1 < w.length, w[2 * k + 1] = unravelProj c2) := by
  have h2k_val : ∀ h : 2 * k < w.length, w[2 * k] = unravelProj c1 := fun _ ↦ by
    obtain ⟨t, rfl⟩ := hpw
    rw [List.getElem_append_left (by simp [hp]), List.getElem_append_right (by omega)]
    simp [hp]
  have h2k1_val : ∀ h : 2 * k + 1 < w.length, w[2 * k + 1] = unravelProj c2 := fun _ ↦ by
    obtain ⟨t, rfl⟩ := hpw
    rw [List.getElem_append_left (by simp [hp]), List.getElem_append_right (by omega)]
    simp [hp]
  refine ⟨liftWord_map_proj k c1 c2 (fun h ↦ (h2k_val h).symm) (fun h ↦ (h2k1_val h).symm),
    ?_, ?_, h2k_val, h2k1_val⟩
  · obtain ⟨t, rfl⟩ := hpw
    rw [show p ++ [unravelProj c1, unravelProj c2] ++ t =
        (p ++ [unravelProj c1]) ++ (unravelProj c2 :: t) by simp [List.append_assoc]]
    rw [List.take_append_of_le_length (by simp [hp]), List.take_of_length_le (by simp [hp])]
  · obtain ⟨t, rfl⟩ := hpw
    rw [List.take_append_of_le_length (by simp [hp]), List.take_of_length_le (by simp [hp])]

lemma liftWord_eq_prefix_two {T : PrunedTree} {k : ℕ} {p : List T.Alpha}
    (hp : p.length = 2 * k) (c1 c2 : UnravelAlpha T) (a₀ a₁ : T.Alpha) :
    liftWord k c1 c2 (p ++ [a₀, a₁]) = p.map .base ++ [c1, c2] := by
  refine List.ext_getElem (by simp [liftWord, hp]) fun i hi₁ hi₂ ↦ ?_
  have hi_len : i < 2 * k + 2 := by simp [liftWord, hp] at hi₁; omega
  simp only [liftWord, List.getElem_ofFn]
  split_ifs with h1 h2
  · rw [List.getElem_append_right (by simp [hp, h1])]; simp [hp, h1]
  · rw [List.getElem_append_right (by simp [hp, h2])]; simp [hp, h2]
  · have hilt : i < p.length := by omega
    rw [List.getElem_append_left hilt, List.getElem_append_left (by simpa using hilt),
      List.getElem_map]

/-- Membership of `liftWord` with `.move1 a₀ Q` and `.move2A a₁ u` in `unravelTree T S k`. -/
lemma liftWord_A_mem {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) {a₀ a₁ : T.Alpha}
    {Q : Descriptive.tree T.Alpha} (hQ1 : IsQuasiOne T (p ++ [a₀]) Q)
    {u : List T.Alpha} (huQ : u ∈ Q) (hpre : p ++ [a₀, a₁] <+: u) (huS : u ∉ S)
    {w : List T.Alpha} (hpw : p ++ [a₀, a₁] <+: w) (hwQ : w ∈ Q) (hcomp : w <+: u ∨ u <+: w) :
    liftWord k (.move1 a₀ Q) (.move2A a₁ u) w ∈ (unravelTree T S k).tree := by
  obtain ⟨hmap, htake1, htake2, h2k_val, h2k1_val⟩ :=
    liftWord_prefix_eq hp (.move1 a₀ Q) (.move2A a₁ u) hpw
  refine ⟨by rw [hmap]; exact hQ1.1 hwQ, ?_, ?_⟩
  · intro i hi hne1 hne2
    simp only [liftWord, List.getElem_ofFn, hne1, hne2, ite_false]
    congr 1; simp [hne1, hne2]
  · intro _
    refine ⟨Q, ?_, by rw [hmap, htake1]; exact hQ1, fun _ ↦ Or.inl ⟨u, ?_, huQ,
      by rw [hmap, htake2]; exact hpre, huS, by rw [hmap]; exact hwQ, by rw [hmap]; exact hcomp⟩⟩
    · simp only [liftWord, List.getElem_ofFn, ite_true]
      congr 1; simp
    · simp only [liftWord, List.getElem_ofFn, show 2 * k + 1 ≠ 2 * k by omega,
        ite_false, ite_true]
      congr 1; simp

/-- Membership of `liftWord` with `.move1 a₀ Q` and `.move2B a₁ Q'` in `unravelTree T S k`. -/
lemma liftWord_B_mem {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) {a₀ a₁ : T.Alpha}
    {Q Q' : Descriptive.tree T.Alpha} (hQ1 : IsQuasiOne T (p ++ [a₀]) Q)
    (hQ2 : IsQuasiTwo Q (p ++ [a₀, a₁]) Q') (hQ'S : Q' ≤ S)
    {w : List T.Alpha} (hpw : p ++ [a₀, a₁] <+: w) (hwQ' : w ∈ Q') :
    liftWord k (.move1 a₀ Q) (.move2B a₁ Q') w ∈ (unravelTree T S k).tree := by
  obtain ⟨hmap, htake1, htake2, h2k_val, h2k1_val⟩ :=
    liftWord_prefix_eq hp (.move1 a₀ Q) (.move2B a₁ Q') hpw
  refine ⟨by rw [hmap]; exact hQ1.1 (hQ2.1 hwQ'), ?_, ?_⟩
  · intro i hi hne1 hne2
    simp only [liftWord, List.getElem_ofFn, hne1, hne2, ite_false]
    congr 1; simp [hne1, hne2]
  · intro _
    refine ⟨Q, ?_, by rw [hmap, htake1]; exact hQ1, fun _ ↦ Or.inr ⟨Q', ?_,
      by rw [hmap, htake2]; exact hQ2, hQ'S, by rw [hmap]; exact hwQ'⟩⟩
    · simp only [liftWord, List.getElem_ofFn, ite_true]
      congr 1; simp
    · simp only [liftWord, List.getElem_ofFn, show 2 * k + 1 ≠ 2 * k by omega,
        ite_false, ite_true]
      congr 1; simp

/-- The pullback of `Tree.body S` to `unravelTree T S k` is clopen (`IsClopenIn`). -/
lemma isClopenIn_unravelTree (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ) :
    IsClopenIn
      (unravelTree T S k) ((fun x ↦ unravelProj ∘ x) ⁻¹' PaperLib.SetTheory.Descriptive.body S) :=
      by
  have hdec (x : ℕ → UnravelAlpha T) (hx : x ∈ PaperLib.SetTheory.Descriptive.body
    (unravelTree T S k).tree) :
      unravelProj ∘ x ∈ PaperLib.SetTheory.Descriptive.body S ↔ ∃ a Q',
        x (2 * k + 1) = .move2B a Q' := by
    have hnode := hx (2 * k + 2)
    obtain ⟨Q, _, _, h2k1⟩ := hnode.2.2 (by simp)
    rcases h2k1 (by simp) with ⟨u, hm2, _, _, huS, _, _⟩ | ⟨Q', hm2, _, hQ'S, _⟩
    · have hx2k1 : x (2 * k + 1) = .move2A (unravelProj (x (2 * k + 1))) u := by simpa using hm2
      refine ⟨fun hbody ↦ ?_, fun ⟨_, _, heq⟩ ↦ by rw [hx2k1] at heq; cases heq⟩
      let n := max (2 * k + 2) u.length
      have hn := hx n
      obtain ⟨Q₁, _, _, h2k1n⟩ := hn.2.2 (by simp [n])
      rcases h2k1n (by simp [n]) with ⟨u₁, hm2n, _, _, _, _, hcomp⟩ |
          ⟨Q'₁, hm2n, _, _, _⟩
      · have hu_eq : u₁ = u := by
          have : x (2 * k + 1) = .move2A (unravelProj (x (2 * k + 1))) u₁ := by simpa using hm2n
          exact (UnravelAlpha.move2A.inj (this.symm.trans hx2k1)).2
        subst u₁
        have hlen_n : u.length ≤ ((seqPrefix x n).map unravelProj).length := by simp [n]
        have hu_pre : u <+: (seqPrefix x n).map unravelProj := hcomp.elim (fun h ↦ by
          have heq := le_antisymm h.length_le hlen_n
          rw [List.prefix_iff_eq_take] at h
          have : (seqPrefix x n).map unravelProj = u := by simpa [heq] using h
          rw [this]) id
        have hmap_n : (seqPrefix x n).map unravelProj = seqPrefix (unravelProj ∘ x) n :=
          List.ext_getElem (by simp) fun _ _ _ ↦ by simp
        exact False.elim (huS (Tree.mem_of_prefix (hmap_n ▸ hu_pre) (hbody n)))
      · have : x (2 * k + 1) = .move2B (unravelProj (x (2 * k + 1))) Q'₁ := by simpa using hm2n
        rw [hx2k1] at this; cases this
    · have hx2k1 : x (2 * k + 1) = .move2B (unravelProj (x (2 * k + 1))) Q' := by simpa using hm2
      refine ⟨fun _ ↦ ⟨_, Q', hx2k1⟩, fun _ m ↦ ?_⟩
      let n := max (2 * k + 2) m
      have hn := hx n
      obtain ⟨_, _, _, h2k1n⟩ := hn.2.2 (by simp [n])
      rcases h2k1n (by simp [n]) with ⟨u₁, hm2n, _, _, _, _, _⟩ |
          ⟨Q'₁, hm2n, _, hQ'₁S, htQ'₁⟩
      · have : x (2 * k + 1) = .move2A (unravelProj (x (2 * k + 1))) u₁ := by simpa using hm2n
        rw [hx2k1] at this; cases this
      · have hmap_n : (seqPrefix x n).map unravelProj = seqPrefix (unravelProj ∘ x) n :=
          List.ext_getElem (by simp) fun _ _ _ ↦ by simp
        exact Tree.mem_of_prefix (seqPrefix_prefix_of_le (unravelProj ∘ x) (le_max_right _ m))
          (hQ'₁S (hmap_n ▸ htQ'₁))
  constructor
  · intro x hx hxS
    refine ⟨2 * k + 2, fun y hy hpref ↦ ?_⟩
    have hyx : y (2 * k + 1) = x (2 * k + 1) := by
      have := congrArg (fun l ↦ l[2 * k + 1]?) hpref
      simpa [List.getElem?_eq_getElem] using this
    exact (hdec y hy).mpr (hyx ▸ (hdec x hx).mp hxS)
  · intro x hx hxS
    refine ⟨2 * k + 2, fun y hy hpref hyS ↦ ?_⟩
    have hyx : y (2 * k + 1) = x (2 * k + 1) := by
      have := congrArg (fun l ↦ l[2 * k + 1]?) hpref
      simpa [List.getElem?_eq_getElem] using this
    exact hxS ((hdec x hx).mpr (hyx ▸ (hdec y hy).mp hyS))

end QuasistrategiesAndUnravelTree

section UnravelStrategyHelpers

/-- A canonical move from the root of a pruned tree `T`. -/
noncomputable def defaultLetter (T : PrunedTree) : T.Alpha :=
  (T.pruned T.nonempty).choose

/-- The unique move dictated by a Player I strategy `σ` at an even-length node `s ∈ σ.tree`
(or `defaultLetter T` outside that domain). -/
noncomputable def stratOneMove {T : PrunedTree} (σ : StrategyOne T) (s : List T.Alpha) : T.Alpha :=
  by classical
  exact if h : s ∈ σ.tree ∧ Even s.length then (σ.even_unique h.1 h.2).choose else defaultLetter T

lemma stratOneMove_mem {T : PrunedTree} (σ : StrategyOne T) {s : List T.Alpha}
    (hs : s ∈ σ.tree) (he : Even s.length) : s ++ [stratOneMove σ s] ∈ σ.tree := by
  dsimp only [stratOneMove]
  split_ifs with h
  · exact (σ.even_unique h.1 h.2).choose_spec.1
  · exact absurd ⟨hs, he⟩ h

lemma stratOneMove_uniq {T : PrunedTree} (σ : StrategyOne T) {s : List T.Alpha} {a : T.Alpha}
    (hs : s ∈ σ.tree) (he : Even s.length) (ha : s ++ [a] ∈ σ.tree) : a = stratOneMove σ s := by
  dsimp only [stratOneMove]
  split_ifs with h
  · exact (σ.even_unique h.1 h.2).choose_spec.2 a ha
  · exact absurd ⟨hs, he⟩ h

lemma stratOneMove_congr {T : PrunedTree} {σ₁ σ₂ : StrategyOne T} {s : List T.Alpha}
    (h0 : s ∈ σ₁.tree ↔ s ∈ σ₂.tree)
    (h1 : ∀ a : T.Alpha, s ++ [a] ∈ σ₁.tree ↔ s ++ [a] ∈ σ₂.tree) :
    stratOneMove σ₁ s = stratOneMove σ₂ s := by
  by_cases h : s ∈ σ₁.tree ∧ Even s.length
  · have h2 : s ∈ σ₂.tree := h0.mp h.1
    exact stratOneMove_uniq σ₂ h2 h.2 ((h1 _).mp (stratOneMove_mem σ₁ h.1 h.2))
  · have h' : ¬ (s ∈ σ₂.tree ∧ Even s.length) := fun ⟨hs2, he⟩ ↦ h ⟨h0.mpr hs2, he⟩
    dsimp only [stratOneMove]
    split_ifs
    rfl

/-- The unique move dictated by a Player II strategy `τ` at an odd-length node `s ∈ τ.tree`
(or `defaultLetter T` outside that domain). -/
noncomputable def stratTwoMove {T : PrunedTree} (τ : StrategyTwo T) (s : List T.Alpha) : T.Alpha :=
  by classical
  exact if h : s ∈ τ.tree ∧ Odd s.length then (τ.odd_unique h.1 h.2).choose else defaultLetter T

lemma stratTwoMove_mem {T : PrunedTree} (τ : StrategyTwo T) {s : List T.Alpha}
    (hs : s ∈ τ.tree) (ho : Odd s.length) : s ++ [stratTwoMove τ s] ∈ τ.tree := by
  dsimp only [stratTwoMove]
  split_ifs with h
  · exact (τ.odd_unique h.1 h.2).choose_spec.1
  · exact absurd ⟨hs, ho⟩ h

lemma stratTwoMove_uniq {T : PrunedTree} (τ : StrategyTwo T) {s : List T.Alpha} {a : T.Alpha}
    (hs : s ∈ τ.tree) (ho : Odd s.length) (ha : s ++ [a] ∈ τ.tree) : a = stratTwoMove τ s := by
  dsimp only [stratTwoMove]
  split_ifs with h
  · exact (τ.odd_unique h.1 h.2).choose_spec.2 a ha
  · exact absurd ⟨hs, ho⟩ h

lemma stratTwoMove_congr {T : PrunedTree} {τ₁ τ₂ : StrategyTwo T} {s : List T.Alpha}
    (h0 : s ∈ τ₁.tree ↔ s ∈ τ₂.tree)
    (h1 : ∀ a : T.Alpha, s ++ [a] ∈ τ₁.tree ↔ s ++ [a] ∈ τ₂.tree) :
    stratTwoMove τ₁ s = stratTwoMove τ₂ s := by
  by_cases h : s ∈ τ₁.tree ∧ Odd s.length
  · have h2 : s ∈ τ₂.tree := h0.mp h.1
    exact stratTwoMove_uniq τ₂ h2 h.2 ((h1 _).mp (stratTwoMove_mem τ₁ h.1 h.2))
  · have h' : ¬ (s ∈ τ₂.tree ∧ Odd s.length) := fun ⟨hs2, ho⟩ ↦ h ⟨h0.mpr hs2, ho⟩
    dsimp only [stratTwoMove]
    split_ifs
    rfl

lemma unravelTree_move1_mem {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) {a₀ : T.Alpha} {Q : Descriptive.tree T.Alpha}
    (hQ1 : IsQuasiOne T (p ++ [a₀]) Q) :
    p.map .base ++ [.move1 a₀ Q] ∈ (unravelTree T S k).tree := by
  have hmap : (p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q]).map unravelProj =
      p ++ [a₀] := by
    simp [List.map_map, Function.comp_def]
  refine ⟨hmap ▸ hQ1.1 hQ1.2.1, ?_, ?_⟩
  · intro i hi hne1 _
    have hilt : i < p.length := by simp [hp] at hi; omega
    have hilt' : i < (p.map UnravelAlpha.base).length := by simpa using hilt
    rw [List.getElem_map, List.getElem_append_left hilt', List.getElem_map]
    rfl
  · intro _
    have htake : ((p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q]).map unravelProj).take
        (2 * k + 1) = p ++ [a₀] := by
      rw [hmap, List.take_of_length_le (by simp [hp])]
    refine ⟨Q, ?_, htake ▸ hQ1, fun h2k1 ↦ absurd h2k1 (by simp [hp])⟩
    rw [List.getElem_append_right (by simp [hp])]
    simp [hp]

lemma unravelTree_step2_cases {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) {a₀ : T.Alpha} {Q : Descriptive.tree T.Alpha}
    {c₂ : UnravelAlpha T} (hmem : p.map .base ++ [.move1 a₀ Q, c₂] ∈ (unravelTree T S k).tree) :
    (∃ (b : T.Alpha) (u : List T.Alpha), c₂ = .move2A b u ∧
      u ∈ Q ∧ p ++ [a₀, b] <+: u ∧ u ∉ S) ∨
    (∃ (b : T.Alpha) (Q' : Descriptive.tree T.Alpha), c₂ = .move2B b Q' ∧
      IsQuasiTwo Q (p ++ [a₀, b]) Q' ∧ Q' ≤ S) := by
  have hmap : (p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q, c₂]).map unravelProj =
      p ++ [a₀, unravelProj c₂] := by
    simp [List.map_map, Function.comp_def]
  obtain ⟨Q₁, hm1, _, h2k1⟩ := hmem.2.2 (by simp [hp])
  have hQeq : Q₁ = Q := by
    have h1 : (p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q, c₂])[2 * k]'(by simp [hp]) =
        .move1 a₀ Q := by
      rw [List.getElem_append_right (by simp [hp])]; simp [hp]
    exact (UnravelAlpha.move1.inj (hm1.symm.trans h1)).2
  subst Q₁
  have htake2 : ((p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q, c₂]).map unravelProj).take
      (2 * k + 2) = p ++ [a₀, unravelProj c₂] := by
    rw [hmap, List.take_of_length_le (by simp [hp])]
  have hc2_idx : (p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q, c₂])[2 * k + 1]'(by
      simp [hp]) = c₂ := by
    rw [List.getElem_append_right (by simp [hp])]; simp [hp]
  have ht2_idx : ((p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q, c₂]).map
      unravelProj)[2 * k + 1]'(by simp [hp]) = unravelProj c₂ := by
    rw [List.getElem_map, hc2_idx]
  rcases h2k1 (by simp [hp]) with ⟨u, hm2, huQ, hpre, huS, _, _⟩ | ⟨Q', hm2, hQ2, hQ'S, _⟩
  · refine Or.inl ⟨unravelProj c₂, u, ?_, huQ, htake2 ▸ hpre, huS⟩
    rw [hc2_idx, ht2_idx] at hm2; exact hm2
  · refine Or.inr ⟨unravelProj c₂, Q', ?_, htake2 ▸ hQ2, hQ'S⟩
    rw [hc2_idx, ht2_idx] at hm2; exact hm2

lemma unravelTree_append_gt {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {s : List (UnravelAlpha T)} (hlen : 2 * k + 2 ≤ s.length) {c : UnravelAlpha T}
    (hmem : s ++ [c] ∈ (unravelTree T S k).tree) : c = .base (unravelProj c) := by
  have h1 := hmem.2.1 s.length (by simp) (by omega) (by omega)
  simpa using h1

lemma unravelTree_liftA_append {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) {a₀ a₁ : T.Alpha}
    {Q : Descriptive.tree T.Alpha} {u w : List T.Alpha}
    (hpw : p ++ [a₀, a₁] <+: w) {c : UnravelAlpha T}
    (hmem : liftWord k (.move1 a₀ Q) (.move2A a₁ u) w ++ [c] ∈ (unravelTree T S k).tree) :
    c = .base (unravelProj c) ∧ w ++ [unravelProj c] ∈ Q ∧
      (w ++ [unravelProj c] <+: u ∨ u <+: w ++ [unravelProj c]) := by
  have hw_len : 2 * k + 2 ≤ w.length := by have := hpw.length_le; simp [hp] at this; omega
  have hc : c = .base (unravelProj c) :=
    unravelTree_append_gt (by simpa [length_liftWord] using hw_len) hmem
  obtain ⟨hmapw, _, _, _, _⟩ := liftWord_prefix_eq hp (.move1 a₀ Q) (.move2A a₁ u) hpw
  have hmap : (liftWord k (.move1 a₀ Q) (.move2A a₁ u) w ++ [c]).map unravelProj =
      w ++ [unravelProj c] := by simp [hmapw]
  obtain ⟨Q₁, hm1, _, h2k1⟩ := hmem.2.2 (by simp [length_liftWord]; omega)
  have h2k_eq : (liftWord k (.move1 a₀ Q) (.move2A a₁ u) w ++ [c])[2 * k]'(by simp; omega) =
      .move1 a₀ Q := by
    rw [List.getElem_append_left (by simp; omega)]
    simp [liftWord]
  have hQeq : Q₁ = Q := (UnravelAlpha.move1.inj (hm1.symm.trans h2k_eq)).2
  subst Q₁
  have h2k1_eq : (liftWord k (.move1 a₀ Q) (.move2A a₁ u) w ++ [c])[2 * k + 1]'(by simp; omega) =
      .move2A a₁ u := by
    rw [List.getElem_append_left (by simp; omega)]
    simp [liftWord]
  rcases h2k1 (by simp; omega) with ⟨u₁, hm2, _, _, _, htQ, hcomp⟩ | ⟨_, hm2, _, _, _⟩
  · have hu_eq : u₁ = u := (UnravelAlpha.move2A.inj (hm2.symm.trans h2k1_eq)).2
    subst u₁
    exact ⟨hc, hmap ▸ htQ, hmap ▸ hcomp⟩
  · rw [h2k1_eq] at hm2; cases hm2

lemma unravelTree_liftB_append {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) {a₀ a₁ : T.Alpha}
    {Q Q' : Descriptive.tree T.Alpha} {w : List T.Alpha}
    (hpw : p ++ [a₀, a₁] <+: w) {c : UnravelAlpha T}
    (hmem : liftWord k (.move1 a₀ Q) (.move2B a₁ Q') w ++ [c] ∈ (unravelTree T S k).tree) :
    c = .base (unravelProj c) ∧ w ++ [unravelProj c] ∈ Q' := by
  have hw_len : 2 * k + 2 ≤ w.length := by have := hpw.length_le; simp [hp] at this; omega
  have hc : c = .base (unravelProj c) :=
    unravelTree_append_gt (by simpa [length_liftWord] using hw_len) hmem
  obtain ⟨hmapw, _, _, _, _⟩ := liftWord_prefix_eq hp (.move1 a₀ Q) (.move2B a₁ Q') hpw
  have hmap : (liftWord k (.move1 a₀ Q) (.move2B a₁ Q') w ++ [c]).map unravelProj =
      w ++ [unravelProj c] := by simp [hmapw]
  obtain ⟨Q₁, hm1, _, h2k1⟩ := hmem.2.2 (by simp [length_liftWord]; omega)
  have h2k_eq : (liftWord k (.move1 a₀ Q) (.move2B a₁ Q') w ++ [c])[2 * k]'(by simp; omega) =
      .move1 a₀ Q := by
    rw [List.getElem_append_left (by simp; omega)]
    simp [liftWord]
  have hQeq : Q₁ = Q := (UnravelAlpha.move1.inj (hm1.symm.trans h2k_eq)).2
  subst Q₁
  have h2k1_eq : (liftWord k (.move1 a₀ Q) (.move2B a₁ Q') w ++ [c])[2 * k + 1]'(by simp; omega) =
      .move2B a₁ Q' := by
    rw [List.getElem_append_left (by simp; omega)]
    simp [liftWord]
  rcases h2k1 (by simp; omega) with ⟨_, hm2, _, _, _, _, _⟩ | ⟨Q'₁, hm2, _, _, htQ'⟩
  · rw [h2k1_eq] at hm2; cases hm2
  · have hQ'eq : Q'₁ = Q' := (UnravelAlpha.move2B.inj (hm2.symm.trans h2k1_eq)).2
    subst Q'₁
    exact ⟨hc, hmap ▸ htQ'⟩

private lemma unravelTree_A_unique_child {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) {a₀ a₁ : T.Alpha}
    {Q : Descriptive.tree T.Alpha} {u : List T.Alpha}
    (hpre : p ++ [a₀, a₁] <+: u) {m : ℕ} (hm1 : 2 * k + 2 ≤ m) (hm2 : m < u.length)
    {c : UnravelAlpha T}
    (hmem : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m) ++ [c] ∈ (unravelTree T S k).tree) :
    c = .base (u[m]'hm2) := by
  have hpw : p ++ [a₀, a₁] <+: u.take m := by
    rw [List.prefix_iff_eq_take] at hpre ⊢
    rw [List.take_take, Nat.min_eq_left (by simp [hp]; omega)]
    exact hpre
  obtain ⟨hc, _, hcomp⟩ := unravelTree_liftA_append hp hpw hmem
  have ha : unravelProj c = u[m]'hm2 := by
    rcases hcomp with hle | hge
    · have h1 := congrArg (fun l ↦ l[m]?) (List.prefix_iff_eq_take.mp hle)
      have hlen_um : (u.take m).length = m := by simp [hm2.le]
      have hlen_app : (u.take m ++ [unravelProj c]).length = m + 1 := by simp [hlen_um]
      rw [hlen_app, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp; omega),
        List.getElem_append_right (by omega), List.getElem_take] at h1
      simpa [hlen_um] using Option.some.inj h1
    · have hlen_um : (u.take m).length = m := by simp [hm2.le]
      have heq_l : u.length = m + 1 := by
        have := hge.length_le; simp [hlen_um] at this; omega
      have h1 : u = u.take m ++ [unravelProj c] := by
        rw [List.prefix_iff_eq_take] at hge
        have : (u.take m ++ [unravelProj c]).take u.length = u.take m ++ [unravelProj c] :=
          List.take_of_length_le (by simp [hlen_um, heq_l])
        exact hge.trans this
      have h2 := congrArg (fun l ↦ l[m]?) h1
      rw [List.getElem?_eq_getElem hm2, List.getElem?_eq_getElem (by simp [hlen_um]),
        List.getElem_append_right (by omega)] at h2
      simpa [hlen_um] using (Option.some.inj h2).symm
  rw [hc, ha]

lemma liftWord_A_prefix_mem_one {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) {p : List T.Alpha} (hp : p.length = 2 * k)
    {a₀ a₁ : T.Alpha} {Q : Descriptive.tree T.Alpha} (hQ1 : IsQuasiOne T (p ++ [a₀]) Q)
    (h1σ : p.map .base ++ [.move1 a₀ Q] ∈ σ.tree)
    {u : List T.Alpha} (huQ : u ∈ Q) (hpre : p ++ [a₀, a₁] <+: u) (huS : u ∉ S) :
    liftWord k (.move1 a₀ Q) (.move2A a₁ u) u ∈ σ.tree := by
  have hulen : 2 * k + 2 ≤ u.length := by have := hpre.length_le; simp [hp] at this; omega
  have hbase : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take (2 * k + 2)) ∈ σ.tree := by
    have htake2 : u.take (2 * k + 2) = p ++ [a₀, a₁] := by
      rw [List.prefix_iff_eq_take] at hpre
      simpa [hp] using hpre.symm
    rw [htake2, liftWord_eq_prefix_two hp]
    have hmemT : p.map .base ++ [.move1 a₀ Q] ++ [.move2A a₁ u] ∈ (unravelTree T S k).tree := by
      rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]
      rw [← liftWord_eq_prefix_two hp]
      exact liftWord_A_mem hp hQ1 huQ hpre huS List.prefix_rfl (Tree.mem_of_prefix hpre huQ)
        (Or.inl hpre)
    have hodd : Odd (p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q]).length :=
      ⟨k, by simp [hp]⟩
    simpa [List.append_assoc] using σ.odd_all h1σ hodd (.move2A a₁ u) hmemT
  have hstep : ∀ d : ℕ, 2 * k + 2 + d ≤ u.length →
      liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take (2 * k + 2 + d)) ∈ σ.tree := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ih =>
      intro hd
      let m := 2 * k + 2 + d
      have hm1 : 2 * k + 2 ≤ m := by omega
      have hm2 : m < u.length := by omega
      have ihm : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m) ∈ σ.tree := ih (by omega)
      have hlen_s : (liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m)).length = m := by
        simp [hm2.le]
      have hsucc : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take (m + 1)) =
          liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m) ++ [.base (u[m]'hm2)] := by
        rw [List.take_succ_eq_append_getElem hm2, liftWord_append k _ _ (by simp [hm2.le]; omega)]
      rw [show 2 * k + 2 + (d + 1) = m + 1 by omega, hsucc]
      rcases Nat.even_or_odd m with he | ho
      · have hc := stratOneMove_mem σ ihm (by rw [hlen_s]; exact he)
        have hceq := unravelTree_A_unique_child hp hpre hm1 hm2 (σ.sub hc)
        rwa [hceq] at hc
      · have hpw : p ++ [a₀, a₁] <+: u.take (m + 1) := by
          rw [List.prefix_iff_eq_take] at hpre ⊢
          rw [List.take_take, Nat.min_eq_left (by simp [hp]; omega)]
          exact hpre
        have hmemT : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m) ++ [.base (u[m]'hm2)] ∈
            (unravelTree T S k).tree := by
          rw [← hsucc]
          exact liftWord_A_mem hp hQ1 huQ hpre huS hpw
            (Tree.mem_of_prefix (List.take_prefix _ _) huQ) (Or.inl (List.take_prefix _ _))
        exact σ.odd_all ihm (by rw [hlen_s]; exact ho) _ hmemT
  have hfinal := hstep (u.length - (2 * k + 2)) (by omega)
  rw [show 2 * k + 2 + (u.length - (2 * k + 2)) = u.length by omega, List.take_length] at hfinal
  exact hfinal

lemma liftWord_A_prefix_mem_two {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) {p : List T.Alpha} (hp : p.length = 2 * k)
    {a₀ a₁ : T.Alpha} {Q : Descriptive.tree T.Alpha} (hQ1 : IsQuasiOne T (p ++ [a₀]) Q)
    {u : List T.Alpha} (huQ : u ∈ Q) (hpre : p ++ [a₀, a₁] <+: u) (huS : u ∉ S)
    (h2τ : p.map .base ++ [.move1 a₀ Q, .move2A a₁ u] ∈ τ.tree) :
    liftWord k (.move1 a₀ Q) (.move2A a₁ u) u ∈ τ.tree := by
  have hulen : 2 * k + 2 ≤ u.length := by have := hpre.length_le; simp [hp] at this; omega
  have hbase : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take (2 * k + 2)) ∈ τ.tree := by
    have htake2 : u.take (2 * k + 2) = p ++ [a₀, a₁] := by
      rw [List.prefix_iff_eq_take] at hpre
      simpa [hp] using hpre.symm
    rw [htake2, liftWord_eq_prefix_two hp]
    exact h2τ
  have hstep : ∀ d : ℕ, 2 * k + 2 + d ≤ u.length →
      liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take (2 * k + 2 + d)) ∈ τ.tree := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ih =>
      intro hd
      let m := 2 * k + 2 + d
      have hm1 : 2 * k + 2 ≤ m := by omega
      have hm2 : m < u.length := by omega
      have ihm : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m) ∈ τ.tree := ih (by omega)
      have hlen_s : (liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m)).length = m := by
        simp [hm2.le]
      have hsucc : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take (m + 1)) =
          liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m) ++ [.base (u[m]'hm2)] := by
        rw [List.take_succ_eq_append_getElem hm2, liftWord_append k _ _ (by simp [hm2.le]; omega)]
      rw [show 2 * k + 2 + (d + 1) = m + 1 by omega, hsucc]
      rcases Nat.even_or_odd m with he | ho
      · have hpw : p ++ [a₀, a₁] <+: u.take (m + 1) := by
          rw [List.prefix_iff_eq_take] at hpre ⊢
          rw [List.take_take, Nat.min_eq_left (by simp [hp]; omega)]
          exact hpre
        have hmemT : liftWord k (.move1 a₀ Q) (.move2A a₁ u) (u.take m) ++ [.base (u[m]'hm2)] ∈
            (unravelTree T S k).tree := by
          rw [← hsucc]
          exact liftWord_A_mem hp hQ1 huQ hpre huS hpw
            (Tree.mem_of_prefix (List.take_prefix _ _) huQ) (Or.inl (List.take_prefix _ _))
        exact τ.even_all ihm (by rw [hlen_s]; exact he) _ hmemT
      · have hc := stratTwoMove_mem τ ihm (by rw [hlen_s]; exact ho)
        have hceq := unravelTree_A_unique_child hp hpre hm1 hm2 (τ.sub hc)
        rwa [hceq] at hc
  have hfinal := hstep (u.length - (2 * k + 2)) (by omega)
  rw [show 2 * k + 2 + (u.length - (2 * k + 2)) = u.length by omega, List.take_length] at hfinal
  exact hfinal

lemma liftWord_seqPrefix {T : PrunedTree} (k : ℕ) (c₁ c₂ : UnravelAlpha T)
    (x : ℕ → T.Alpha) (n : ℕ) :
    seqPrefix (fun i ↦ if i = 2 * k then c₁ else if i = 2 * k + 1 then c₂ else .base (x i)) n =
      liftWord k c₁ c₂ (seqPrefix x n) :=
  List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
    simp only [getElem_seqPrefix, liftWord, List.getElem_ofFn]

lemma unravelTree_mem_map_proj {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {s : List (UnravelAlpha T)} (hs : s ∈ (unravelTree T S k).tree) :
    s.map unravelProj ∈ T.tree :=
  hs.1

lemma unravelTree_step1_spec {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) {c : UnravelAlpha T}
    (hmem : p.map .base ++ [c] ∈ (unravelTree T S k).tree) :
    ∃ Q : Descriptive.tree T.Alpha,
      c = .move1 (unravelProj c) Q ∧ IsQuasiOne T (p ++ [unravelProj c]) Q := by
  obtain ⟨Q, hm1, hQ1, _⟩ := hmem.2.2 (by simp [hp])
  have hc_idx : (p.map UnravelAlpha.base ++ [c])[2 * k]'(by simp [hp]) = c := by
    rw [List.getElem_append_right (by simp [hp])]; simp [hp]
  have ht_idx : ((p.map UnravelAlpha.base ++ [c]).map unravelProj)[2 * k]'(by simp [hp]) =
      unravelProj c := by
    rw [List.getElem_map, hc_idx]
  have hc_eq : c = .move1 (unravelProj c) Q := by
    rw [hc_idx, ht_idx] at hm1; exact hm1
  have hmap : (p.map UnravelAlpha.base ++ [c]).map unravelProj = p ++ [unravelProj c] := by
    simp [List.map_map, Function.comp_def]
  have htake : ((p.map UnravelAlpha.base ++ [c]).map unravelProj).take (2 * k + 1) =
      p ++ [unravelProj c] := by
    rw [hmap, List.take_of_length_le (by simp [hp])]
  exact ⟨Q, hc_eq, htake ▸ hQ1⟩

end UnravelStrategyHelpers

end Descriptive
