module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareTower

/-!
# Reduct-Tower Comprehension for $J_{\beta'+1}$

This module lifts the reduct-tower coding machinery of `JensenSquareTower` across the entire
rudimentary closure `jensen (β' + 1) = rudClosure (insert (jensen β') (jensen β'))`:

1. **First-order $\Delta_1$-coding algebra (`ZFSet.IsRepD1`)**: closure of predicates coded on a
   `TowerRep β' V` under Boolean connectives, relabeling, lifting along `ReductDec`, and bounded
   existential/universal quantification over `V`, plus unique code-unpacking combinators
   `IsTowerD1.untag` and `IsTowerD1.unpair`.
2. **Single binary operation extension (`ZFSet.addOpSet`, `ZFSet.exists_towerRep_of_op`)**:
   adjoining `{op a b | a, b ∈ V}` (when `op a b ⊆ V` and `x ∈ op a b` is `IsRepD1`) yields
   a `TowerRep β' (addOpSet V op)` at level `rep.level + 2`.
3. **Rudimentary closure coding (`ZFSet.exists_towerRep_rudStep`,
   `ZFSet.exists_isTowerD1_mem_of_mem_jensen_succ`,
   `ZFSet.exists_masterCode_mem_of_mem_jensen_succ`)**: iterates `exists_towerRep_of_op` across
   all 17 `basisOp` generators to show that for every `x ∈ jensen (β' + 1)`, membership `y ∈ x`
   is coded as an `IsTowerD1` predicate (and hence in the master code) at some finite level `k`
   of `reductTower β'`.
-/

public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. First-Order $\Delta_1$-Coding Algebra on `TowerRep` -/

private theorem snoc_0 {n : ℕ} (f : Fin (n + 1) → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 0 = f 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ ZFSet.{u}) x f 0

private theorem snoc_1 {n : ℕ} (f : Fin (n + 2) → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 1 = f 1 :=
  Fin.snoc_castSucc (α := fun _ ↦ ZFSet.{u}) x f 1

private theorem snoc_2 {n : ℕ} (f : Fin (n + 3) → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 2 = f 2 :=
  Fin.snoc_castSucc (α := fun _ ↦ ZFSet.{u}) x f 2

private theorem snoc_3 {n : ℕ} (f : Fin (n + 4) → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 3 = f 3 :=
  Fin.snoc_castSucc (α := fun _ ↦ ZFSet.{u}) x f 3

private theorem snoc_4 {n : ℕ} (f : Fin (n + 5) → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 4 = f 4 :=
  Fin.snoc_castSucc (α := fun _ ↦ ZFSet.{u}) x f 4

private theorem snoc_l1 (f : Fin 1 → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 1 = x :=
  Fin.snoc_last (α := fun _ ↦ ZFSet.{u}) x f

private theorem snoc_l2 (f : Fin 2 → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 2 = x :=
  Fin.snoc_last (α := fun _ ↦ ZFSet.{u}) x f

private theorem snoc_l3 (f : Fin 3 → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 3 = x :=
  Fin.snoc_last (α := fun _ ↦ ZFSet.{u}) x f

private theorem snoc_l4 (f : Fin 4 → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 4 = x :=
  Fin.snoc_last (α := fun _ ↦ ZFSet.{u}) x f

private theorem snoc_l5 (f : Fin 5 → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.snoc (α := fun _ ↦ ZFSet.{u}) f x 5 = x :=
  Fin.snoc_last (α := fun _ ↦ ZFSet.{u}) x f

/-- An `m`-ary predicate `P` on `V` is $\Delta_1$-coded at level `rep.level` of `rep` when the
corresponding predicate on codes in `jensen (reductTower β' rep.level).1` is `IsTowerD1`. -/
@[expose] def IsRepD1 {β' : Ordinal.{u}} {V : ZFSet.{u}} (rep : TowerRep β' V) (m : ℕ)
    (P : (Fin m → ZFSet.{u}) → Prop) : Prop :=
  IsTowerD1 β' rep.level m (fun es ↦
    ∃ vs : Fin m → ZFSet.{u}, (∀ i, rep.dec (es i) (vs i)) ∧ P vs)

theorem isRepD1_def {β' : Ordinal.{u}} {V : ZFSet.{u}} (rep : TowerRep β' V) (m : ℕ)
    (P : (Fin m → ZFSet.{u}) → Prop) :
    IsRepD1 rep m P ↔
      IsTowerD1 β' rep.level m (fun es ↦
        ∃ vs : Fin m → ZFSet.{u}, (∀ i, rep.dec (es i) (vs i)) ∧ P vs) := Iff.rfl

theorem IsRepD1.congr {β' : Ordinal.{u}} {V : ZFSet.{u}} {rep : TowerRep β' V} {m : ℕ}
    {P Q : (Fin m → ZFSet.{u}) → Prop} (hP : IsRepD1 rep m P)
    (hiff : ∀ vs : Fin m → ZFSet.{u}, (∀ i, vs i ∈ V) → (P vs ↔ Q vs)) :
    IsRepD1 rep m Q :=
  IsTowerD1.congr hP fun _ _ ↦
    exists_congr fun vs ↦ and_congr_right fun hdec ↦ hiff vs fun i ↦ rep.ran_sub _ _ (hdec i)

theorem IsRepD1.true {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} (rep : TowerRep β' V) :
    ∀ m : ℕ, IsRepD1 rep m (fun _ ↦ True)
  | 0 => (IsTowerD1.of_const hβ' rep.level 0 True).congr fun _ _ ↦
      ⟨fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, trivial⟩, fun _ ↦ trivial⟩
  | m + 1 => by
      have hPrev : IsTowerD1 β' rep.level (m + 1)
          (fun es ↦ ∃ vs : Fin m → ZFSet.{u}, ∀ i, rep.dec (es i.castSucc) (vs i)) :=
        (IsTowerD1.relabel (IsRepD1.true hβ' rep m) Fin.castSucc).congr fun _ _ ↦
          exists_congr fun _ ↦ iff_of_eq (and_true _)
      have hLast : IsTowerD1 β' rep.level (m + 1)
          (fun es ↦ ∃ v, rep.dec (es (Fin.last m)) v) :=
        rep.dom_d1.relabel ![Fin.last m]
      refine (hPrev.and hβ' hLast).congr fun es _ ↦ ?_
      constructor
      · rintro ⟨⟨vs, hvs⟩, ⟨v, hv⟩⟩
        refine ⟨Fin.snoc vs v, fun i ↦ ?_, trivial⟩
        cases i using Fin.lastCases with
        | last => simpa using hv
        | cast j => simpa using hvs j
      · rintro ⟨vs, hvs, _⟩
        exact ⟨⟨fun j ↦ vs j.castSucc, fun j ↦ hvs j.castSucc⟩,
          ⟨vs (Fin.last m), hvs (Fin.last m)⟩⟩

theorem IsRepD1.relabel {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} {rep : TowerRep β' V}
    {m n : ℕ} {P : (Fin m → ZFSet.{u}) → Prop} (hP : IsRepD1 rep m P) (f : Fin m → Fin n) :
    IsRepD1 rep n (fun ws ↦ P (ws ∘ f)) := by
  refine (IsTowerD1.and hβ' (IsRepD1.true hβ' rep n)
    (IsTowerD1.relabel hP f)).congr fun es _ ↦ ?_
  constructor
  · rintro ⟨⟨ws, hws, _⟩, ⟨vs, hvs, hPvs⟩⟩
    have hEq : vs = ws ∘ f := funext fun i ↦ rep.unique _ _ _ (hvs i) (hws (f i))
    rw [hEq] at hPvs
    exact ⟨ws, hws, hPvs⟩
  · rintro ⟨ws, hws, hPws⟩
    exact ⟨⟨ws, hws, trivial⟩, ⟨ws ∘ f, fun i ↦ hws (f i), hPws⟩⟩

theorem IsRepD1.eq_idx {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} (rep : TowerRep β' V)
    {m : ℕ} (i j : Fin m) :
    IsRepD1 rep m (fun vs ↦ vs i = vs j) := by
  have h2 : IsRepD1 rep 2 (fun vs ↦ vs 0 = vs 1) :=
    rep.eq_d1.congr fun es _ ↦ by
      constructor
      · rintro ⟨v₁, v₂, h1, h2, hEq⟩
        exact ⟨![v₁, v₂], fun r ↦ by match r with | 0 => exact h1 | 1 => exact h2, hEq⟩
      · rintro ⟨vs, hvs, hEq⟩
        exact ⟨vs 0, vs 1, hvs 0, hvs 1, hEq⟩
  exact h2.relabel hβ' ![i, j]

theorem IsRepD1.mem_idx {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} (rep : TowerRep β' V)
    {m : ℕ} (i j : Fin m) :
    IsRepD1 rep m (fun vs ↦ vs i ∈ vs j) := by
  have h2 : IsRepD1 rep 2 (fun vs ↦ vs 0 ∈ vs 1) :=
    rep.mem_d1.congr fun es _ ↦ by
      constructor
      · rintro ⟨v₁, v₂, h1, h2, hM⟩
        exact ⟨![v₁, v₂], fun r ↦ by match r with | 0 => exact h1 | 1 => exact h2, hM⟩
      · rintro ⟨vs, hvs, hM⟩
        exact ⟨vs 0, vs 1, hvs 0, hvs 1, hM⟩
  exact h2.relabel hβ' ![i, j]

theorem IsRepD1.and {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} {rep : TowerRep β' V}
    {m : ℕ} {P Q : (Fin m → ZFSet.{u}) → Prop}
    (hP : IsRepD1 rep m P) (hQ : IsRepD1 rep m Q) :
    IsRepD1 rep m (fun vs ↦ P vs ∧ Q vs) := by
  refine (IsTowerD1.and hβ' hP hQ).congr fun es _ ↦ ?_
  constructor
  · rintro ⟨⟨vs, hvs, h1⟩, ⟨ws, hws, h2⟩⟩
    have hEq : ws = vs := funext fun i ↦ rep.unique _ _ _ (hws i) (hvs i)
    exact ⟨vs, hvs, h1, hEq ▸ h2⟩
  · rintro ⟨vs, hvs, h1, h2⟩
    exact ⟨⟨vs, hvs, h1⟩, ⟨vs, hvs, h2⟩⟩

theorem IsRepD1.or {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} {rep : TowerRep β' V}
    {m : ℕ} {P Q : (Fin m → ZFSet.{u}) → Prop}
    (hP : IsRepD1 rep m P) (hQ : IsRepD1 rep m Q) :
    IsRepD1 rep m (fun vs ↦ P vs ∨ Q vs) := by
  refine (IsTowerD1.or hβ' hP hQ).congr fun es _ ↦ ?_
  constructor
  · rintro (⟨vs, hvs, h1⟩ | ⟨vs, hvs, h2⟩)
    · exact ⟨vs, hvs, Or.inl h1⟩
    · exact ⟨vs, hvs, Or.inr h2⟩
  · rintro ⟨vs, hvs, h1 | h2⟩
    · exact Or.inl ⟨vs, hvs, h1⟩
    · exact Or.inr ⟨vs, hvs, h2⟩

theorem IsRepD1.not {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} {rep : TowerRep β' V}
    {m : ℕ} {P : (Fin m → ZFSet.{u}) → Prop} (hP : IsRepD1 rep m P) :
    IsRepD1 rep m (fun vs ↦ ¬ P vs) := by
  refine (IsTowerD1.and hβ' (IsRepD1.true hβ' rep m) (IsTowerD1.not hP)).congr fun es _ ↦ ?_
  constructor
  · rintro ⟨⟨vs, hvs, _⟩, hNot⟩
    exact ⟨vs, hvs, fun h1 ↦ hNot ⟨vs, hvs, h1⟩⟩
  · rintro ⟨vs, hvs, hNot⟩
    refine ⟨⟨vs, hvs, trivial⟩, ?_⟩
    rintro ⟨ws, hws, h1⟩
    have hEq : ws = vs := funext fun i ↦ rep.unique _ _ _ (hws i) (hvs i)
    exact hNot (hEq ▸ h1)

theorem IsRepD1.iff {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} {rep : TowerRep β' V}
    {m : ℕ} {P Q : (Fin m → ZFSet.{u}) → Prop}
    (hP : IsRepD1 rep m P) (hQ : IsRepD1 rep m Q) :
    IsRepD1 rep m (fun vs ↦ P vs ↔ Q vs) :=
  ((hP.and hβ' hQ).or hβ' ((hP.not hβ').and hβ' (hQ.not hβ'))).congr fun _ _ ↦ by tauto

theorem IsRepD1.lift {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} {rep : TowerRep β' V}
    {m : ℕ} {P : (Fin m → ZFSet.{u}) → Prop} (hP : IsRepD1 rep m P) :
    IsRepD1 (rep.lift hβ') m P := by
  refine (hP.1.pullback_reductDec hβ').congr fun es _ ↦ ?_
  constructor
  · rintro ⟨ys, hYs, vs, hvs, hPvs⟩
    exact ⟨vs, fun i ↦ (towerRep_lift_dec_iff hβ' rep _ _).mpr ⟨ys i, hYs i, hvs i⟩, hPvs⟩
  · rintro ⟨vs, hvs, hPvs⟩
    have hvs' : ∀ i, ∃ e',
        ReductDec (reductTower β' rep.level).1 (reductTower β' rep.level).2 (es i) e' ∧
          rep.dec e' (vs i) :=
      fun i ↦ (towerRep_lift_dec_iff hβ' rep _ _).mp (hvs i)
    choose ys hYs hDec using hvs'
    exact ⟨ys, hYs, vs, hDec, hPvs⟩

theorem IsRepD1.liftN {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} :
    ∀ (d : ℕ) {rep : TowerRep β' V} {m : ℕ} {P : (Fin m → ZFSet.{u}) → Prop},
      IsRepD1 rep m P → IsRepD1 (rep.liftN hβ' d) m P
  | 0, _, _, _, hP => hP
  | d + 1, _, _, _, hP => IsRepD1.liftN hβ' d (hP.lift hβ')

theorem IsRepD1.ex {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} {rep : TowerRep β' V}
    {m : ℕ} {P : (Fin (m + 1) → ZFSet.{u}) → Prop} (hP : IsRepD1 rep (m + 1) P) :
    IsRepD1 (rep.lift hβ') m (fun vs ↦ ∃ v ∈ V, P (Fin.snoc vs v)) := by
  have hS1 := hP.1.ex hβ'
  refine (hS1.pullback_reductDec hβ').congr fun es _ ↦ ?_
  constructor
  · rintro ⟨ys, hYs, ew, _, vs', hvs', hP'⟩
    refine ⟨fun i ↦ vs' i.castSucc,
      fun i ↦ (towerRep_lift_dec_iff hβ' rep _ _).mpr
        ⟨ys i, hYs i, by simpa using hvs' i.castSucc⟩,
      vs' (Fin.last m),
      rep.ran_sub _ _ (show rep.dec ew (vs' (Fin.last m)) by
        simpa only [Fin.snoc_last] using hvs' (Fin.last m)), ?_⟩
    convert hP' using 1
    funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp
  · rintro ⟨vs, hvs, v, hvV, hPv⟩
    have hvs' : ∀ i, ∃ e',
        ReductDec (reductTower β' rep.level).1 (reductTower β' rep.level).2 (es i) e' ∧
          rep.dec e' (vs i) :=
      fun i ↦ (towerRep_lift_dec_iff hβ' rep _ _).mp (hvs i)
    choose ys hYs hDec using hvs'
    obtain ⟨ew, hew⟩ := rep.surj v hvV
    refine ⟨ys, hYs, ew, rep.dom_sub _ _ hew, Fin.snoc vs v, fun i ↦ ?_, hPv⟩
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hew
    | cast j => simpa using hDec j

theorem IsRepD1.all {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} {rep : TowerRep β' V}
    {m : ℕ} {P : (Fin (m + 1) → ZFSet.{u}) → Prop} (hP : IsRepD1 rep (m + 1) P) :
    IsRepD1 (rep.lift hβ') m (fun vs ↦ ∀ v ∈ V, P (Fin.snoc vs v)) :=
  (((hP.not hβ').ex hβ').not hβ').congr fun _ _ ↦ by simp

/-! ### 2. Unique Code-Unpacking Combinators for `IsTowerD1` -/

private theorem exists_mem_pair_left' (a b : ZFSet.{u}) :
    ∃ w ∈ pair a b, a ∈ w :=
  ⟨{a}, by simp [pair], by simp⟩

private theorem exists_mem_pair_right' (a b : ZFSet.{u}) :
    ∃ w ∈ pair a b, b ∈ w :=
  ⟨{a, b}, by simp [pair], by simp⟩

theorem isTowerD1_eq_pair {β' : Ordinal.{u}} (hβ' : 0 < β') (k : ℕ) :
    IsTowerD1 β' k 3 (fun xs ↦ xs 0 = pair (xs 1) (xs 2)) :=
  IsTowerD1.of_isD0 hβ' k 3 isD0_eq_pair

theorem isTowerD1_eq_pair_const {β' : Ordinal.{u}} (hβ' : 0 < β') (k : ℕ)
    {a : ZFSet.{u}} (haJ : a ∈ jensen (reductTower β' k).1) :
    IsTowerD1 β' k 2 (fun xs ↦ xs 0 = pair a (xs 1)) := by
  refine (IsTowerD1.of_delta0A hβ' k 2 (d0AEqPair.mapVars ![1, 0, 2]) haJ).congr fun xs _ ↦ ?_
  rw [Delta0A.mapVars_eval]
  have hV : Fin.cons a xs ∘ ![1, 0, 2] = ![xs 0, a, xs 1] := funext fun r ↦ by
    match r with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [hV, eval_d0A_eq_pair]

theorem isTowerD1_isTag {β' : Ordinal.{u}} (hβ' : 0 < β') (k : ℕ)
    {a : ZFSet.{u}} (haJ : a ∈ jensen (reductTower β' k).1) :
    IsTowerD1 β' k 1 (fun xs ↦ ∃ e₀, xs 0 = pair a e₀) := by
  let φ : Delta0A 2 :=
    Delta0A.bdEx (1 : Fin 2) (Delta0A.bdEx (2 : Fin 3) (d0AEqPair.mapVars ![1, 0, 3]))
  refine (IsTowerD1.of_delta0A hβ' k 1 φ haJ).congr fun xs _ ↦ ?_
  simp only [φ, Delta0A.eval_bdEx, Delta0A.mapVars_eval]
  have hC : ∀ w e₀ : ZFSet.{u},
      Fin.snoc (Fin.snoc (Fin.cons a xs) w) e₀ ∘ ![1, 0, 3] = ![xs 0, a, e₀] :=
    fun w e₀ ↦ funext fun r ↦ by match r with | 0 => rfl | 1 => rfl | 2 => rfl
  constructor
  · rintro ⟨w, _, e₀, _, h⟩
    rw [hC, eval_d0A_eq_pair] at h
    exact ⟨e₀, h⟩
  · rintro ⟨e₀, hEq⟩
    obtain ⟨w, hw, he₀⟩ := exists_mem_pair_right' a e₀
    refine ⟨w, by simpa [hEq] using hw, e₀, he₀, ?_⟩
    rw [hC, eval_d0A_eq_pair]
    exact hEq

theorem isTowerD1_isPair {β' : Ordinal.{u}} (hβ' : 0 < β') (k : ℕ) :
    IsTowerD1 β' k 1 (fun xs ↦ ∃ e₁ e₂, xs 0 = pair e₁ e₂) :=
  (IsTowerD1.of_isD0 hβ' k 1 (IsD0.bdEx_eq_pair (0 : Fin 1) (IsD0.constProp True))).congr
    fun _ _ ↦ by simp

/-- Unpacking a tagged code `xs idx = pair a e₀` preserves `IsTowerD1` at the same tower level. -/
theorem IsTowerD1.untag {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {a : ZFSet.{u}} (haJ : a ∈ jensen (reductTower β' k).1) (idx : Fin m)
    {R : (Fin (m + 1) → ZFSet.{u}) → Prop} (hR : IsTowerD1 β' k (m + 1) R) :
    IsTowerD1 β' k m (fun xs ↦
      ∃ e₀ ∈ jensen (reductTower β' k).1,
        xs idx = pair a e₀ ∧ R (Fin.snoc xs e₀)) := by
  have htr := isTransitive_jensen (reductTower β' k).1
  have hEqPair : IsTowerS1 β' k (m + 1) (fun ws ↦ ws idx.castSucc = pair a (ws (Fin.last m))) :=
    (isTowerD1_eq_pair_const hβ' k haJ).1.relabel ![idx.castSucc, Fin.last m]
  have hPos : IsTowerS1 β' k m (fun xs ↦
      ∃ e₀ ∈ jensen (reductTower β' k).1,
        xs idx = pair a e₀ ∧ R (Fin.snoc xs e₀)) :=
    ((hEqPair.and hβ' hR.1).ex hβ').congr fun xs _ ↦
      exists_congr fun e₀ ↦ and_congr_right fun _ ↦ by simp
  have hNoTag : IsTowerS1 β' k m (fun xs ↦ ¬ ∃ e₀, xs idx = pair a e₀) :=
    (isTowerD1_isTag hβ' k haJ).2.relabel ![idx]
  have hBadVal : IsTowerS1 β' k m (fun xs ↦
      ∃ e₀ ∈ jensen (reductTower β' k).1,
        xs idx = pair a e₀ ∧ ¬ R (Fin.snoc xs e₀)) :=
    ((hEqPair.and hβ' hR.2).ex hβ').congr fun xs _ ↦
      exists_congr fun e₀ ↦ and_congr_right fun _ ↦ by simp
  refine ⟨hPos, (hNoTag.or hβ' hBadVal).congr fun xs hxs ↦ ?_⟩
  constructor
  · rintro (hNo | ⟨e₀, _, hEq, hNR⟩)
    · rintro ⟨e₀, _, hEq, _⟩; exact hNo ⟨e₀, hEq⟩
    · rintro ⟨e₀', _, hEq', hR'⟩
      have hSame : e₀' = e₀ := (pair_inj.mp (hEq'.symm.trans hEq)).2
      exact hNR (hSame ▸ hR')
  · intro hNot
    by_cases hTag : ∃ e₀, xs idx = pair a e₀
    · obtain ⟨e₀, hEq⟩ := hTag
      obtain ⟨w, hw, he₀⟩ := exists_mem_pair_right' a e₀
      have he₀J : e₀ ∈ jensen (reductTower β' k).1 :=
        htr.mem_trans he₀ (htr.mem_trans (hEq.symm ▸ hw) (hxs idx))
      exact Or.inr ⟨e₀, he₀J, hEq, fun hR' ↦ hNot ⟨e₀, he₀J, hEq, hR'⟩⟩
    · exact Or.inl hTag

/-- Unpacking a paired code `xs idx = pair e₁ e₂` preserves `IsTowerD1` at the same level. -/
theorem IsTowerD1.unpair {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ} (idx : Fin m)
    {R : (Fin (m + 2) → ZFSet.{u}) → Prop} (hR : IsTowerD1 β' k (m + 2) R) :
    IsTowerD1 β' k m (fun xs ↦
      ∃ e₁ ∈ jensen (reductTower β' k).1, ∃ e₂ ∈ jensen (reductTower β' k).1,
        xs idx = pair e₁ e₂ ∧ R (Fin.snoc (Fin.snoc xs e₁) e₂)) := by
  have htr := isTransitive_jensen (reductTower β' k).1
  have hEqPair : IsTowerS1 β' k (m + 2) (fun ws ↦
      ws idx.castSucc.castSucc = pair (ws (Fin.last m).castSucc) (ws (Fin.last (m + 1)))) :=
    (isTowerD1_eq_pair hβ' k).1.relabel
      ![idx.castSucc.castSucc, (Fin.last m).castSucc, Fin.last (m + 1)]
  have hPos : IsTowerS1 β' k m (fun xs ↦
      ∃ e₁ ∈ jensen (reductTower β' k).1, ∃ e₂ ∈ jensen (reductTower β' k).1,
        xs idx = pair e₁ e₂ ∧ R (Fin.snoc (Fin.snoc xs e₁) e₂)) :=
    (((hEqPair.and hβ' hR.1).ex hβ').ex hβ').congr fun xs _ ↦
      exists_congr fun e₁ ↦ and_congr_right fun _ ↦
        exists_congr fun e₂ ↦ and_congr_right fun _ ↦ by simp
  have hNoPair : IsTowerS1 β' k m (fun xs ↦ ¬ ∃ e₁ e₂, xs idx = pair e₁ e₂) :=
    (isTowerD1_isPair hβ' k).2.relabel ![idx]
  have hBadVal : IsTowerS1 β' k m (fun xs ↦
      ∃ e₁ ∈ jensen (reductTower β' k).1, ∃ e₂ ∈ jensen (reductTower β' k).1,
        xs idx = pair e₁ e₂ ∧ ¬ R (Fin.snoc (Fin.snoc xs e₁) e₂)) :=
    (((hEqPair.and hβ' hR.2).ex hβ').ex hβ').congr fun xs _ ↦
      exists_congr fun e₁ ↦ and_congr_right fun _ ↦
        exists_congr fun e₂ ↦ and_congr_right fun _ ↦ by simp
  refine ⟨hPos, (hNoPair.or hβ' hBadVal).congr fun xs hxs ↦ ?_⟩
  constructor
  · rintro (hNo | ⟨e₁, _, e₂, _, hEq, hNR⟩)
    · rintro ⟨e₁, _, e₂, _, hEq, _⟩; exact hNo ⟨e₁, e₂, hEq⟩
    · rintro ⟨e₁', _, e₂', _, hEq', hR'⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp (hEq'.symm.trans hEq)
      exact hNR hR'
  · intro hNot
    by_cases hP : ∃ e₁ e₂, xs idx = pair e₁ e₂
    · obtain ⟨e₁, e₂, hEq⟩ := hP
      obtain ⟨w₁, hw₁, he₁⟩ := exists_mem_pair_left' e₁ e₂
      obtain ⟨w₂, hw₂, he₂⟩ := exists_mem_pair_right' e₁ e₂
      have he₁J : e₁ ∈ jensen (reductTower β' k).1 :=
        htr.mem_trans he₁ (htr.mem_trans (hEq.symm ▸ hw₁) (hxs idx))
      have he₂J : e₂ ∈ jensen (reductTower β' k).1 :=
        htr.mem_trans he₂ (htr.mem_trans (hEq.symm ▸ hw₂) (hxs idx))
      exact Or.inr ⟨e₁, he₁J, e₂, he₂J, hEq,
        fun hR' ↦ hNot ⟨e₁, he₁J, e₂, he₂J, hEq, hR'⟩⟩
    · exact Or.inl hP

/-- Unpacking a tagged pair `xs idx = pair a (pair e₁ e₂)` preserves `IsTowerD1`. -/
theorem IsTowerD1.untagPair {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {a : ZFSet.{u}} (haJ : a ∈ jensen (reductTower β' k).1) (idx : Fin m)
    {R : (Fin (m + 2) → ZFSet.{u}) → Prop} (hR : IsTowerD1 β' k (m + 2) R) :
    IsTowerD1 β' k m (fun xs ↦
      ∃ e₁ ∈ jensen (reductTower β' k).1, ∃ e₂ ∈ jensen (reductTower β' k).1,
        xs idx = pair a (pair e₁ e₂) ∧ R (Fin.snoc (Fin.snoc xs e₁) e₂)) := by
  have hrc := isRudClosedSet_jensen_of_pos (reductTower_pos hβ' k)
  let f : Fin (m + 2) → Fin (m + 3) :=
    Fin.snoc (Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc)
      (Fin.last (m + 1)).castSucc) (Fin.last (m + 2))
  have hR' : IsTowerD1 β' k (m + 3) (fun ws ↦ R (ws ∘ f)) := hR.relabel f
  have hInner := hR'.unpair hβ' (Fin.last m)
  refine (hInner.untag hβ' haJ idx).congr fun xs _ ↦ ?_
  constructor
  · rintro ⟨p, _, hTag, e₁, he₁, e₂, he₂, hP, hRp⟩
    simp only [Fin.snoc_last] at hP
    refine ⟨e₁, he₁, e₂, he₂, hP ▸ hTag, ?_⟩
    convert hRp using 1
    funext i
    cases i using Fin.lastCases with
    | last => simp [f]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [f]
      | cast r => simp [f]
  · rintro ⟨e₁, he₁, e₂, he₂, hTag, hRs⟩
    refine ⟨pair e₁ e₂, hrc.pair_mem he₁ he₂, hTag,
      e₁, he₁, e₂, he₂, by simp, ?_⟩
    convert hRs using 1
    funext i
    cases i using Fin.lastCases with
    | last => simp [f]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [f]
      | cast r => simp [f]

/-! ### 3. Adjoining One Binary Operation to a `TowerRep` -/

/-- One-step extension of a set `V` by all values `{op a b | a, b ∈ V}`. -/
@[expose] noncomputable def addOpSet (V : ZFSet.{u})
    (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  V ∪ ⋃ a : V, ⋃ b : V, ({op a.val b.val} : ZFSet.{u})

theorem mem_addOpSet_iff {V : ZFSet.{u}} {op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {z : ZFSet.{u}} :
    z ∈ addOpSet V op ↔ z ∈ V ∨ ∃ a ∈ V, ∃ b ∈ V, z = op a b := by
  simp only [addOpSet, mem_union, mem_iUnion, mem_singleton]
  exact or_congr_right
    ⟨fun ⟨a, b, h⟩ ↦ ⟨a.val, a.property, b.val, b.property, h⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩⟩

theorem subset_addOpSet (V : ZFSet.{u}) (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) :
    V ⊆ addOpSet V op :=
  fun _ hz ↦ mem_addOpSet_iff.mpr (Or.inl hz)

theorem op_mem_addOpSet {V : ZFSet.{u}} (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    {a b : ZFSet.{u}} (ha : a ∈ V) (hb : b ∈ V) :
    op a b ∈ addOpSet V op :=
  mem_addOpSet_iff.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)

theorem isTransitive_addOpSet {V : ZFSet.{u}} {op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hVtr : V.IsTransitive) (hOpSub : ∀ a ∈ V, ∀ b ∈ V, op a b ⊆ V) :
    (addOpSet V op).IsTransitive := by
  intro z hz x hx
  rcases mem_addOpSet_iff.mp hz with hzV | ⟨a, ha, b, hb, rfl⟩
  · exact subset_addOpSet V op (hVtr.mem_trans hx hzV)
  · exact subset_addOpSet V op (hOpSub a ha b hb hx)

/-- **Single-Operation Extension Theorem**: given a `TowerRep β' V` (with `V` transitive) and a
binary operation `op` satisfying `op a b ⊆ V` for all `a, b ∈ V` whose membership predicate
`x ∈ op a b` is `IsRepD1 rep`, there is a `TowerRep β' (addOpSet V op)` at level
`rep.level + 2`. -/
theorem exists_towerRep_of_op {β' : Ordinal.{u}} (hβ' : 0 < β')
    {V : ZFSet.{u}} (hVtr : V.IsTransitive) (rep : TowerRep β' V)
    (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (hOpSub : ∀ a ∈ V, ∀ b ∈ V, op a b ⊆ V)
    (hMemOp : IsRepD1 rep 3 (fun vs ↦ vs 0 ∈ op (vs 1) (vs 2))) :
    Nonempty (TowerRep β' (addOpSet V op)) := by
  let rep1 := rep.lift hβ'
  let rep2 := rep1.lift hβ'
  let k2 := rep2.level
  let ρ2 := (reductTower β' k2).1
  have hρ2 : 0 < ρ2 := reductTower_pos hβ' k2
  have hrc2 := isRudClosedSet_jensen_of_pos hρ2
  have h0J : natZF.{u} 0 ∈ jensen ρ2 := natZF_mem_jensen hρ2 0
  have h1J : natZF.{u} 1 ∈ jensen ρ2 := natZF_mem_jensen hρ2 1
  -- Build the `IsRepD1` relations for equality and membership across old (`V`) and new (`op a b`)
  have hEq01_1 : IsRepD1 rep1 3 (fun vs ↦ vs 0 = op (vs 1) (vs 2)) := by
    have hBody : IsRepD1 rep 4 (fun vs ↦ vs 3 ∈ vs 0 ↔ vs 3 ∈ op (vs 1) (vs 2)) :=
      (IsRepD1.mem_idx hβ' rep 3 0).iff hβ' (hMemOp.relabel hβ' ![3, 1, 2])
    refine (hBody.all hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_2, snoc_l3]
    constructor
    · intro hAll
      ext x
      constructor
      · intro hx
        have hxV : x ∈ V := hVtr.mem_trans hx (hvs 0)
        exact (hAll x hxV).mp hx
      · intro hx
        have hxV : x ∈ V := hOpSub (vs 1) (hvs 1) (vs 2) (hvs 2) hx
        exact (hAll x hxV).mpr hx
    · intro hEq x _
      rw [hEq]
  have hEq11_1 : IsRepD1 rep1 4 (fun vs ↦ op (vs 0) (vs 1) = op (vs 2) (vs 3)) := by
    have hBody : IsRepD1 rep 5
        (fun vs ↦ vs 4 ∈ op (vs 0) (vs 1) ↔ vs 4 ∈ op (vs 2) (vs 3)) :=
      (hMemOp.relabel hβ' ![4, 0, 1]).iff hβ' (hMemOp.relabel hβ' ![4, 2, 3])
    refine (hBody.all hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_2, snoc_3, snoc_l4]
    constructor
    · intro hAll
      ext x
      constructor
      · intro hx
        exact (hAll x (hOpSub (vs 0) (hvs 0) (vs 1) (hvs 1) hx)).mp hx
      · intro hx
        exact (hAll x (hOpSub (vs 2) (hvs 2) (vs 3) (hvs 3) hx)).mpr hx
    · intro hEq x _
      rw [hEq]
  have hMem10_2 : IsRepD1 rep2 3 (fun vs ↦ op (vs 0) (vs 1) ∈ vs 2) := by
    have hBody : IsRepD1 rep1 4 (fun vs ↦ vs 3 = op (vs 0) (vs 1) ∧ vs 3 ∈ vs 2) :=
      (hEq01_1.relabel hβ' ![3, 0, 1]).and hβ' (IsRepD1.mem_idx hβ' rep1 3 2)
    refine (hBody.ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_2, snoc_l3]
    constructor
    · rintro ⟨w, _, rfl, hw⟩; exact hw
    · intro hMem
      exact ⟨op (vs 0) (vs 1), hVtr.mem_trans hMem (hvs 2), rfl, hMem⟩
  have hMem11_2 : IsRepD1 rep2 4 (fun vs ↦ op (vs 0) (vs 1) ∈ op (vs 2) (vs 3)) := by
    have hBody : IsRepD1 rep1 5
        (fun vs ↦ vs 4 = op (vs 0) (vs 1) ∧ vs 4 ∈ op (vs 2) (vs 3)) :=
      (hEq01_1.relabel hβ' ![4, 0, 1]).and hβ' ((hMemOp.lift hβ').relabel hβ' ![4, 2, 3])
    refine (hBody.ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_2, snoc_3, snoc_l4]
    constructor
    · rintro ⟨w, _, rfl, hw⟩; exact hw
    · intro hMem
      exact ⟨op (vs 0) (vs 1), hOpSub (vs 2) (hvs 2) (vs 3) (hvs 3) hMem, rfl, hMem⟩
  have hEq01_2 : IsRepD1 rep2 3 (fun vs ↦ vs 0 = op (vs 1) (vs 2)) := hEq01_1.lift hβ'
  have hEq11_2 : IsRepD1 rep2 4 (fun vs ↦ op (vs 0) (vs 1) = op (vs 2) (vs 3)) :=
    hEq11_1.lift hβ'
  have hMem01_2 : IsRepD1 rep2 3 (fun vs ↦ vs 0 ∈ op (vs 1) (vs 2)) :=
    (hMemOp.lift hβ').lift hβ'
  -- Define decoding on `jensen ρ2`
  let dec' : ZFSet.{u} → ZFSet.{u} → Prop := fun e v ↦
    (∃ e₀, e = pair (natZF.{u} 0) e₀ ∧ rep2.dec e₀ v) ∨
    (∃ e₁ e₂ a b, e = pair (natZF.{u} 1) (pair e₁ e₂) ∧
      rep2.dec e₁ a ∧ rep2.dec e₂ b ∧ v = op a b)
  have h01ne : natZF.{u} 0 ≠ natZF.{u} 1 := by
    intro h; have := natZF_injective h; omega
  have hDomSub : ∀ e v, dec' e v → e ∈ jensen ρ2 := by
    rintro e v (⟨e₀, rfl, h⟩ | ⟨e₁, e₂, a, b, rfl, h1, h2, _⟩)
    · exact hrc2.pair_mem h0J (rep2.dom_sub _ _ h)
    · exact hrc2.pair_mem h1J (hrc2.pair_mem (rep2.dom_sub _ _ h1) (rep2.dom_sub _ _ h2))
  have hRanSub : ∀ e v, dec' e v → v ∈ addOpSet V op := by
    rintro e v (⟨e₀, _, h⟩ | ⟨e₁, e₂, a, b, _, h1, h2, rfl⟩)
    · exact subset_addOpSet V op (rep2.ran_sub _ _ h)
    · exact op_mem_addOpSet op (rep2.ran_sub _ _ h1) (rep2.ran_sub _ _ h2)
  have hUniq : ∀ e v₁ v₂, dec' e v₁ → dec' e v₂ → v₁ = v₂ := by
    rintro e v₁ v₂ (⟨e₀, rfl, h1⟩ | ⟨e₁, e₂, a₁, b₁, rfl, h1a, h1b, rfl⟩)
      (⟨e₀', hEq, h2⟩ | ⟨e₁', e₂', a₂, b₂, hEq, h2a, h2b, rfl⟩)
    · obtain ⟨_, rfl⟩ := pair_inj.mp hEq; exact rep2.unique _ _ _ h1 h2
    · exact (h01ne (pair_inj.mp hEq).1).elim
    · exact (h01ne (pair_inj.mp hEq).1.symm).elim
    · obtain ⟨_, hP⟩ := pair_inj.mp hEq
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hP
      rw [rep2.unique _ _ _ h1a h2a, rep2.unique _ _ _ h1b h2b]
  have hSurj : ∀ v ∈ addOpSet V op, ∃ e, dec' e v := by
    intro v hv
    rcases mem_addOpSet_iff.mp hv with hvV | ⟨a, ha, b, hb, rfl⟩
    · obtain ⟨e₀, he₀⟩ := rep2.surj v hvV
      exact ⟨pair (natZF.{u} 0) e₀, Or.inl ⟨e₀, rfl, he₀⟩⟩
    · obtain ⟨e₁, he₁⟩ := rep2.surj a ha
      obtain ⟨e₂, he₂⟩ := rep2.surj b hb
      exact ⟨pair (natZF.{u} 1) (pair e₁ e₂),
        Or.inr ⟨e₁, e₂, a, b, rfl, he₁, he₂, rfl⟩⟩
  -- `dom_d1`
  have hDomD1 : IsTowerD1 β' k2 1 (fun xs ↦ ∃ v, dec' (xs 0) v) := by
    have hD0 := (rep2.dom_d1.relabel ![1]).untag hβ' h0J (0 : Fin 1)
    have hD1 := ((rep2.dom_d1.relabel ![1]).and hβ' (rep2.dom_d1.relabel ![2])).untagPair
      hβ' h1J (0 : Fin 1)
    refine (hD0.or hβ' hD1).congr fun xs _ ↦ ?_
    constructor
    · rintro (⟨e₀, _, hTag, v, hv⟩ | ⟨e₁, _, e₂, _, hTag, ⟨a, ha⟩, ⟨b, hb⟩⟩)
      · exact ⟨v, Or.inl ⟨e₀, hTag, hv⟩⟩
      · exact ⟨op a b, Or.inr ⟨e₁, e₂, a, b, hTag, ha, hb, rfl⟩⟩
    · rintro ⟨v, ⟨e₀, hTag, hv⟩ | ⟨e₁, e₂, a, b, hTag, ha, hb, _⟩⟩
      · exact Or.inl ⟨e₀, rep2.dom_sub _ _ hv, hTag, v, hv⟩
      · exact Or.inr
          ⟨e₁, rep2.dom_sub _ _ ha, e₂, rep2.dom_sub _ _ hb, hTag, ⟨a, ha⟩, ⟨b, hb⟩⟩
  -- `eq_d1` (4 tag combinations: 00, 01, 10, 11)
  have hEqD1 : IsTowerD1 β' k2 2
      (fun xs ↦ ∃ v₁ v₂, dec' (xs 0) v₁ ∧ dec' (xs 1) v₂ ∧ v₁ = v₂) := by
    have h00 :=
      ((rep2.eq_d1.relabel (![2, 3] : Fin 2 → Fin 4)).untag hβ' h0J 1).untag hβ' h0J 0
    have h01 := ((IsTowerD1.relabel hEq01_2 (![2, 3, 4] : Fin 3 → Fin 5)).untagPair
      hβ' h1J 1).untag hβ' h0J 0
    have h10 := ((IsTowerD1.relabel hEq01_2 (![4, 2, 3] : Fin 3 → Fin 5)).untag
      hβ' h0J 1).untagPair hβ' h1J 0
    have h11 := ((IsTowerD1.relabel hEq11_2 (![2, 3, 4, 5] : Fin 4 → Fin 6)).untagPair
      hβ' h1J 1).untagPair hβ' h1J 0
    refine (((h00.or hβ' h01).or hβ' h10).or hβ' h11).congr fun xs _ ↦ ?_
    constructor
    · rintro (((⟨e₁, _, hT1, e₂, _, hT2, v₁, v₂, h1, h2, hEq⟩ |
        ⟨e₀, _, hT1, e₁, _, e₂, _, hT2, vs, hvs, hEq⟩) |
        ⟨e₁, _, e₂, _, hT1, e₀, _, hT2, vs, hvs, hEq⟩) |
        ⟨e₁, _, e₂, _, hT1, e₃, _, e₄, _, hT2, vs, hvs, hEq⟩)
      · exact ⟨v₁, v₂, Or.inl ⟨e₁, hT1, h1⟩, Or.inl ⟨e₂, hT2, h2⟩, hEq⟩
      · exact ⟨vs 0, op (vs 1) (vs 2), Or.inl ⟨e₀, hT1, hvs 0⟩,
          Or.inr ⟨e₁, e₂, vs 1, vs 2, hT2, hvs 1, hvs 2, rfl⟩, hEq⟩
      · exact ⟨op (vs 1) (vs 2), vs 0,
          Or.inr ⟨e₁, e₂, vs 1, vs 2, hT1, hvs 1, hvs 2, rfl⟩,
          Or.inl ⟨e₀, hT2, hvs 0⟩, hEq.symm⟩
      · exact ⟨op (vs 0) (vs 1), op (vs 2) (vs 3),
          Or.inr ⟨e₁, e₂, vs 0, vs 1, hT1, hvs 0, hvs 1, rfl⟩,
          Or.inr ⟨e₃, e₄, vs 2, vs 3, hT2, hvs 2, hvs 3, rfl⟩, hEq⟩
    · rintro ⟨v₁, v₂,
        ⟨e₁, hT1, h1⟩ | ⟨e₁, e₂, a₁, b₁, hT1, ha1, hb1, rfl⟩,
        ⟨e₂', hT2, h2⟩ | ⟨e₃, e₄, a₂, b₂, hT2, ha2, hb2, rfl⟩, hEq⟩
      · exact Or.inl (Or.inl (Or.inl ⟨e₁, rep2.dom_sub _ _ h1, hT1,
          e₂', rep2.dom_sub _ _ h2, hT2, v₁, v₂, h1, h2, hEq⟩))
      · refine Or.inl (Or.inl (Or.inr ⟨e₁, rep2.dom_sub _ _ h1, hT1,
          e₃, rep2.dom_sub _ _ ha2, e₄, rep2.dom_sub _ _ hb2, hT2,
          ![v₁, a₂, b₂], fun i ↦ ?_, hEq⟩))
        match i with | 0 => exact h1 | 1 => exact ha2 | 2 => exact hb2
      · refine Or.inl (Or.inr ⟨e₁, rep2.dom_sub _ _ ha1, e₂, rep2.dom_sub _ _ hb1, hT1,
          e₂', rep2.dom_sub _ _ h2, hT2, ![v₂, a₁, b₁], fun i ↦ ?_, hEq.symm⟩)
        match i with | 0 => exact h2 | 1 => exact ha1 | 2 => exact hb1
      · refine Or.inr ⟨e₁, rep2.dom_sub _ _ ha1, e₂, rep2.dom_sub _ _ hb1, hT1,
          e₃, rep2.dom_sub _ _ ha2, e₄, rep2.dom_sub _ _ hb2, hT2,
          ![a₁, b₁, a₂, b₂], fun i ↦ ?_, hEq⟩
        match i with | 0 => exact ha1 | 1 => exact hb1 | 2 => exact ha2 | 3 => exact hb2
  -- `mem_d1` (4 tag combinations: 00, 01, 10, 11)
  have hMemD1 : IsTowerD1 β' k2 2
      (fun xs ↦ ∃ v₁ v₂, dec' (xs 0) v₁ ∧ dec' (xs 1) v₂ ∧ v₁ ∈ v₂) := by
    have h00 :=
      ((rep2.mem_d1.relabel (![2, 3] : Fin 2 → Fin 4)).untag hβ' h0J 1).untag hβ' h0J 0
    have h01 := ((IsTowerD1.relabel hMem01_2 (![2, 3, 4] : Fin 3 → Fin 5)).untagPair
      hβ' h1J 1).untag hβ' h0J 0
    have h10 := ((IsTowerD1.relabel hMem10_2 (![2, 3, 4] : Fin 3 → Fin 5)).untag
      hβ' h0J 1).untagPair hβ' h1J 0
    have h11 := ((IsTowerD1.relabel hMem11_2 (![2, 3, 4, 5] : Fin 4 → Fin 6)).untagPair
      hβ' h1J 1).untagPair hβ' h1J 0
    refine (((h00.or hβ' h01).or hβ' h10).or hβ' h11).congr fun xs _ ↦ ?_
    constructor
    · rintro (((⟨e₁, _, hT1, e₂, _, hT2, v₁, v₂, h1, h2, hM⟩ |
        ⟨e₀, _, hT1, e₁, _, e₂, _, hT2, vs, hvs, hM⟩) |
        ⟨e₁, _, e₂, _, hT1, e₀, _, hT2, vs, hvs, hM⟩) |
        ⟨e₁, _, e₂, _, hT1, e₃, _, e₄, _, hT2, vs, hvs, hM⟩)
      · exact ⟨v₁, v₂, Or.inl ⟨e₁, hT1, h1⟩, Or.inl ⟨e₂, hT2, h2⟩, hM⟩
      · exact ⟨vs 0, op (vs 1) (vs 2), Or.inl ⟨e₀, hT1, hvs 0⟩,
          Or.inr ⟨e₁, e₂, vs 1, vs 2, hT2, hvs 1, hvs 2, rfl⟩, hM⟩
      · exact ⟨op (vs 0) (vs 1), vs 2,
          Or.inr ⟨e₁, e₂, vs 0, vs 1, hT1, hvs 0, hvs 1, rfl⟩,
          Or.inl ⟨e₀, hT2, hvs 2⟩, hM⟩
      · exact ⟨op (vs 0) (vs 1), op (vs 2) (vs 3),
          Or.inr ⟨e₁, e₂, vs 0, vs 1, hT1, hvs 0, hvs 1, rfl⟩,
          Or.inr ⟨e₃, e₄, vs 2, vs 3, hT2, hvs 2, hvs 3, rfl⟩, hM⟩
    · rintro ⟨v₁, v₂,
        ⟨e₁, hT1, h1⟩ | ⟨e₁, e₂, a₁, b₁, hT1, ha1, hb1, rfl⟩,
        ⟨e₂', hT2, h2⟩ | ⟨e₃, e₄, a₂, b₂, hT2, ha2, hb2, rfl⟩, hM⟩
      · exact Or.inl (Or.inl (Or.inl ⟨e₁, rep2.dom_sub _ _ h1, hT1,
          e₂', rep2.dom_sub _ _ h2, hT2, v₁, v₂, h1, h2, hM⟩))
      · refine Or.inl (Or.inl (Or.inr ⟨e₁, rep2.dom_sub _ _ h1, hT1,
          e₃, rep2.dom_sub _ _ ha2, e₄, rep2.dom_sub _ _ hb2, hT2,
          ![v₁, a₂, b₂], fun i ↦ ?_, hM⟩))
        match i with | 0 => exact h1 | 1 => exact ha2 | 2 => exact hb2
      · refine Or.inl (Or.inr ⟨e₁, rep2.dom_sub _ _ ha1, e₂, rep2.dom_sub _ _ hb1, hT1,
          e₂', rep2.dom_sub _ _ h2, hT2, ![a₁, b₁, v₂], fun i ↦ ?_, hM⟩)
        match i with | 0 => exact ha1 | 1 => exact hb1 | 2 => exact h2
      · refine Or.inr ⟨e₁, rep2.dom_sub _ _ ha1, e₂, rep2.dom_sub _ _ hb1, hT1,
          e₃, rep2.dom_sub _ _ ha2, e₄, rep2.dom_sub _ _ hb2, hT2,
          ![a₁, b₁, a₂, b₂], fun i ↦ ?_, hM⟩
        match i with | 0 => exact ha1 | 1 => exact hb1 | 2 => exact ha2 | 3 => exact hb2
  -- `val_d1`
  have hValD1 : IsTowerD1 β' k2 2 (fun xs ↦ xs 1 ∈ jensen ρ2 ∧ dec' (xs 0) (xs 1)) := by
    have hVal0 := (rep2.val_d1.relabel (![2, 1] : Fin 2 → Fin 3)).untag hβ' h0J 0
    have hVal1Core : IsTowerD1 β' k2 3 (fun xs ↦
        xs 0 ∈ jensen ρ2 ∧
          ∃ a b, rep2.dec (xs 1) a ∧ rep2.dec (xs 2) b ∧ xs 0 = op a b) := by
      let k1 := rep1.level
      let ρ1 := (reductTower β' k1).1
      let A1 := (reductTower β' k1).2
      have hS1 : IsTowerS1 β' k1 3 (fun xs ↦
          ∃ y₁ ∈ jensen ρ1, ∃ y₂ ∈ jensen ρ1, ∃ ev ∈ jensen ρ1,
            ReductDec ρ1 A1 (xs 1) y₁ ∧ ReductDec ρ1 A1 (xs 2) y₂ ∧
            (xs 0 ∈ jensen ρ1 ∧ rep1.dec ev (xs 0)) ∧
            ∃ vs : Fin 3 → ZFSet.{u},
              (∀ i, rep1.dec (![ev, y₁, y₂] i) (vs i)) ∧ vs 0 = op (vs 1) (vs 2)) := by
        have h1 : IsTowerS1 β' k1 6 (fun ws ↦ ReductDec ρ1 A1 (ws 1) (ws 3)) :=
          (isTowerS1_reductDec hβ' k1).relabel ![1, 3]
        have h2 : IsTowerS1 β' k1 6 (fun ws ↦ ReductDec ρ1 A1 (ws 2) (ws 4)) :=
          (isTowerS1_reductDec hβ' k1).relabel ![2, 4]
        have h3 : IsTowerS1 β' k1 6 (fun ws ↦ ws 0 ∈ jensen ρ1 ∧ rep1.dec (ws 5) (ws 0)) :=
          rep1.val_d1.1.relabel ![5, 0]
        have h4 : IsTowerS1 β' k1 6 (fun ws ↦
            ∃ vs : Fin 3 → ZFSet.{u},
              (∀ i, rep1.dec (![ws 5, ws 3, ws 4] i) (vs i)) ∧ vs 0 = op (vs 1) (vs 2)) :=
          (hEq01_1.1.relabel (![5, 3, 4] : Fin 3 → Fin 6)).congr fun ws _ ↦
            exists_congr fun vs ↦ and_congr (forall_congr' fun i ↦ by
              match i with | 0 => rfl | 1 => rfl | 2 => rfl) Iff.rfl
        exact ((((h1.and hβ' h2).and hβ' (h3.and hβ' h4)).ex hβ').ex hβ').ex hβ' |>.congr
          fun xs _ ↦ exists_congr fun y₁ ↦ and_congr_right fun _ ↦
            exists_congr fun y₂ ↦ and_congr_right fun _ ↦
              exists_congr fun ev ↦ and_congr_right fun _ ↦ by
                simp only [snoc_0, snoc_1, snoc_2, snoc_3, snoc_4, snoc_l3, snoc_l4, snoc_l5]
                tauto
      refine (isTowerD1_succ_of_s1 hβ' hS1).congr fun xs hxs ↦ ?_
      have hx0ρ2 : xs 0 ∈ jensen ρ2 := hxs 0
      have hx0ρ1 : xs 0 ∈ jensen ρ1 :=
        jensen_subset_of_le (reductTower_le_succ hβ' k1) hx0ρ2
      have hx0V : xs 0 ∈ V :=
        rep.jensen_sub (jensen_subset_of_le (reductTower_le hβ' (Nat.zero_le k2)) hx0ρ2)
      constructor
      · rintro ⟨y₁, _, y₂, _, ev, _, hR1, hR2, ⟨_, hDecV⟩, vs, hvs, hEq⟩
        have hv0 : vs 0 = xs 0 := rep1.unique _ _ _ (hvs 0) hDecV
        exact ⟨hx0ρ2, vs 1, vs 2,
          (towerRep_lift_dec_iff hβ' rep1 _ _).mpr ⟨y₁, hR1, hvs 1⟩,
          (towerRep_lift_dec_iff hβ' rep1 _ _).mpr ⟨y₂, hR2, hvs 2⟩, hv0 ▸ hEq⟩
      · rintro ⟨_, a, b, h1, h2, hEq⟩
        obtain ⟨y₁, hR1, ha⟩ := (towerRep_lift_dec_iff hβ' rep1 _ _).mp h1
        obtain ⟨y₂, hR2, hb⟩ := (towerRep_lift_dec_iff hβ' rep1 _ _).mp h2
        obtain ⟨ev, hev⟩ := rep1.surj (xs 0) hx0V
        refine ⟨y₁, hR1.2.1, y₂, hR2.2.1, ev, rep1.dom_sub _ _ hev, hR1, hR2,
          ⟨hx0ρ1, hev⟩, ![xs 0, a, b], fun i ↦ ?_, hEq⟩
        match i with | 0 => exact hev | 1 => exact ha | 2 => exact hb
    have hVal1 := (hVal1Core.relabel (![1, 2, 3] : Fin 3 → Fin 4)).untagPair hβ' h1J 0
    refine (hVal0.or hβ' hVal1).congr fun xs _ ↦ ?_
    constructor
    · rintro (⟨e₀, _, hTag, hx1, hDec⟩ |
        ⟨e₁, _, e₂, _, hTag, hx1, a, b, ha, hb, hEq⟩)
      · exact ⟨hx1, Or.inl ⟨e₀, hTag, hDec⟩⟩
      · exact ⟨hx1, Or.inr ⟨e₁, e₂, a, b, hTag, ha, hb, hEq⟩⟩
    · rintro ⟨hx1, ⟨e₀, hTag, hDec⟩ | ⟨e₁, e₂, a, b, hTag, ha, hb, hEq⟩⟩
      · exact Or.inl ⟨e₀, rep2.dom_sub _ _ hDec, hTag, hx1, hDec⟩
      · exact Or.inr ⟨e₁, rep2.dom_sub _ _ ha, e₂, rep2.dom_sub _ _ hb, hTag, hx1,
          a, b, ha, hb, hEq⟩
  let decGraph' : ZFSet.{u} :=
    ((jensen ρ2).prod (addOpSet V op)).sep fun p ↦ ∃ e v, p = pair e v ∧ dec' e v
  have hDecGraph' : ∀ e v, pair e v ∈ decGraph' ↔ dec' e v := fun e v ↦ by
    simp only [decGraph', mem_sep, pair_mem_prod]
    constructor
    · rintro ⟨_, e₀, v₀, hEq, h⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq
      exact h
    · intro h
      exact ⟨⟨hDomSub _ _ h, hRanSub _ _ h⟩, e, v, rfl, h⟩
  exact ⟨{
    level := k2
    jensen_sub := fun z hz ↦ subset_addOpSet V op (rep.jensen_sub hz)
    decGraph := decGraph'
    dom_sub := fun _ _ h ↦ hDomSub _ _ ((hDecGraph' _ _).mp h)
    ran_sub := fun _ _ h ↦ hRanSub _ _ ((hDecGraph' _ _).mp h)
    unique := fun _ _ _ h1 h2 ↦ hUniq _ _ _ ((hDecGraph' _ _).mp h1) ((hDecGraph' _ _).mp h2)
    surj := fun v hv ↦ let ⟨e, he⟩ := hSurj v hv; ⟨e, (hDecGraph' _ _).mpr he⟩
    dom_d1 := hDomD1.congr fun _ _ ↦ by simp only [hDecGraph']
    eq_d1 := hEqD1.congr fun _ _ ↦ by simp only [hDecGraph']
    mem_d1 := hMemD1.congr fun _ _ ↦ by simp only [hDecGraph']
    val_d1 := hValD1.congr fun _ _ ↦ by simp only [hDecGraph']; rfl }⟩

/-! ### 4. Derived `IsRepD1` Predicates and Rudimentary Closure Coding -/

private theorem mem_trans_of_pair_mem' {V x y : ZFSet.{u}} (hVtr : V.IsTransitive)
    (hxy : pair x y ∈ V) : x ∈ V ∧ y ∈ V := by
  have hx1 : ({x} : ZFSet.{u}) ∈ V := hVtr.mem_trans (by simp [pair]) hxy
  have hxy1 : ({x, y} : ZFSet.{u}) ∈ V := hVtr.mem_trans (by simp [pair]) hxy
  exact ⟨hVtr.mem_trans (mem_singleton.mpr rfl) hx1, hVtr.mem_trans (by simp) hxy1⟩

theorem isRepD1_eq_upair {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (hVtr : V.IsTransitive) (rep : TowerRep β' V) :
    IsRepD1 (rep.lift hβ') 3 (fun vs ↦ vs 0 = {vs 1, vs 2}) := by
  have hBody : IsRepD1 rep 4 (fun vs ↦ vs 3 ∈ vs 0 ↔ vs 3 = vs 1 ∨ vs 3 = vs 2) :=
    (IsRepD1.mem_idx hβ' rep 3 0).iff hβ'
      ((IsRepD1.eq_idx hβ' rep 3 1).or hβ' (IsRepD1.eq_idx hβ' rep 3 2))
  refine (hBody.all hβ').congr fun vs hvs ↦ ?_
  simp only [snoc_0, snoc_1, snoc_2, snoc_l3]
  constructor
  · intro hAll
    ext x
    simp only [mem_insert_iff, mem_singleton]
    constructor
    · intro hx; exact (hAll x (hVtr.mem_trans hx (hvs 0))).mp hx
    · rintro (rfl | rfl)
      · exact (hAll (vs 1) (hvs 1)).mpr (Or.inl rfl)
      · exact (hAll (vs 2) (hvs 2)).mpr (Or.inr rfl)
  · intro hEq x _; rw [hEq]; simp

theorem isRepD1_eq_pair {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (hVtr : V.IsTransitive) (rep : TowerRep β' V) :
    IsRepD1 (rep.liftN hβ' 3) 3 (fun vs ↦ vs 0 = pair (vs 1) (vs 2)) := by
  let rep1 := rep.lift hβ'
  have hU := isRepD1_eq_upair hβ' hVtr rep
  have hBody : IsRepD1 rep1 5
      (fun vs ↦ vs 0 = {vs 3, vs 4} ∧ vs 3 = {vs 1, vs 1} ∧ vs 4 = {vs 1, vs 2}) :=
    (hU.relabel hβ' ![0, 3, 4]).and hβ'
      ((hU.relabel hβ' ![3, 1, 1]).and hβ' (hU.relabel hβ' ![4, 1, 2]))
  refine ((hBody.ex hβ').ex hβ').congr fun vs hvs ↦ ?_
  simp only [snoc_0, snoc_1, snoc_2, snoc_3, snoc_l3, snoc_l4]
  constructor
  · rintro ⟨s₁, _, s₂, _, h0, h1, h2⟩
    rw [h0, h1, h2]; simp [pair]
  · intro hEq
    have hs1 : ({vs 1} : ZFSet.{u}) ∈ V := hVtr.mem_trans (by simp [pair]) (hEq ▸ hvs 0)
    have hs2 : ({vs 1, vs 2} : ZFSet.{u}) ∈ V := hVtr.mem_trans (by simp [pair]) (hEq ▸ hvs 0)
    exact ⟨{vs 1}, hs1, {vs 1, vs 2}, hs2, hEq, by simp, rfl⟩

theorem isRepD1_pair_mem {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (hVtr : V.IsTransitive) (rep : TowerRep β' V) :
    IsRepD1 (rep.liftN hβ' 4) 3 (fun vs ↦ pair (vs 0) (vs 1) ∈ vs 2) := by
  have hP := isRepD1_eq_pair hβ' hVtr rep
  have hBody : IsRepD1 (rep.liftN hβ' 3) 4
      (fun vs ↦ vs 3 = pair (vs 0) (vs 1) ∧ vs 3 ∈ vs 2) :=
    (hP.relabel hβ' ![3, 0, 1]).and hβ' (IsRepD1.mem_idx hβ' (rep.liftN hβ' 3) 3 2)
  refine (hBody.ex hβ').congr fun vs hvs ↦ ?_
  simp only [snoc_0, snoc_1, snoc_2, snoc_l3]
  constructor
  · rintro ⟨p, _, rfl, hp⟩; exact hp
  · intro hM; exact ⟨pair (vs 0) (vs 1), hVtr.mem_trans hM (hvs 2), rfl, hM⟩

theorem isRepD1_eq_zfImg {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (hVtr : V.IsTransitive) (rep : TowerRep β' V) :
    IsRepD1 (rep.liftN hβ' 5) 3 (fun vs ↦ vs 0 = zfImg (vs 1) (vs 2)) := by
  have hPM := isRepD1_pair_mem hβ' hVtr rep
  have hBody : IsRepD1 (rep.liftN hβ' 4) 4
      (fun vs ↦ vs 3 ∈ vs 0 ↔ pair (vs 2) (vs 3) ∈ vs 1) :=
    (IsRepD1.mem_idx hβ' (rep.liftN hβ' 4) 3 0).iff hβ' (hPM.relabel hβ' ![2, 3, 1])
  refine (hBody.all hβ').congr fun vs hvs ↦ ?_
  simp only [snoc_0, snoc_1, snoc_2, snoc_l3]
  constructor
  · intro hAll
    ext y
    rw [mem_zfImg_iff]
    constructor
    · intro hy; exact (hAll y (hVtr.mem_trans hy (hvs 0))).mp hy
    · intro hby
      have hyV : y ∈ V := (mem_trans_of_pair_mem' hVtr (hVtr.mem_trans hby (hvs 1))).2
      exact (hAll y hyV).mpr hby
  · intro hEq y _; rw [hEq]; exact mem_zfImg_iff

private theorem addOp_upair {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (hVtr : V.IsTransitive) (rep : TowerRep β' V) :
    let W := addOpSet V (fun a b ↦ {a, b})
    W.IsTransitive ∧ V ⊆ W ∧ (∀ a ∈ V, ∀ b ∈ V, ({a, b} : ZFSet.{u}) ∈ W) ∧
      Nonempty (TowerRep β' W) := by
  have hSub : ∀ a ∈ V, ∀ b ∈ V, ({a, b} : ZFSet.{u}) ⊆ V := fun a ha b hb x hx ↦ by
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · exact mem_singleton.mp hx ▸ hb
  have hMem : IsRepD1 rep 3 (fun vs ↦ vs 0 ∈ ({vs 1, vs 2} : ZFSet.{u})) :=
    ((IsRepD1.eq_idx hβ' rep 0 1).or hβ' (IsRepD1.eq_idx hβ' rep 0 2)).congr fun _ _ ↦ by simp
  exact ⟨isTransitive_addOpSet hVtr hSub, subset_addOpSet _ _,
    fun a ha b hb ↦ op_mem_addOpSet _ ha hb, exists_towerRep_of_op hβ' hVtr rep _ hSub hMem⟩

private theorem addOp_zfImg {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (hVtr : V.IsTransitive) (rep : TowerRep β' V) :
    let W := addOpSet V zfImg
    W.IsTransitive ∧ V ⊆ W ∧ (∀ a ∈ V, ∀ b ∈ V, zfImg a b ∈ W) ∧
      Nonempty (TowerRep β' W) := by
  have hSub : ∀ a ∈ V, ∀ b ∈ V, zfImg a b ⊆ V := fun a ha _ _ y hy ↦
    (mem_trans_of_pair_mem' hVtr (hVtr.mem_trans (mem_zfImg_iff.mp hy) ha)).2
  have hMem : IsRepD1 (rep.liftN hβ' 4) 3 (fun vs ↦ vs 0 ∈ zfImg (vs 1) (vs 2)) :=
    ((isRepD1_pair_mem hβ' hVtr rep).relabel hβ' ![2, 0, 1]).congr fun _ _ ↦ mem_zfImg_iff.symm
  exact ⟨isTransitive_addOpSet hVtr hSub, subset_addOpSet _ _,
    fun a ha b hb ↦ op_mem_addOpSet _ ha hb,
    exists_towerRep_of_op hβ' hVtr (rep.liftN hβ' 4) _ hSub hMem⟩

/-- **Rudimentary-Step Tower Extension**: every transitive set `U` with a `TowerRep β' U` embeds
into a transitive set `W ⊇ U` containing `basisOp i a b` for all `i : Fin 17` and `a, b ∈ U`,
which also admits a `TowerRep β' W`. -/
theorem exists_towerRep_rudStep {β' : Ordinal.{u}} (hβ' : 0 < β') {U : ZFSet.{u}}
    (hUtr : U.IsTransitive) (rep0 : TowerRep β' U) :
    ∃ W : ZFSet.{u}, W.IsTransitive ∧ U ⊆ W ∧
      (∀ (i : Fin 17) (a b : ZFSet.{u}), a ∈ U → b ∈ U → basisOp i a b ∈ W) ∧
      Nonempty (TowerRep β' W) := by
  -- Stages 1-2: unordered pairs and ordered pairs over `U`
  obtain ⟨h1tr, h01, hUp1, ⟨rep1⟩⟩ := addOp_upair hβ' hUtr rep0
  set V1 := addOpSet U (fun a b ↦ {a, b})
  obtain ⟨h2tr, h12, hUp2, ⟨rep2⟩⟩ := addOp_upair hβ' h1tr rep1
  set V2 := addOpSet V1 (fun a b ↦ {a, b})
  have hPairU : ∀ a ∈ U, ∀ b ∈ U, pair a b ∈ V2 := fun a ha b hb ↦ by
    have hs1 : ({a} : ZFSet.{u}) ∈ V1 := by simpa using hUp1 a ha a ha
    exact hUp2 {a} hs1 {a, b} (hUp1 a ha b hb)
  -- Stage 3: `zfImg` over `V2`
  obtain ⟨h3tr, h23, hImg3, ⟨rep3⟩⟩ := addOp_zfImg hβ' h2tr rep2
  set V3 := addOpSet V2 zfImg
  -- Stages 4-5: unordered pairs and ordered pairs over `V3`
  obtain ⟨h4tr, h34, hUp4, ⟨rep4⟩⟩ := addOp_upair hβ' h3tr rep3
  set V4 := addOpSet V3 (fun a b ↦ {a, b})
  obtain ⟨h5tr, h45, hUp5, ⟨rep5⟩⟩ := addOp_upair hβ' h4tr rep4
  set V5 := addOpSet V4 (fun a b ↦ {a, b})
  have hPairV3 : ∀ a ∈ V3, ∀ b ∈ V3, pair a b ∈ V5 := fun a ha b hb ↦ by
    have hs1 : ({a} : ZFSet.{u}) ∈ V4 := by simpa using hUp4 a ha a ha
    exact hUp5 {a} hs1 {a, b} (hUp4 a ha b hb)
  have h05 : U ⊆ V5 := fun x hx ↦ h45 (h34 (h23 (h12 (h01 hx))))
  have h25 : V2 ⊆ V5 := fun x hx ↦ h45 (h34 (h23 hx))
  -- Stage 6: `a \ b`
  have hSub6 : ∀ a ∈ V5, ∀ b ∈ V5, a \ b ⊆ V5 := fun a ha _ _ x hx ↦
    h5tr.mem_trans (mem_sdiff.mp hx).1 ha
  have hMem6 : IsRepD1 rep5 3 (fun vs ↦ vs 0 ∈ vs 1 \ vs 2) :=
    ((IsRepD1.mem_idx hβ' rep5 0 1).and hβ' ((IsRepD1.mem_idx hβ' rep5 0 2).not hβ')).congr
      fun _ _ ↦ by simp
  obtain ⟨rep6⟩ := exists_towerRep_of_op hβ' h5tr rep5 (fun a b ↦ a \ b) hSub6 hMem6
  set V6 := addOpSet V5 (fun a b ↦ a \ b)
  have h6tr := isTransitive_addOpSet h5tr hSub6
  have h56 : V5 ⊆ V6 := subset_addOpSet _ _
  -- Stage 7: `a ∪ b`
  have hSub7 : ∀ a ∈ V6, ∀ b ∈ V6, a ∪ b ⊆ V6 := fun a ha b hb x hx ↦ by
    rcases mem_union.mp hx with h | h
    · exact h6tr.mem_trans h ha
    · exact h6tr.mem_trans h hb
  have hMem7 : IsRepD1 rep6 3 (fun vs ↦ vs 0 ∈ vs 1 ∪ vs 2) :=
    ((IsRepD1.mem_idx hβ' rep6 0 1).or hβ' (IsRepD1.mem_idx hβ' rep6 0 2)).congr
      fun _ _ ↦ by simp
  obtain ⟨rep7⟩ := exists_towerRep_of_op hβ' h6tr rep6 (fun a b ↦ a ∪ b) hSub7 hMem7
  set V7 := addOpSet V6 (fun a b ↦ a ∪ b)
  have h7tr := isTransitive_addOpSet h6tr hSub7
  have h67 : V6 ⊆ V7 := subset_addOpSet _ _
  -- Stage 8: `⋃₀ a`
  have hSub8 : ∀ a ∈ V7, ∀ b ∈ V7, ⋃₀ a ⊆ V7 := fun a ha _ _ x hx ↦ by
    obtain ⟨y, hya, hxy⟩ := mem_sUnion.mp hx
    exact h7tr.mem_trans hxy (h7tr.mem_trans hya ha)
  have hMem8 : IsRepD1 (rep7.lift hβ') 3 (fun vs ↦ vs 0 ∈ ⋃₀ (vs 1)) := by
    have hB : IsRepD1 rep7 4 (fun vs ↦ vs 3 ∈ vs 1 ∧ vs 0 ∈ vs 3) :=
      (IsRepD1.mem_idx hβ' rep7 3 1).and hβ' (IsRepD1.mem_idx hβ' rep7 0 3)
    refine (hB.ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_l3, mem_sUnion]
    exact ⟨fun ⟨y, _, h1, h2⟩ ↦ ⟨y, h1, h2⟩,
      fun ⟨y, h1, h2⟩ ↦ ⟨y, h7tr.mem_trans h1 (hvs 1), h1, h2⟩⟩
  obtain ⟨rep8⟩ :=
    exists_towerRep_of_op hβ' h7tr (rep7.lift hβ') (fun a _ ↦ ⋃₀ a) hSub8 hMem8
  set V8 := addOpSet V7 (fun a _ ↦ ⋃₀ a)
  have h8tr := isTransitive_addOpSet h7tr hSub8
  have h78 : V7 ⊆ V8 := subset_addOpSet _ _
  -- Stage 9: `(prod a b) ∩ V8`
  have hSub9 : ∀ a ∈ V8, ∀ b ∈ V8, (prod a b) ∩ V8 ⊆ V8 :=
    fun _ _ _ _ _ hx ↦ (mem_inter.mp hx).2
  have hMem9 : IsRepD1 (rep8.liftN hβ' 5) 3 (fun vs ↦ vs 0 ∈ (prod (vs 1) (vs 2)) ∩ V8) := by
    let r3 := rep8.liftN hβ' 3
    have hB : IsRepD1 r3 5
        (fun vs ↦ vs 3 ∈ vs 1 ∧ vs 4 ∈ vs 2 ∧ vs 0 = pair (vs 3) (vs 4)) :=
      (IsRepD1.mem_idx hβ' r3 3 1).and hβ'
        ((IsRepD1.mem_idx hβ' r3 4 2).and hβ'
          ((isRepD1_eq_pair hβ' h8tr rep8).relabel hβ' ![0, 3, 4]))
    refine ((hB.ex hβ').ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_2, snoc_3, snoc_l3, snoc_l4, mem_inter, mem_prod, hvs 0,
      and_true]
    constructor
    · rintro ⟨x, _, y, _, hx, hy, hEq⟩; exact ⟨x, hx, y, hy, hEq⟩
    · rintro ⟨x, hx, y, hy, hEq⟩
      exact ⟨x, h8tr.mem_trans hx (hvs 1), y, h8tr.mem_trans hy (hvs 2), hx, hy, hEq⟩
  obtain ⟨rep9⟩ :=
    exists_towerRep_of_op hβ' h8tr (rep8.liftN hβ' 5) (fun a b ↦ (prod a b) ∩ V8) hSub9 hMem9
  set V9 := addOpSet V8 (fun a b ↦ (prod a b) ∩ V8)
  have h9tr := isTransitive_addOpSet h8tr hSub9
  have h89 : V8 ⊆ V9 := subset_addOpSet _ _
  -- Stage 10: `zfDom a`
  have hSub10 : ∀ a ∈ V9, ∀ b ∈ V9, zfDom a ⊆ V9 := fun a ha _ _ x hx ↦ by
    obtain ⟨y, hxy⟩ := mem_zfDom_iff.mp hx
    exact (mem_trans_of_pair_mem' h9tr (h9tr.mem_trans hxy ha)).1
  have hMem10 : IsRepD1 (rep9.liftN hβ' 5) 3 (fun vs ↦ vs 0 ∈ zfDom (vs 1)) := by
    have hB : IsRepD1 (rep9.liftN hβ' 4) 4 (fun vs ↦ pair (vs 0) (vs 3) ∈ vs 1) :=
      (isRepD1_pair_mem hβ' h9tr rep9).relabel hβ' ![0, 3, 1]
    refine (hB.ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_l3, mem_zfDom_iff]
    exact ⟨fun ⟨y, _, h⟩ ↦ ⟨y, h⟩, fun ⟨y, h⟩ ↦
      ⟨y, (mem_trans_of_pair_mem' h9tr (h9tr.mem_trans h (hvs 1))).2, h⟩⟩
  obtain ⟨rep10⟩ :=
    exists_towerRep_of_op hβ' h9tr (rep9.liftN hβ' 5) (fun a _ ↦ zfDom a) hSub10 hMem10
  set V10 := addOpSet V9 (fun a _ ↦ zfDom a)
  have h10tr := isTransitive_addOpSet h9tr hSub10
  have h910 : V9 ⊆ V10 := subset_addOpSet _ _
  -- Stage 11: `zfRan a`
  have hSub11 : ∀ a ∈ V10, ∀ b ∈ V10, zfRan a ⊆ V10 := fun a ha _ _ y hy ↦ by
    obtain ⟨x, hxy⟩ := mem_zfRan_iff.mp hy
    exact (mem_trans_of_pair_mem' h10tr (h10tr.mem_trans hxy ha)).2
  have hMem11 : IsRepD1 (rep10.liftN hβ' 5) 3 (fun vs ↦ vs 0 ∈ zfRan (vs 1)) := by
    have hB : IsRepD1 (rep10.liftN hβ' 4) 4 (fun vs ↦ pair (vs 3) (vs 0) ∈ vs 1) :=
      (isRepD1_pair_mem hβ' h10tr rep10).relabel hβ' ![3, 0, 1]
    refine (hB.ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_l3, mem_zfRan_iff]
    exact ⟨fun ⟨x, _, h⟩ ↦ ⟨x, h⟩, fun ⟨x, h⟩ ↦
      ⟨x, (mem_trans_of_pair_mem' h10tr (h10tr.mem_trans h (hvs 1))).1, h⟩⟩
  obtain ⟨rep11⟩ :=
    exists_towerRep_of_op hβ' h10tr (rep10.liftN hβ' 5) (fun a _ ↦ zfRan a) hSub11 hMem11
  set V11 := addOpSet V10 (fun a _ ↦ zfRan a)
  have h11tr := isTransitive_addOpSet h10tr hSub11
  have h1011 : V10 ⊆ V11 := subset_addOpSet _ _
  -- Stage 12: `(zfSwap a) ∩ V11`
  have hSub12 : ∀ a ∈ V11, ∀ b ∈ V11, (zfSwap a) ∩ V11 ⊆ V11 :=
    fun _ _ _ _ _ hx ↦ (mem_inter.mp hx).2
  have hMem12 : IsRepD1 (rep11.liftN hβ' 6) 3 (fun vs ↦ vs 0 ∈ (zfSwap (vs 1)) ∩ V11) := by
    have hB : IsRepD1 (rep11.liftN hβ' 4) 5
        (fun vs ↦ pair (vs 3) (vs 4) ∈ vs 1 ∧ vs 0 = pair (vs 4) (vs 3)) :=
      ((isRepD1_pair_mem hβ' h11tr rep11).relabel hβ' ![3, 4, 1]).and hβ'
        (((isRepD1_eq_pair hβ' h11tr rep11).lift hβ').relabel hβ' ![0, 4, 3])
    refine ((hB.ex hβ').ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_3, snoc_l3, snoc_l4, mem_inter, mem_zfSwap_iff, hvs 0,
      and_true]
    constructor
    · rintro ⟨x, _, y, _, h1, h2⟩; exact ⟨x, y, h1, h2⟩
    · rintro ⟨x, y, h1, h2⟩
      obtain ⟨hxV, hyV⟩ := mem_trans_of_pair_mem' h11tr (h11tr.mem_trans h1 (hvs 1))
      exact ⟨x, hxV, y, hyV, h1, h2⟩
  obtain ⟨rep12⟩ := exists_towerRep_of_op hβ' h11tr (rep11.liftN hβ' 6)
    (fun a _ ↦ (zfSwap a) ∩ V11) hSub12 hMem12
  set V12 := addOpSet V11 (fun a _ ↦ (zfSwap a) ∩ V11)
  have h12tr := isTransitive_addOpSet h11tr hSub12
  have h1112 : V11 ⊆ V12 := subset_addOpSet _ _
  -- Stage 13: `(zfFstRel a) ∩ V12`
  have hSub13 : ∀ a ∈ V12, ∀ b ∈ V12, (zfFstRel a) ∩ V12 ⊆ V12 :=
    fun _ _ _ _ _ hx ↦ (mem_inter.mp hx).2
  have hMem13 : IsRepD1 (rep12.liftN hβ' 6) 3 (fun vs ↦ vs 0 ∈ (zfFstRel (vs 1)) ∩ V12) := by
    let r3 := rep12.liftN hβ' 3
    have hP := isRepD1_eq_pair hβ' h12tr rep12
    have hB : IsRepD1 r3 6
        (fun vs ↦ vs 3 ∈ vs 1 ∧ vs 3 = pair (vs 4) (vs 5) ∧ vs 0 = pair (vs 3) (vs 4)) :=
      (IsRepD1.mem_idx hβ' r3 3 1).and hβ'
        ((hP.relabel hβ' ![3, 4, 5]).and hβ' (hP.relabel hβ' ![0, 3, 4]))
    refine (((hB.ex hβ').ex hβ').ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_3, snoc_4, snoc_l3, snoc_l4, snoc_l5, mem_inter,
      mem_zfFstRel_iff, hvs 0, and_true]
    constructor
    · rintro ⟨p, _, x, _, y, _, hp, rfl, h0⟩; exact ⟨x, y, hp, h0⟩
    · rintro ⟨x, y, hxy, h0⟩
      have hpV := h12tr.mem_trans hxy (hvs 1)
      obtain ⟨hxV, hyV⟩ := mem_trans_of_pair_mem' h12tr hpV
      exact ⟨pair x y, hpV, x, hxV, y, hyV, hxy, rfl, h0⟩
  obtain ⟨rep13⟩ := exists_towerRep_of_op hβ' h12tr (rep12.liftN hβ' 6)
    (fun a _ ↦ (zfFstRel a) ∩ V12) hSub13 hMem13
  set V13 := addOpSet V12 (fun a _ ↦ (zfFstRel a) ∩ V12)
  have h13tr := isTransitive_addOpSet h12tr hSub13
  have h1213 : V12 ⊆ V13 := subset_addOpSet _ _
  -- Stage 14: `(zfSndRel a) ∩ V13`
  have hSub14 : ∀ a ∈ V13, ∀ b ∈ V13, (zfSndRel a) ∩ V13 ⊆ V13 :=
    fun _ _ _ _ _ hx ↦ (mem_inter.mp hx).2
  have hMem14 : IsRepD1 (rep13.liftN hβ' 6) 3 (fun vs ↦ vs 0 ∈ (zfSndRel (vs 1)) ∩ V13) := by
    let r3 := rep13.liftN hβ' 3
    have hP := isRepD1_eq_pair hβ' h13tr rep13
    have hB : IsRepD1 r3 6
        (fun vs ↦ vs 3 ∈ vs 1 ∧ vs 3 = pair (vs 4) (vs 5) ∧ vs 0 = pair (vs 3) (vs 5)) :=
      (IsRepD1.mem_idx hβ' r3 3 1).and hβ'
        ((hP.relabel hβ' ![3, 4, 5]).and hβ' (hP.relabel hβ' ![0, 3, 5]))
    refine (((hB.ex hβ').ex hβ').ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_3, snoc_4, snoc_l3, snoc_l4, snoc_l5, mem_inter,
      mem_zfSndRel_iff, hvs 0, and_true]
    constructor
    · rintro ⟨p, _, x, _, y, _, hp, rfl, h0⟩; exact ⟨x, y, hp, h0⟩
    · rintro ⟨x, y, hxy, h0⟩
      have hpV := h13tr.mem_trans hxy (hvs 1)
      obtain ⟨hxV, hyV⟩ := mem_trans_of_pair_mem' h13tr hpV
      exact ⟨pair x y, hpV, x, hxV, y, hyV, hxy, rfl, h0⟩
  obtain ⟨rep14⟩ := exists_towerRep_of_op hβ' h13tr (rep13.liftN hβ' 6)
    (fun a _ ↦ (zfSndRel a) ∩ V13) hSub14 hMem14
  set V14 := addOpSet V13 (fun a _ ↦ (zfSndRel a) ∩ V13)
  have h14tr := isTransitive_addOpSet h13tr hSub14
  have h1314 : V13 ⊆ V14 := subset_addOpSet _ _
  -- Stage 15: `(zfRelComp a b) ∩ V14`
  have hSub15 : ∀ a ∈ V14, ∀ b ∈ V14, (zfRelComp a b) ∩ V14 ⊆ V14 :=
    fun _ _ _ _ _ hx ↦ (mem_inter.mp hx).2
  have hMem15 : IsRepD1 (rep14.liftN hβ' 7) 3
      (fun vs ↦ vs 0 ∈ (zfRelComp (vs 1) (vs 2)) ∩ V14) := by
    have hPM := isRepD1_pair_mem hβ' h14tr rep14
    have hP := (isRepD1_eq_pair hβ' h14tr rep14).lift hβ'
    have hB : IsRepD1 (rep14.liftN hβ' 4) 6
        (fun vs ↦ pair (vs 3) (vs 4) ∈ vs 1 ∧ pair (vs 4) (vs 5) ∈ vs 2 ∧
          vs 0 = pair (vs 3) (vs 5)) :=
      (hPM.relabel hβ' ![3, 4, 1]).and hβ'
        ((hPM.relabel hβ' ![4, 5, 2]).and hβ' (hP.relabel hβ' ![0, 3, 5]))
    refine (((hB.ex hβ').ex hβ').ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_2, snoc_3, snoc_4, snoc_l3, snoc_l4, snoc_l5, mem_inter,
      mem_zfRelComp_iff, hvs 0, and_true]
    constructor
    · rintro ⟨x, _, y, _, z, _, h1, h2, h0⟩; exact ⟨x, y, z, h1, h2, h0⟩
    · rintro ⟨x, y, z, h1, h2, h0⟩
      obtain ⟨hxV, hyV⟩ := mem_trans_of_pair_mem' h14tr (h14tr.mem_trans h1 (hvs 1))
      have hzV := (mem_trans_of_pair_mem' h14tr (h14tr.mem_trans h2 (hvs 2))).2
      exact ⟨x, hxV, y, hyV, z, hzV, h1, h2, h0⟩
  obtain ⟨rep15⟩ :=
    exists_towerRep_of_op hβ' h14tr (rep14.liftN hβ' 7) (fun a b ↦ (zfRelComp a b) ∩ V14)
      hSub15 hMem15
  set V15 := addOpSet V14 (fun a b ↦ (zfRelComp a b) ∩ V14)
  have h15tr := isTransitive_addOpSet h14tr hSub15
  have h1415 : V14 ⊆ V15 := subset_addOpSet _ _
  -- Stage 16: `(zfFlat a) ∩ V15`
  have hSub16 : ∀ a ∈ V15, ∀ b ∈ V15, (zfFlat a) ∩ V15 ⊆ V15 :=
    fun _ _ _ _ _ hx ↦ (mem_inter.mp hx).2
  have hMem16 : IsRepD1 (rep15.liftN hβ' 7) 3 (fun vs ↦ vs 0 ∈ (zfFlat (vs 1)) ∩ V15) := by
    let r4 := rep15.liftN hβ' 4
    have hPM := isRepD1_pair_mem hβ' h15tr rep15
    have hP := (isRepD1_eq_pair hβ' h15tr rep15).lift hβ'
    have hB : IsRepD1 r4 6
        (fun vs ↦ pair (vs 3) (vs 4) ∈ vs 1 ∧ vs 5 ∈ vs 4 ∧ vs 0 = pair (vs 3) (vs 5)) :=
      (hPM.relabel hβ' ![3, 4, 1]).and hβ'
        ((IsRepD1.mem_idx hβ' r4 5 4).and hβ' (hP.relabel hβ' ![0, 3, 5]))
    refine (((hB.ex hβ').ex hβ').ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_3, snoc_4, snoc_l3, snoc_l4, snoc_l5, mem_inter,
      mem_zfFlat_iff, hvs 0, and_true]
    constructor
    · rintro ⟨x, _, y, _, w, _, h1, h2, h0⟩; exact ⟨x, y, w, h1, h2, h0⟩
    · rintro ⟨x, y, w, h1, h2, h0⟩
      obtain ⟨hxV, hyV⟩ := mem_trans_of_pair_mem' h15tr (h15tr.mem_trans h1 (hvs 1))
      exact ⟨x, hxV, y, hyV, w, h15tr.mem_trans h2 hyV, h1, h2, h0⟩
  obtain ⟨rep16⟩ := exists_towerRep_of_op hβ' h15tr (rep15.liftN hβ' 7)
    (fun a _ ↦ (zfFlat a) ∩ V15) hSub16 hMem16
  set V16 := addOpSet V15 (fun a _ ↦ (zfFlat a) ∩ V15)
  have h16tr := isTransitive_addOpSet h15tr hSub16
  have h1516 : V15 ⊆ V16 := subset_addOpSet _ _
  -- Stage 17: `(zfFiberGraph a b) ∩ V16`
  have hSub17 : ∀ a ∈ V16, ∀ b ∈ V16, (zfFiberGraph a b) ∩ V16 ⊆ V16 :=
    fun _ _ _ _ _ hx ↦ (mem_inter.mp hx).2
  have hMem17 : IsRepD1 (rep16.liftN hβ' 7) 3
      (fun vs ↦ vs 0 ∈ (zfFiberGraph (vs 1) (vs 2)) ∩ V16) := by
    let r5 := rep16.liftN hβ' 5
    have hI := isRepD1_eq_zfImg hβ' h16tr rep16
    have hP := ((isRepD1_eq_pair hβ' h16tr rep16).lift hβ').lift hβ'
    have hB : IsRepD1 r5 5
        (fun vs ↦ vs 3 ∈ vs 1 ∧ vs 4 = zfImg (vs 2) (vs 3) ∧ vs 0 = pair (vs 3) (vs 4)) :=
      (IsRepD1.mem_idx hβ' r5 3 1).and hβ'
        ((hI.relabel hβ' ![4, 2, 3]).and hβ' (hP.relabel hβ' ![0, 3, 4]))
    refine ((hB.ex hβ').ex hβ').congr fun vs hvs ↦ ?_
    simp only [snoc_0, snoc_1, snoc_2, snoc_3, snoc_l3, snoc_l4, mem_inter, mem_zfFiberGraph_iff,
      hvs 0, and_true]
    constructor
    · rintro ⟨x, _, g, _, hx, rfl, h0⟩; exact ⟨x, hx, h0⟩
    · rintro ⟨x, hx, h0⟩
      obtain ⟨hxV, hgV⟩ := mem_trans_of_pair_mem' h16tr (h0 ▸ hvs 0)
      exact ⟨x, hxV, zfImg (vs 2) x, hgV, hx, rfl, h0⟩
  obtain ⟨rep17⟩ :=
    exists_towerRep_of_op hβ' h16tr (rep16.liftN hβ' 7) (fun a b ↦ (zfFiberGraph a b) ∩ V16)
      hSub17 hMem17
  set V17 := addOpSet V16 (fun a b ↦ (zfFiberGraph a b) ∩ V16)
  have h17tr := isTransitive_addOpSet h16tr hSub17
  have h1617 : V16 ⊆ V17 := subset_addOpSet _ _
  -- Collect chain inclusions
  have h517 : V5 ⊆ V17 := fun x hx ↦
    h1617 (h1516 (h1415 (h1314 (h1213 (h1112 (h1011 (h910 (h89 (h78 (h67 (h56 hx)))))))))))
  have h017 : U ⊆ V17 := fun x hx ↦ h517 (h05 hx)
  refine ⟨V17, h17tr, h017, ?_, ⟨rep17⟩⟩
  intro ⟨i, hi⟩ a b ha hb
  have ha5 : a ∈ V5 := h05 ha
  have hb5 : b ∈ V5 := h05 hb
  have ha8 : a ∈ V8 := h78 (h67 (h56 ha5))
  have hb8 : b ∈ V8 := h78 (h67 (h56 hb5))
  have ha11 : a ∈ V11 := h1011 (h910 (h89 ha8))
  have ha12 : a ∈ V12 := h1112 ha11
  have ha13 : a ∈ V13 := h1213 ha12
  have ha14 : a ∈ V14 := h1314 ha13
  have hb14 : b ∈ V14 := h1314 (h1213 (h1112 (h1011 (h910 (h89 hb8)))))
  have ha15 : a ∈ V15 := h1415 ha14
  have ha16 : a ∈ V16 := h1516 ha15
  have hb16 : b ∈ V16 := h1516 (h1415 hb14)
  match i with
  | 0 => exact h517 (h45 (h34 (h23 (h12 (hUp1 a ha b hb)))))
  | 1 => exact h517 (h45 (h34 (h23 (hPairU a ha b hb))))
  | 2 => exact h1617 (h1516 (h1415 (h1314 (h1213 (h1112 (h1011 (h910 (h89 (h78 (h67
      (op_mem_addOpSet (fun x y ↦ x \ y) ha5 hb5)))))))))))
  | 3 => exact h1617 (h1516 (h1415 (h1314 (h1213 (h1112 (h1011 (h910 (h89 (h78
      (op_mem_addOpSet (fun x y ↦ x ∪ y) (h56 ha5) (h56 hb5)))))))))))
  | 4 => exact h1617 (h1516 (h1415 (h1314 (h1213 (h1112 (h1011 (h910 (h89
      (op_mem_addOpSet (fun x _ ↦ ⋃₀ x) (h67 (h56 ha5)) (h67 (h56 hb5)))))))))))
  | 5 =>
    simp only [basisOp_def]
    have hEq : (prod a b) ∩ V8 = prod a b := by
      ext z; simp only [mem_inter, and_iff_left_iff_imp, mem_prod]
      rintro ⟨x, hx, y, hy, rfl⟩
      exact h78 (h67 (h56 (h25 (hPairU x (hUtr.mem_trans hx ha) y (hUtr.mem_trans hy hb)))))
    exact h1617 (h1516 (h1415 (h1314 (h1213 (h1112 (h1011 (h910
      (hEq ▸ op_mem_addOpSet (fun x y ↦ (prod x y) ∩ V8) ha8 hb8))))))))
  | 6 => exact h1617 (h1516 (h1415 (h1314 (h1213 (h1112 (h1011
      (op_mem_addOpSet (fun x _ ↦ zfDom x) (h89 ha8) (h89 hb8))))))))
  | 7 => exact h1617 (h1516 (h1415 (h1314 (h1213 (h1112
      (op_mem_addOpSet (fun x _ ↦ zfRan x) (h910 (h89 ha8)) (h910 (h89 hb8))))))))
  | 8 =>
    simp only [basisOp_def]
    have hEq : (zfSwap a) ∩ V11 = zfSwap a := by
      ext z; simp only [mem_inter, and_iff_left_iff_imp, mem_zfSwap_iff]
      rintro ⟨x, y, hxy, rfl⟩
      obtain ⟨hxU, hyU⟩ := mem_trans_of_pair_mem' hUtr (hUtr.mem_trans hxy ha)
      exact h1011 (h910 (h89 (h78 (h67 (h56 (h25 (hPairU y hyU x hxU)))))))
    exact h1617 (h1516 (h1415 (h1314 (h1213
      (hEq ▸ op_mem_addOpSet (fun x _ ↦ (zfSwap x) ∩ V11) ha11 ha11)))))
  | 9 =>
    simp only [basisOp_def]
    have hEq : (zfFstRel a) ∩ V12 = zfFstRel a := by
      ext z; simp only [mem_inter, and_iff_left_iff_imp, mem_zfFstRel_iff]
      rintro ⟨x, y, hxy, rfl⟩
      have hpU := hUtr.mem_trans hxy ha
      have hxU := (mem_trans_of_pair_mem' hUtr hpU).1
      exact h1112 (h1011 (h910 (h89 (h78 (h67 (h56 (hPairV3 _ (h23 (h12 (h01 hpU)))
        _ (h23 (h12 (h01 hxU))))))))))
    exact h1617 (h1516 (h1415 (h1314
      (hEq ▸ op_mem_addOpSet (fun x _ ↦ (zfFstRel x) ∩ V12) ha12 ha12))))
  | 10 =>
    simp only [basisOp_def]
    have hEq : (zfSndRel a) ∩ V13 = zfSndRel a := by
      ext z; simp only [mem_inter, and_iff_left_iff_imp, mem_zfSndRel_iff]
      rintro ⟨x, y, hxy, rfl⟩
      have hpU := hUtr.mem_trans hxy ha
      have hyU := (mem_trans_of_pair_mem' hUtr hpU).2
      exact h1213 (h1112 (h1011 (h910 (h89 (h78 (h67 (h56 (hPairV3 _ (h23 (h12 (h01 hpU)))
        _ (h23 (h12 (h01 hyU)))))))))))
    exact h1617 (h1516 (h1415
      (hEq ▸ op_mem_addOpSet (fun x _ ↦ (zfSndRel x) ∩ V13) ha13 ha13)))
  | 11 =>
    simp only [basisOp_def]
    have hEq : (zfRelComp a b) ∩ V14 = zfRelComp a b := by
      ext w; simp only [mem_inter, and_iff_left_iff_imp, mem_zfRelComp_iff]
      rintro ⟨x, y, z, h1, h2, rfl⟩
      have hxU := (mem_trans_of_pair_mem' hUtr (hUtr.mem_trans h1 ha)).1
      have hzU := (mem_trans_of_pair_mem' hUtr (hUtr.mem_trans h2 hb)).2
      exact h1314 (h1213 (h1112 (h1011 (h910 (h89 (h78 (h67 (h56 (h25 (hPairU x hxU z hzU))))))))))
    exact h1617 (h1516
      (hEq ▸ op_mem_addOpSet (fun x y ↦ (zfRelComp x y) ∩ V14) ha14 hb14))
  | 12 =>
    simp only [basisOp_def]
    have hEq : (zfFlat a) ∩ V15 = zfFlat a := by
      ext z; simp only [mem_inter, and_iff_left_iff_imp, mem_zfFlat_iff]
      rintro ⟨x, y, w, h1, h2, rfl⟩
      obtain ⟨hxU, hyU⟩ := mem_trans_of_pair_mem' hUtr (hUtr.mem_trans h1 ha)
      have hwU := hUtr.mem_trans h2 hyU
      exact h1415 (h1314 (h1213 (h1112 (h1011 (h910 (h89 (h78 (h67 (h56
        (h25 (hPairU x hxU w hwU)))))))))))
    exact h1617 (hEq ▸ op_mem_addOpSet (fun x _ ↦ (zfFlat x) ∩ V15) ha15 ha15)
  | 13 => exact h517 (h45 (h34 (hImg3 a (h12 (h01 ha)) b (h12 (h01 hb)))))
  | 14 => exact h517 (h45 (hUp4 b (h23 (h12 (h01 hb))) (zfImg a b)
      (hImg3 a (h12 (h01 ha)) b (h12 (h01 hb)))))
  | 15 => exact h517 (hPairV3 b (h23 (h12 (h01 hb))) (zfImg a b)
      (hImg3 a (h12 (h01 ha)) b (h12 (h01 hb))))
  | 16 =>
    simp only [basisOp_def]
    have hEq : (zfFiberGraph a b) ∩ V16 = zfFiberGraph a b := by
      ext z; simp only [mem_inter, and_iff_left_iff_imp, mem_zfFiberGraph_iff]
      rintro ⟨x, hx, rfl⟩
      have hxU := hUtr.mem_trans hx ha
      exact h1516 (h1415 (h1314 (h1213 (h1112 (h1011 (h910 (h89 (h78 (h67 (h56
        (hPairV3 x (h23 (h12 (h01 hxU))) (zfImg b x)
          (hImg3 b (h12 (h01 hb)) x (h12 (h01 hxU))))))))))))))
    exact hEq ▸ op_mem_addOpSet (fun x y ↦ (zfFiberGraph x y) ∩ V16) ha16 hb16
  | _ + 17 => omega

/-- Every element `x ∈ jensen (β' + 1)` belongs to a transitive set `W` admitting a
`TowerRep β' W`. -/
theorem exists_towerRep_of_mem_jensen_succ {β' : Ordinal.{u}} (hβ' : 0 < β')
    {x : ZFSet.{u}} (hx : x ∈ jensen (β' + 1)) :
    ∃ W : ZFSet.{u}, x ∈ W ∧ Nonempty (TowerRep β' W) := by
  have hJtr := isTransitive_jensen β'
  have hrcβ := isRudClosedSet_jensen_of_pos hβ'
  -- Step 0: `W 0 = insert (jensen β') (jensen β')`
  have hW0Eq : addOpSet (jensen β') (fun _ _ ↦ jensen β') =
      insert (jensen β') (jensen β') := by
    ext z
    simp only [mem_addOpSet_iff, mem_insert_iff]
    exact ⟨fun h ↦ h.elim Or.inr (fun ⟨_, _, _, _, hEq⟩ ↦ Or.inl hEq),
      fun h ↦ h.elim
        (fun hEq ↦ Or.inr ⟨∅, hrcβ.empty_mem, ∅, hrcβ.empty_mem, hEq⟩) Or.inl⟩
  have hRep0 : Nonempty (TowerRep β' (insert (jensen β') (jensen β'))) := by
    rw [← hW0Eq]
    refine exists_towerRep_of_op hβ' hJtr (towerRepBase hβ') (fun _ _ ↦ jensen β')
      (fun _ _ _ _ ↦ subset_rfl) ?_
    exact (IsRepD1.true hβ' (towerRepBase hβ') 3).congr fun vs hvs ↦
      ⟨fun _ ↦ hvs 0, fun _ ↦ trivial⟩
  have hW0tr : (insert (jensen β') (jensen β')).IsTransitive := by
    rw [← hW0Eq]
    exact isTransitive_addOpSet hJtr fun _ _ _ _ ↦ subset_rfl
  -- Inductively build the chain `chain : ℕ → StepType`
  let StepType := { W : ZFSet.{u} // W.IsTransitive ∧ Nonempty (TowerRep β' W) }
  let stepFn : StepType → StepType := fun S ↦
    let hEx := exists_towerRep_rudStep hβ' S.property.1 (Classical.choice S.property.2)
    ⟨Classical.choose hEx, (Classical.choose_spec hEx).1, (Classical.choose_spec hEx).2.2.2⟩
  let chain : ℕ → StepType := fun n ↦
    Nat.rec ⟨insert (jensen β') (jensen β'), hW0tr, hRep0⟩ (fun _ prev ↦ stepFn prev) n
  have hStepSub : ∀ n, (chain n).val ⊆ (chain (n + 1)).val := fun n ↦
    (Classical.choose_spec (exists_towerRep_rudStep hβ' (chain n).property.1
      (Classical.choice (chain n).property.2))).2.1
  have hStepOp : ∀ n (i : Fin 17) (a b : ZFSet.{u}),
      a ∈ (chain n).val → b ∈ (chain n).val → basisOp i a b ∈ (chain (n + 1)).val := fun n ↦
    (Classical.choose_spec (exists_towerRep_rudStep hβ' (chain n).property.1
      (Classical.choice (chain n).property.2))).2.2.1
  have hMono : ∀ {m n : ℕ}, m ≤ n → (chain m).val ⊆ (chain n).val := by
    intro m n hmn
    induction hmn with
    | refl => exact subset_rfl
    | step _ ih => exact fun z hz ↦ hStepSub _ (ih hz)
  let M : ZFSet.{u} := ⋃ n : ℕ, (chain n).val
  have hMtr : M.IsTransitive := by
    intro z hz y hy
    obtain ⟨n, hzn⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨n, (chain n).property.1.mem_trans hy hzn⟩
  have hMsub0 : insert (jensen β') (jensen β') ⊆ M :=
    fun z hz ↦ mem_iUnion.mpr ⟨0, hz⟩
  have hMempty : (∅ : ZFSet.{u}) ∈ M :=
    hMsub0 (mem_insert_of_mem _ hrcβ.empty_mem)
  have hMop : ∀ (i : Fin 17) (a b : ZFSet.{u}), a ∈ M → b ∈ M → basisOp i a b ∈ M := by
    intro i a b ha hb
    obtain ⟨n₁, han⟩ := mem_iUnion.mp ha
    obtain ⟨n₂, hbn⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨max n₁ n₂ + 1,
      hStepOp (max n₁ n₂) i a b (hMono (le_max_left _ _) han) (hMono (le_max_right _ _) hbn)⟩
  have hMrc : M.IsRudClosedSet := isRudClosedSet_of_closed_basisOp hMtr hMempty hMop
  have hJsuccSub : jensen (β' + 1) ⊆ M := by
    rw [jensen_add_one]
    exact rudClosure_subset hMrc hMsub0
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (hJsuccSub hx)
  exact ⟨(chain n).val, hxn, (chain n).property.2⟩

/-- **Tower Comprehension for $J_{\beta'+1}$**: for every `0 < β'` and `x ∈ jensen (β' + 1)`,
membership `y ∈ x` is an `IsTowerD1` predicate at some finite level `k` of `reductTower β'`. -/
theorem exists_isTowerD1_mem_of_mem_jensen_succ {β' : Ordinal.{u}} (hβ' : 0 < β')
    {x : ZFSet.{u}} (hx : x ∈ jensen (β' + 1)) :
    ∃ k : ℕ, IsTowerD1 β' k 1 (fun xs ↦ xs 0 ∈ x) := by
  obtain ⟨W, hxW, ⟨rep⟩⟩ := exists_towerRep_of_mem_jensen_succ hβ' hx
  obtain ⟨ex, hex⟩ := rep.surj x hxW
  let k := rep.level
  let ρk := (reductTower β' k).1
  have hexJ : ex ∈ jensen ρk := rep.dom_sub _ _ hex
  have hS1 : IsTowerS1 β' k 1 (fun xs ↦
      ∃ ey ∈ jensen ρk, (xs 0 ∈ jensen ρk ∧ rep.dec ey (xs 0)) ∧
        (∃ v₁ v₂, rep.dec ey v₁ ∧ rep.dec ex v₂ ∧ v₁ ∈ v₂)) := by
    have hVal : IsTowerS1 β' k 2 (fun ws ↦ ws 0 ∈ jensen ρk ∧ rep.dec (ws 1) (ws 0)) :=
      rep.val_d1.1.relabel ![1, 0]
    have hMemEx : IsTowerS1 β' k 2
        (fun ws ↦ ∃ v₁ v₂, rep.dec (ws 1) v₁ ∧ rep.dec ex v₂ ∧ v₁ ∈ v₂) := by
      have hEqEx : IsTowerS1 β' k 3 (fun ws ↦ ws 2 = ex) :=
        (IsTowerD1.of_eq_const hβ' k 3 2 hexJ).1
      have hM : IsTowerS1 β' k 3 (fun ws ↦
          ∃ v₁ v₂, rep.dec (ws 1) v₁ ∧ rep.dec (ws 2) v₂ ∧ v₁ ∈ v₂) :=
        rep.mem_d1.1.relabel ![1, 2]
      refine ((hEqEx.and hβ' hM).ex hβ').congr fun ws _ ↦ ?_
      simp only [snoc_1, snoc_l2]
      constructor
      · rintro ⟨e, _, rfl, hMem⟩; exact hMem
      · intro hMem; exact ⟨ex, hexJ, rfl, hMem⟩
    exact (hVal.and hβ' hMemEx).ex hβ' |>.congr fun xs _ ↦
      exists_congr fun ey ↦ and_congr_right fun _ ↦ by
        simp only [snoc_0, snoc_l1]
  refine ⟨k + 1, (isTowerD1_succ_of_s1 hβ' hS1).congr fun xs hxs ↦ ?_⟩
  have hx0k : xs 0 ∈ jensen ρk :=
    jensen_subset_of_le (reductTower_le_succ hβ' k) (hxs 0)
  have hx0W : xs 0 ∈ W :=
    rep.jensen_sub (jensen_subset_of_le (reductTower_le hβ' (Nat.zero_le k)) hx0k)
  constructor
  · rintro ⟨ey, _, ⟨_, hDecY⟩, v₁, v₂, h1, h2, hM⟩
    rw [rep.unique _ _ _ hDecY h1, rep.unique _ _ _ hex h2]
    exact hM
  · intro hIn
    obtain ⟨ey, hey⟩ := rep.surj (xs 0) hx0W
    exact ⟨ey, rep.dom_sub _ _ hey, ⟨hx0k, hey⟩, xs 0, x, hey, hex, hIn⟩

/-- **Master-Code Comprehension for $J_{\beta'+1}$**: for every `0 < β'` and
`x ∈ jensen (β' + 1)`, there exist `k : ℕ` and parameters
`c, a ∈ jensen (reductTower β' (k + 1)).1` coding membership `y ∈ x` inside the master-code
predicate `(reductTower β' (k + 1)).2`. -/
theorem exists_masterCode_mem_of_mem_jensen_succ {β' : Ordinal.{u}} (hβ' : 0 < β')
    {x : ZFSet.{u}} (hx : x ∈ jensen (β' + 1)) :
    ∃ (k : ℕ) (c a : ZFSet.{u}),
      c ∈ jensen (reductTower β' (k + 1)).1 ∧ a ∈ jensen (reductTower β' (k + 1)).1 ∧
      ∀ y ∈ jensen (reductTower β' (k + 1)).1,
        y ∈ x ↔ pair c (pair a (pair y ∅)) ∈ (reductTower β' (k + 1)).2 := by
  obtain ⟨k, hk⟩ := exists_isTowerD1_mem_of_mem_jensen_succ hβ' hx
  obtain ⟨c, a, hc, ha, hMC⟩ := exists_masterCode_of_isTowerS1 hβ' hk.1
  refine ⟨k, c, a, hc, ha, fun y hy ↦ ?_⟩
  have h1 := hMC ![y] (fun i ↦ by match i with | 0 => exact hy)
  simpa [vecToTuple_succ, vecToTuple_zero] using h1

end ZFSet
