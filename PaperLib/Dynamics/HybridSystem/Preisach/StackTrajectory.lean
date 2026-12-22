module

public import PaperLib.Dynamics.HybridSystem.Preisach.Word
public import PaperLib.Dynamics.HybridSystem.Preisach.ExtremumStack

/-!
# Extremum Stack Evaluation, Online Trajectories, and Order-Embedding Naturality

Evaluation of the alternating extremum stack on nonempty words and finite-horizon trajectories,
together with naturality under order embeddings and discrete-to-real grid projections:

1. **Word evaluation (`Dynamics.extremumStackWithOps`, `Dynamics.extremumStack`)**:
   terminal stack $\Pi(w)$ and total operation count on `NonemptyWord α`, with `singleton`, `snoc`,
   and `cons` recursion laws and `(extremumStack w).currentLevel = w.getLast`.
2. **Online stack process (`Dynamics.extremumStackTrajectory`)**:
   incremental trajectory $(\Pi_t)_{t=0}^n$ along $u : \mathrm{Fin}\,(n + 1) \to \alpha$,
   coinciding with `extremumStack ((NonemptyWord.ofFn u).prefix t)` at every time $t \le n$.
3. **Order-embedding naturality and real grid projection (`ExtremumStack.mapOrderEmbedding`,
   `ExtremumStack.toReal`)**: functorial pushforward along order embeddings
   $f : \alpha \hookrightarrow_o \beta$ and `(extremumStack w).toReal = extremumStack w.toRealWord`
   on discrete grids `PreisachGrid L` for every $L \in \mathbb{N}$.

## Main declarations

- `Dynamics.extremumStackWithOps`, `Dynamics.extremumStack`,
  `Dynamics.extremumStack_singleton`, `Dynamics.extremumStack_snoc`,
  `Dynamics.extremumStack_cons`, `Dynamics.currentLevel_extremumStack`: terminal extremum stack
  on nonempty words.
- `Dynamics.extremumStackTrajectory`, `Dynamics.extremumStackTrajectory_zero`,
  `Dynamics.extremumStackTrajectory_succ`, `Dynamics.currentLevel_extremumStackTrajectory`,
  `Dynamics.extremumStack_prefix_ofFn`, `Dynamics.extremumStackTrajectory_last`: online stack
  trajectory along finite sequences.
- `Dynamics.ExtremumStack.mapOrderEmbedding`, `Dynamics.mapOrderEmbedding_extremumStack`,
  `Dynamics.PreisachGrid.toOrderEmbeddingReal`, `Dynamics.ExtremumStack.toReal`,
  `Dynamics.ExtremumStack.toReal_eq_mapOrderEmbedding`,
  `Dynamics.ExtremumStack.toReal_extremumStack`,
  `Dynamics.ExtremumStack.mem_pairs_toReal_bounds`: order-embedding naturality and real grid
  projection.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-- Terminal extremum stack and total transition operation count on a nonempty word `w`. -/
def extremumStackWithOps {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    ExtremumStack α × ℕ :=
  (ExtremumStack.singleton (w.toList.head w.nonempty)).evalWithOps w.toList.tail

/-- Definitional expansion of `Dynamics.extremumStackWithOps`. -/
theorem extremumStackWithOps_def {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    extremumStackWithOps w =
      (ExtremumStack.singleton (w.toList.head w.nonempty)).evalWithOps w.toList.tail :=
  rfl

/-- Terminal alternating extremum stack $\Pi(w)$ of a nonempty input word `w`. -/
def extremumStack {α : Type*} [LinearOrder α] (w : NonemptyWord α) : ExtremumStack α :=
  (extremumStackWithOps w).1

/-- Definitional expansion of `Dynamics.extremumStack`. -/
theorem extremumStack_def {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    extremumStack w = (extremumStackWithOps w).1 :=
  rfl

/-- Terminal stack and operation count on `NonemptyWord.singleton x`. -/
@[simp, grind =]
theorem extremumStackWithOps_singleton {α : Type*} [LinearOrder α] (x : α) :
    extremumStackWithOps (NonemptyWord.singleton x) = (ExtremumStack.singleton x, 0) :=
  rfl

/-- Terminal stack on `NonemptyWord.singleton x` is `ExtremumStack.singleton x`. -/
@[simp, grind =]
theorem extremumStack_singleton {α : Type*} [LinearOrder α] (x : α) :
    extremumStack (NonemptyWord.singleton x) = ExtremumStack.singleton x :=
  rfl

/-- Terminal stack and operation count on `w.snoc x`. -/
@[simp, grind =]
theorem extremumStackWithOps_snoc {α : Type*} [LinearOrder α]
    (w : NonemptyWord α) (x : α) :
    extremumStackWithOps (w.snoc x) =
      ((extremumStack w).step x, (extremumStackWithOps w).2 + (extremumStack w).stepOps x) := by
  obtain ⟨l, hl⟩ := w
  rcases l with - | ⟨y, ys⟩
  · exact absurd rfl hl
  · simp [extremumStackWithOps, extremumStack, NonemptyWord.snoc_def, ExtremumStack.evalList_def]

/-- Terminal stack on `w.snoc x` advances `extremumStack w` by `x`. -/
@[simp, grind =]
theorem extremumStack_snoc {α : Type*} [LinearOrder α]
    (w : NonemptyWord α) (x : α) :
    extremumStack (w.snoc x) = (extremumStack w).step x := by
  simp [extremumStack]

/-- Terminal stack on `NonemptyWord.cons x w`. -/
@[simp, grind =]
theorem extremumStack_cons {α : Type*} [LinearOrder α] (x : α) (w : NonemptyWord α) :
    extremumStack (NonemptyWord.cons x w) = (ExtremumStack.singleton x).evalList w.toList :=
  rfl

/-- Top minimum invariant on nonempty words: `(extremumStack w).currentLevel = w.getLast`. -/
@[simp, grind =]
theorem currentLevel_extremumStack {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (extremumStack w).currentLevel = w.getLast := by
  induction w using NonemptyWord.snocInduction with
  | singleton x => simp
  | snoc w x _ => simp

/-- Online extremum stack trajectory $(\Pi_t)_{t=0}^n$ along `u : Fin (n + 1) → α`. -/
def extremumStackTrajectory {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) : Fin (n + 1) → ExtremumStack α :=
  Fin.induction (ExtremumStack.singleton (u 0)) (fun i acc ↦ acc.step (u i.succ))

/-- Definitional expansion of `Dynamics.extremumStackTrajectory`. -/
theorem extremumStackTrajectory_def {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) :
    extremumStackTrajectory u =
      Fin.induction (ExtremumStack.singleton (u 0)) (fun i acc ↦ acc.step (u i.succ)) :=
  rfl

/-- Initial stack $\Pi_0 = [(u_0, u_0)]$ at time `0`. -/
@[simp, grind =]
theorem extremumStackTrajectory_zero {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) :
    extremumStackTrajectory u 0 = ExtremumStack.singleton (u 0) :=
  Fin.induction_zero _ _

/-- Recursive step $\Pi_{t+1} = \delta(\Pi_t, u_{t+1})$ along a trajectory. -/
@[simp, grind =]
theorem extremumStackTrajectory_succ {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) (t : Fin n) :
    extremumStackTrajectory u t.succ = (extremumStackTrajectory u t.castSucc).step (u t.succ) :=
  Fin.induction_succ _ _ t

/-- Top minimum invariant along a trajectory: `(extremumStackTrajectory u t).currentLevel = u t`. -/
@[simp, grind =]
theorem currentLevel_extremumStackTrajectory {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) (t : Fin (n + 1)) :
    (extremumStackTrajectory u t).currentLevel = u t := by
  induction t using Fin.induction with
  | zero => simp
  | succ t _ => simp

/-- Prefix stack $\Pi((u_0, \dots, u_t))$ coincides with `extremumStackTrajectory u t`. -/
theorem extremumStack_prefix_ofFn {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) (t : Fin (n + 1)) :
    extremumStack ((NonemptyWord.ofFn u).«prefix» t.val) = extremumStackTrajectory u t := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    have ih' : extremumStack ((NonemptyWord.ofFn u).«prefix» t.val) =
        extremumStackTrajectory u t.castSucc := ih
    rw [NonemptyWord.prefix_ofFn_succ, extremumStack_snoc, ih', extremumStackTrajectory_succ]

/-- Terminal trajectory stack $\Pi_n$ coincides with `extremumStack (NonemptyWord.ofFn u)`. -/
theorem extremumStackTrajectory_last {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) :
    extremumStackTrajectory u (Fin.last n) = extremumStack (NonemptyWord.ofFn u) := by
  simpa using (extremumStack_prefix_ofFn u (Fin.last n)).symm

namespace ExtremumStack

/-- Pushforward of an alternating extremum stack along an order embedding `f : α ↪o β`. -/
def mapOrderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : ExtremumStack α) : ExtremumStack β where
  pairs := s.pairs.map (Prod.map f f)
  nonempty := by simp [s.nonempty]
  chain_fst := (List.isChain_map _).mpr (s.chain_fst.imp fun _ _ h ↦ f.strictMono h)
  chain_snd := (List.isChain_map _).mpr (s.chain_snd.imp fun _ _ h ↦ f.strictMono h)
  last_le := fun q hq ↦ by
    rw [List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact f.le_iff_le.mpr (s.last_le p hp)

/-- Definitional expansion of `ExtremumStack.mapOrderEmbedding`. -/
theorem mapOrderEmbedding_def {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : ExtremumStack α) :
    s.mapOrderEmbedding f =
      { pairs := s.pairs.map (Prod.map f f)
        nonempty := by simp [s.nonempty]
        chain_fst := (List.isChain_map _).mpr (s.chain_fst.imp fun _ _ h ↦ f.strictMono h)
        chain_snd := (List.isChain_map _).mpr (s.chain_snd.imp fun _ _ h ↦ f.strictMono h)
        last_le := fun q hq ↦ by
          rw [List.mem_map] at hq
          rcases hq with ⟨p, hp, rfl⟩
          exact f.le_iff_le.mpr (s.last_le p hp) } :=
  rfl

/-- Pair list of `s.mapOrderEmbedding f`. -/
@[simp, grind =]
theorem pairs_mapOrderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : ExtremumStack α) :
    (s.mapOrderEmbedding f).pairs = s.pairs.map (Prod.map f f) :=
  rfl

/-- Depth of `s.mapOrderEmbedding f` equals `s.length`. -/
@[simp, grind =]
theorem length_mapOrderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : ExtremumStack α) :
    (s.mapOrderEmbedding f).length = s.length := by
  simp [length_def]

/-- Top pair of `s.mapOrderEmbedding f`. -/
@[simp, grind =]
theorem topPair_mapOrderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : ExtremumStack α) :
    (s.mapOrderEmbedding f).topPair = (f s.topPair.1, f s.topPair.2) := by
  ext <;> simp [topPair_def, List.getLast_map]

/-- Top maximum of `s.mapOrderEmbedding f`. -/
@[simp, grind =]
theorem topMax_mapOrderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : ExtremumStack α) :
    (s.mapOrderEmbedding f).topMax = f s.topMax := by
  simp [topMax_def]

/-- Current level of `s.mapOrderEmbedding f`. -/
@[simp, grind =]
theorem currentLevel_mapOrderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : ExtremumStack α) :
    (s.mapOrderEmbedding f).currentLevel = f s.currentLevel := by
  simp [currentLevel_def]

/-- Mapping an order embedding over `singleton x` gives `singleton (f x)`. -/
@[simp, grind =]
theorem mapOrderEmbedding_singleton {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (x : α) :
    (singleton x).mapOrderEmbedding f = singleton (f x) :=
  rfl

/-- Order-embedding naturality of single-step transition `ExtremumStack.step`. -/
theorem mapOrderEmbedding_step {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : ExtremumStack α) (x : α) :
    (s.step x).mapOrderEmbedding f = (s.mapOrderEmbedding f).step (f x) := by
  ext1
  rcases lt_trichotomy x s.currentLevel with hlt | rfl | hgt
  · have hlt' : f x < (s.mapOrderEmbedding f).currentLevel := by
      simpa using f.strictMono hlt
    obtain ⟨hrest, hpairs, _⟩ := stepWithOps_of_lt hlt
    obtain ⟨hrest', hpairs', _⟩ := stepWithOps_of_lt hlt'
    have hpred : (fun q : β × β ↦ decide (q.2 < f x)) ∘ Prod.map f f =
        fun p : α × α ↦ decide (p.2 < x) := by
      ext p
      simp [f.lt_iff_lt]
    have htake :
        (s.pairs.map (Prod.map f f)).takeWhile (fun q ↦ decide (q.2 < f x)) =
          (s.pairs.takeWhile (fun p ↦ decide (p.2 < x))).map (Prod.map f f) := by
      rw [List.takeWhile_map, hpred]
    have hdrop :
        (s.pairs.map (Prod.map f f)).dropWhile (fun q ↦ decide (q.2 < f x)) =
          (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).map (Prod.map f f) := by
      rw [List.dropWhile_map, hpred]
    have hhead :
        ((s.pairs.map (Prod.map f f)).dropWhile (fun q ↦ decide (q.2 < f x))).head hrest' =
          Prod.map f f ((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest) := by
      simp only [hdrop]
      exact List.head_map _
    simp [hpairs, hpairs', htake, hhead]
  · rw [step_currentLevel, ← currentLevel_mapOrderEmbedding, step_currentLevel]
  · have hgt' : (s.mapOrderEmbedding f).currentLevel < f x := by
      simpa using f.strictMono hgt
    obtain ⟨hpairs, _⟩ := stepWithOps_of_gt hgt
    obtain ⟨hpairs', _⟩ := stepWithOps_of_gt hgt'
    have hpred : (fun q : β × β ↦ decide (f x < q.1)) ∘ Prod.map f f =
        fun p : α × α ↦ decide (x < p.1) := by
      ext p
      simp [f.lt_iff_lt]
    have htake :
        (s.pairs.map (Prod.map f f)).takeWhile (fun q ↦ decide (f x < q.1)) =
          (s.pairs.takeWhile (fun p ↦ decide (x < p.1))).map (Prod.map f f) := by
      rw [List.takeWhile_map, hpred]
    simp [hpairs, hpairs', htake]

end ExtremumStack

/-- Order-embedding naturality of `extremumStack` on nonempty words. -/
theorem mapOrderEmbedding_extremumStack {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (w : NonemptyWord α) :
    (extremumStack w).mapOrderEmbedding f = extremumStack (w.map f) := by
  induction w using NonemptyWord.snocInduction with
  | singleton x => rfl
  | snoc w x ih =>
    rw [NonemptyWord.map_snoc, extremumStack_snoc, extremumStack_snoc,
      ExtremumStack.mapOrderEmbedding_step, ih]

/-- Order embedding of `PreisachGrid L` into `ℝ` for positive resolution `0 < L`. -/
noncomputable def PreisachGrid.toOrderEmbeddingReal {L : ℕ} (hL : 0 < L) :
    PreisachGrid L ↪o ℝ where
  toFun := PreisachGrid.toReal
  inj' := PreisachGrid.toReal_inj hL
  map_rel_iff' := PreisachGrid.toReal_le_toReal_iff hL

/-- Definitional expansion of `PreisachGrid.toOrderEmbeddingReal`. -/
theorem PreisachGrid.toOrderEmbeddingReal_def {L : ℕ} (hL : 0 < L) :
    PreisachGrid.toOrderEmbeddingReal hL =
      { toFun := PreisachGrid.toReal
        inj' := PreisachGrid.toReal_inj hL
        map_rel_iff' := PreisachGrid.toReal_le_toReal_iff hL } :=
  rfl

/-- Coercion of `PreisachGrid.toOrderEmbeddingReal hL` agrees with `PreisachGrid.toReal`. -/
@[simp, grind =]
theorem PreisachGrid.coe_toOrderEmbeddingReal {L : ℕ} (hL : 0 < L) :
    (PreisachGrid.toOrderEmbeddingReal hL : PreisachGrid L → ℝ) = PreisachGrid.toReal :=
  rfl

/-- Strict monotonicity of `PreisachGrid.toReal` for all `L : ℕ` (vacuously for `L = 0`). -/
theorem PreisachGrid.toReal_lt_of_lt_all {L : ℕ} {x y : PreisachGrid L} (h : x < y) :
    x.toReal < y.toReal := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hx : x.index ≤ 0 := x.le_limit
    have hy : y.index ≤ 0 := y.le_limit
    have hlt : x.index < y.index := h
    omega
  · exact (PreisachGrid.toReal_lt_toReal_iff hL).mpr h

/-- Monotonicity of `PreisachGrid.toReal` for all `L : ℕ`. -/
theorem PreisachGrid.toReal_le_of_le_all {L : ℕ} {x y : PreisachGrid L} (h : x ≤ y) :
    x.toReal ≤ y.toReal := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [PreisachGrid.toReal_def]
  · exact (PreisachGrid.toReal_le_toReal_iff hL).mpr h

/-- Real-valued extremum stack associated with `s : ExtremumStack (PreisachGrid L)` for any
`L : ℕ`. -/
noncomputable def ExtremumStack.toReal {L : ℕ} (s : ExtremumStack (PreisachGrid L)) :
    ExtremumStack ℝ where
  pairs := s.pairs.map (Prod.map PreisachGrid.toReal PreisachGrid.toReal)
  nonempty := by simp [s.nonempty]
  chain_fst := (List.isChain_map _).mpr
    (s.chain_fst.imp fun _ _ h ↦ PreisachGrid.toReal_lt_of_lt_all h)
  chain_snd := (List.isChain_map _).mpr
    (s.chain_snd.imp fun _ _ h ↦ PreisachGrid.toReal_lt_of_lt_all h)
  last_le := fun q hq ↦ by
    rw [List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact PreisachGrid.toReal_le_of_le_all (s.last_le p hp)

/-- Definitional expansion of `ExtremumStack.toReal`. -/
theorem ExtremumStack.toReal_def {L : ℕ} (s : ExtremumStack (PreisachGrid L)) :
    s.toReal.pairs = s.pairs.map (Prod.map PreisachGrid.toReal PreisachGrid.toReal) :=
  rfl

/-- Underlying pair list of `s.toReal`. -/
@[simp, grind =]
theorem ExtremumStack.pairs_toReal {L : ℕ} (s : ExtremumStack (PreisachGrid L)) :
    s.toReal.pairs = s.pairs.map (Prod.map PreisachGrid.toReal PreisachGrid.toReal) :=
  rfl

/-- For `0 < L`, `s.toReal` coincides with
`s.mapOrderEmbedding (PreisachGrid.toOrderEmbeddingReal hL)`. -/
theorem ExtremumStack.toReal_eq_mapOrderEmbedding {L : ℕ} (hL : 0 < L)
    (s : ExtremumStack (PreisachGrid L)) :
    s.toReal = s.mapOrderEmbedding (PreisachGrid.toOrderEmbeddingReal hL) :=
  rfl

/-- Real embedding commutes with `extremumStack` for every grid resolution `L : ℕ`. -/
theorem ExtremumStack.toReal_extremumStack {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    (extremumStack w).toReal = extremumStack w.toRealWord := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · induction w using NonemptyWord.snocInduction with
    | singleton x => rfl
    | snoc w x ih =>
      have hx0 : x.index = 0 := Nat.eq_zero_of_le_zero x.le_limit
      have hcur : (extremumStack w).currentLevel = x :=
        PreisachGrid.ext ((Nat.eq_zero_of_le_zero (extremumStack w).currentLevel.le_limit).trans
          hx0.symm)
      have hw : (extremumStack w).toReal.currentLevel = 0 := by
        rw [ih, currentLevel_extremumStack]
        simp [PreisachGrid.toReal_def]
      rw [extremumStack_snoc, step_of_eq hcur.symm, NonemptyWord.toRealWord_def,
        NonemptyWord.map_snoc, extremumStack_snoc, ← NonemptyWord.toRealWord_def, ← ih]
      have hxreal : x.toReal = 0 := by simp [PreisachGrid.toReal_def]
      rw [hxreal, step_of_eq hw.symm]
  · simpa [toReal_eq_mapOrderEmbedding hL, NonemptyWord.toRealWord_def] using
      mapOrderEmbedding_extremumStack (PreisachGrid.toOrderEmbeddingReal hL) w

/-- Every pair in `s.toReal.pairs` has both coordinates in `[0, 1]`. -/
theorem ExtremumStack.mem_pairs_toReal_bounds {L : ℕ}
    (s : ExtremumStack (PreisachGrid L)) {p : ℝ × ℝ} (hp : p ∈ s.toReal.pairs) :
    0 ≤ p.2 ∧ p.1 ≤ 1 := by
  rw [pairs_toReal, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  exact ⟨PreisachGrid.zero_le_toReal q.2, PreisachGrid.toReal_le_one q.1⟩

end Dynamics

end
