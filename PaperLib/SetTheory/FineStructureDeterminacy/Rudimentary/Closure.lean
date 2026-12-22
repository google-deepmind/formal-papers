module

public import PaperLib.SetTheory.FineStructureDeterminacy.Rudimentary.Basic
public import PaperLib.SetTheory.InnerModel.DefinablePowerset

/-!
# Bounded ($\Delta_0$) Separation and Rudimentary Closure

Ronald Jensen's bounded ($\Delta_0$) separation theorem and the rudimentary closure operator
$\mathrm{rud}(u)$ over `ZFSet.{u}`:
1. **Jensen's bounded ($\Delta_0$) separation theorem**: rudimentarity of `delta0Indicator` and
   bounded separation for every `BoundedFormula.IsDelta0` formula of `FirstOrder.Language.set`,
   plus $\Delta_0$-separation closure for `IsRudClosedSet`.
2. **Rudimentary closure `ZFSet.rudClosure` and stage/cardinal/rank bounds**: Galois-closure laws,
   transitivity preservation for `rudClosure u` and `rudClosure (insert u u)`, definable powerset
   inclusion `u.definablePowerset ⊆ rudClosure (insert u u)`, cardinal bound
   `(rudClosure u).card ≤ max ℵ₀ u.card`, foundation-rank bound
   `(rudClosure u).rank ≤ u.rank + Ordinal.omega0`, and evaluation
   `rudClosure ∅ = vonNeumann Ordinal.omega0 = constructible Ordinal.omega0`.

## Main declarations

* `ZFSet.delta0Indicator`, `ZFSet.delta0Indicator_def`, `ZFSet.delta0Indicator_of_realize`,
  `ZFSet.delta0Indicator_of_not_realize`, `ZFSet.delta0Indicator_eq_singleton_empty_iff`,
  `ZFSet.isRudimentary_delta0Indicator`, `ZFSet.isRudimentary_sep_of_isDelta0`,
  `ZFSet.IsRudClosedSet.sep_mem_of_isDelta0`.
* `ZFSet.rudClosure`, `ZFSet.rudClosure_def`, `ZFSet.mem_rudClosure_iff_exists_rudCode`,
  `ZFSet.mem_rudClosure_iff`, `ZFSet.subset_rudClosure`, `ZFSet.empty_mem_rudClosure`,
  `ZFSet.isRudClosedSet_rudClosure`, `ZFSet.rudClosure_subset`, `ZFSet.rudClosure_mono`,
  `ZFSet.rudClosure_idem`, `ZFSet.rudClosure_eq_self_iff`,
  `ZFSet.IsTransitive.isTransitive_rudClosure`,
  `ZFSet.IsTransitive.isTransitive_rudClosure_insert`,
  `ZFSet.definablePowerset_subset_rudClosure_insert`, `ZFSet.card_rudClosure_le`,
  `ZFSet.rank_rudClosure_le`, `ZFSet.isRudClosedSet_vonNeumann_omega0`,
  `ZFSet.rudClosure_empty`, `ZFSet.rudClosure_empty_eq_constructible_omega0`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Jensen's Bounded ($\Delta_0$) Separation Theorem -/

/-- The $\{0, 1\}$-valued ambient characteristic function $\chi_\varphi$ of
`φ : Language.set.BoundedFormula Empty n`. -/
noncomputable def delta0Indicator {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    (xs : Fin n → ZFSet.{u}) : ZFSet.{u} := by
  classical exact if φ.Realize Empty.elim xs then ({∅} : ZFSet.{u}) else ∅

/-- Conditional `{∅}`/`∅` characterization of `ZFSet.delta0Indicator`. -/
theorem delta0Indicator_def {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    (xs : Fin n → ZFSet.{u}) [Decidable (φ.Realize Empty.elim xs)] :
    delta0Indicator φ xs = if φ.Realize Empty.elim xs then ({∅} : ZFSet.{u}) else ∅ := by
  classical dsimp only [delta0Indicator]; congr

@[simp, grind =] theorem delta0Indicator_of_realize {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {xs : Fin n → ZFSet.{u}}
    (h : φ.Realize Empty.elim xs) : delta0Indicator φ xs = {∅} := by
  classical simp [delta0Indicator, h]

@[simp, grind =] theorem delta0Indicator_of_not_realize {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {xs : Fin n → ZFSet.{u}}
    (h : ¬ φ.Realize Empty.elim xs) : delta0Indicator φ xs = ∅ := by
  classical simp [delta0Indicator, h]

@[simp] theorem delta0Indicator_eq_singleton_empty_iff {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {xs : Fin n → ZFSet.{u}} :
    delta0Indicator φ xs = {∅} ↔ φ.Realize Empty.elim xs := by
  by_cases h : φ.Realize Empty.elim xs
  · simp [h]
  · simp only [delta0Indicator_of_not_realize h, h, iff_false]
    exact fun heq ↦ not_nonempty_empty (heq ▸ singleton_nonempty ∅)

private lemma term_eq_var_fin {n : ℕ} (t : Language.set.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n, t = Term.var (Sum.inr i) := by
  cases t with
  | var x => rcases x with e | i; · exact e.elim
             exact ⟨i, rfl⟩
  | func f _ => exact isEmptyElim f

private def snocPerm (n : ℕ) : Fin (n + 1) → Fin (n + 1) := Fin.lastCases 0 Fin.succ

private lemma fin_snoc_eq_cons_comp {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) :
    Fin.snoc xs a = Fin.cons a xs ∘ snocPerm n :=
  funext (Fin.lastCases (by simp [snocPerm]) fun _ ↦ by simp [snocPerm])

/-- **Jensen's Bounded Separation Theorem (Part 1: $\Delta_0$ Indicators)**: for every $\Delta_0$
formula `φ`, its $\{0, 1\}$-valued characteristic indicator `delta0Indicator φ` is rudimentary. -/
theorem isRudimentary_delta0Indicator {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : φ.IsDelta0) : IsRudimentary (delta0Indicator φ : (Fin n → ZFSet.{u}) → ZFSet.{u}) := by
  induction hφ with
  | falsum =>
    exact IsRudimentary.constEmpty.congr fun xs ↦
      (delta0Indicator_of_not_realize (φ := .falsum) (xs := xs) False.elim).symm
  | equal t₁ t₂ =>
    obtain ⟨i₁, rfl⟩ := term_eq_var_fin t₁; obtain ⟨i₂, rfl⟩ := term_eq_var_fin t₂
    refine (isRudimentary_rudEqInd.reindex ![i₁, i₂]).congr fun xs ↦ ?_
    classical simp [rudEqInd_eq_ite, delta0Indicator_def]
  | mem t₁ t₂ =>
    obtain ⟨i₁, rfl⟩ := term_eq_var_fin t₁; obtain ⟨i₂, rfl⟩ := term_eq_var_fin t₂
    refine (isRudimentary_rudMemInd.reindex ![i₁, i₂]).congr fun xs ↦ ?_
    classical simp [rudMemInd_eq_ite, delta0Indicator_def]
  | @imp k φ₁ φ₂ _ _ ih₁ ih₂ =>
    refine ((IsRudimentary.constOne.sdiff ih₁).union ih₂).congr fun xs ↦ ?_
    by_cases h₁ : φ₁.Realize Empty.elim xs <;> by_cases h₂ : φ₂.Realize Empty.elim xs
    · rw [delta0Indicator_of_realize h₁, delta0Indicator_of_realize h₂,
        delta0Indicator_of_realize (BoundedFormula.realize_imp.mpr fun _ ↦ h₂)]; ext; simp
    · rw [delta0Indicator_of_realize h₁, delta0Indicator_of_not_realize h₂,
        delta0Indicator_of_not_realize
          (by rw [BoundedFormula.realize_imp]; exact fun h ↦ h₂ (h h₁))]
      ext; simp
    · rw [delta0Indicator_of_not_realize h₁, delta0Indicator_of_realize h₂,
        delta0Indicator_of_realize (BoundedFormula.realize_imp.mpr fun _ ↦ h₂)]; ext; simp
    · rw [delta0Indicator_of_not_realize h₁, delta0Indicator_of_not_realize h₂,
        delta0Indicator_of_realize (BoundedFormula.realize_imp.mpr fun h ↦ (h₁ h).elim)]; ext; simp
  | @bdAll k b ψ _ ih =>
    obtain ⟨ib, rfl⟩ := term_eq_var_fin b
    have hNegCons : IsRudimentary (fun ws : Fin (k + 1) → ZFSet.{u} ↦
        ({∅} : ZFSet.{u}) \ delta0Indicator ψ (Fin.snoc (ws ∘ Fin.succ) (ws 0))) := by
      refine (IsRudimentary.constOne.sdiff (ih.reindex (snocPerm k))).congr fun ws ↦ ?_
      rw [fin_snoc_eq_cons_comp, show Fin.cons (ws 0) (ws ∘ Fin.succ) = ws from
        funext (Fin.cases rfl fun _ ↦ rfl)]
    refine (isRudimentary_rudEmptyInd.comp fun _ ↦
        hNegCons.biUnion.reindex (Fin.cons ib id)).congr fun xs ↦ ?_
    change rudEmptyInd (⋃ a : xs ib, (({∅} : ZFSet.{u}) \ delta0Indicator ψ (Fin.snoc xs a.val))) =
      delta0Indicator (BoundedFormula.bdAll (Term.var (Sum.inr ib)) ψ) xs
    by_cases hall : (BoundedFormula.bdAll (Term.var (Sum.inr ib)) ψ).Realize Empty.elim xs
    · rw [delta0Indicator_of_realize hall]
      have hall' : ∀ a : ZFSet.{u}, a ∈ xs ib → ψ.Realize Empty.elim (Fin.snoc xs a) := by
        simpa [ZFSet.relMap_memSymb] using hall
      have hemp : (⋃ a : xs ib, (({∅} : ZFSet.{u}) \ delta0Indicator ψ (Fin.snoc xs a.val))) =
          ∅ := by
        ext u; simp only [mem_iUnion, notMem_empty, iff_false, not_exists]; intro a hu
        rw [delta0Indicator_of_realize (hall' a.val a.property)] at hu
        exact (mem_sdiff.mp hu).2 (mem_sdiff.mp hu).1
      rw [hemp, rudEmptyInd_empty]
    · rw [delta0Indicator_of_not_realize hall]
      obtain ⟨a₀, ha₀, hna₀⟩ :
          ∃ a : ZFSet.{u}, a ∈ xs ib ∧ ¬ ψ.Realize Empty.elim (Fin.snoc xs a) := by
        simpa [ZFSet.relMap_memSymb, not_forall] using hall
      refine rudEmptyInd_of_nonempty ⟨∅, mem_iUnion.mpr ⟨⟨a₀, ha₀⟩, ?_⟩⟩
      rw [delta0Indicator_of_not_realize hna₀]; simp
  | @bdEx k b ψ _ ih =>
    obtain ⟨ib, rfl⟩ := term_eq_var_fin b
    have hCons : IsRudimentary (fun ws : Fin (k + 1) → ZFSet.{u} ↦
        delta0Indicator ψ (Fin.snoc (ws ∘ Fin.succ) (ws 0))) := by
      refine (ih.reindex (snocPerm k)).congr fun ws ↦ ?_
      rw [fin_snoc_eq_cons_comp, show Fin.cons (ws 0) (ws ∘ Fin.succ) = ws from
        funext (Fin.cases rfl fun _ ↦ rfl)]
    refine (isRudimentary_rudNonemptyInd.comp fun _ ↦
        hCons.biUnion.reindex (Fin.cons ib id)).congr fun xs ↦ ?_
    change rudNonemptyInd (⋃ a : xs ib, delta0Indicator ψ (Fin.snoc xs a.val)) =
      delta0Indicator (BoundedFormula.bdEx (Term.var (Sum.inr ib)) ψ) xs
    by_cases hex : (BoundedFormula.bdEx (Term.var (Sum.inr ib)) ψ).Realize Empty.elim xs
    · rw [delta0Indicator_of_realize hex]
      obtain ⟨a₀, ha₀, hψ₀⟩ :
          ∃ a : ZFSet.{u}, a ∈ xs ib ∧ ψ.Realize Empty.elim (Fin.snoc xs a) := by
        simpa [ZFSet.relMap_memSymb] using hex
      refine rudNonemptyInd_of_nonempty ⟨∅, mem_iUnion.mpr ⟨⟨a₀, ha₀⟩, ?_⟩⟩
      rw [delta0Indicator_of_realize hψ₀]; simp
    · rw [delta0Indicator_of_not_realize hex]
      have hall : ∀ a : ZFSet.{u}, a ∈ xs ib → ¬ ψ.Realize Empty.elim (Fin.snoc xs a) := by
        simpa [ZFSet.relMap_memSymb] using hex
      have hemp : (⋃ a : xs ib, delta0Indicator ψ (Fin.snoc xs a.val)) = ∅ := by
        ext u; simp only [mem_iUnion, notMem_empty, iff_false, not_exists]; intro a hu
        rw [delta0Indicator_of_not_realize (hall a.val a.property)] at hu; exact notMem_empty _ hu
      rw [hemp, rudNonemptyInd_empty]

/-- **Jensen's Bounded Separation Theorem (Part 2: $\Delta_0$ Separation Operator)**: for every
$\Delta_0$ formula `ψ`, the bounded separation operator
`xs ↦ (xs 0).sep (fun z ↦ ψ.Realize Empty.elim (Fin.cons z (xs ∘ Fin.succ)))` is rudimentary. -/
theorem isRudimentary_sep_of_isDelta0 {m : ℕ} {ψ : Language.set.BoundedFormula Empty (m + 1)}
    (hψ : ψ.IsDelta0) :
    IsRudimentary (fun xs : Fin (m + 1) → ZFSet.{u} ↦
      (xs 0).sep fun z ↦ ψ.Realize Empty.elim (Fin.cons z (xs ∘ Fin.succ))) := by
  have hGuard : IsRudimentary (fun ws : Fin (m + 1) → ZFSet.{u} ↦
      rudGuard (delta0Indicator ψ ws) (ws 0)) :=
    (isRudimentary_rudGuard.comp (Hs := ![delta0Indicator ψ, fun ws ↦ ws 0])
      (Fin.forall_fin_two.mpr ⟨isRudimentary_delta0Indicator hψ, IsRudimentary.proj 0⟩)).congr
      fun _ ↦ rfl
  refine hGuard.biUnion.congr fun xs ↦ ?_
  ext u; simp only [mem_iUnion, mem_sep]; refine ⟨?_, ?_⟩
  · rintro ⟨z, hu⟩
    by_cases hz : ψ.Realize Empty.elim (Fin.cons z.val (xs ∘ Fin.succ))
    · rw [delta0Indicator_of_realize hz, rudGuard_singleton_empty, mem_singleton] at hu
      exact hu ▸ ⟨z.property, hz⟩
    · rw [delta0Indicator_of_not_realize hz, rudGuard_empty] at hu; exact (notMem_empty _ hu).elim
  · rintro ⟨hux, hψu⟩; refine ⟨⟨u, hux⟩, ?_⟩
    change u ∈ rudGuard (delta0Indicator ψ (Fin.cons u (xs ∘ Fin.succ))) u
    rw [delta0Indicator_of_realize hψu, rudGuard_singleton_empty, mem_singleton]

/-- Every rudimentarily closed set `m` is closed under bounded separation for any $\Delta_0$
formula `ψ` with domain `y ∈ m` and parameters `ps : Fin k → ZFSet.{u}` in `m`. -/
theorem IsRudClosedSet.sep_mem_of_isDelta0 {m y : ZFSet.{u}} {k : ℕ}
    {ps : Fin k → ZFSet.{u}} {ψ : Language.set.BoundedFormula Empty (k + 1)}
    (hm : m.IsRudClosedSet) (hy : y ∈ m) (hps : ∀ i, ps i ∈ m) (hψ : ψ.IsDelta0) :
    y.sep (fun z ↦ ψ.Realize Empty.elim (Fin.cons z ps)) ∈ m :=
  hm (isRudimentary_sep_of_isDelta0 hψ) (Fin.cons y ps) (Fin.cases hy fun i ↦ hps i)

/-! ### 2. Rudimentary Closure `rudClosure` and Stage/Cardinal/Rank Bounds -/

/-- The *rudimentary closure* `rudClosure u` ($\mathrm{rud}(u)$) of a ZFC set `u`. -/
noncomputable def rudClosure (u : ZFSet.{u}) : ZFSet.{u} :=
  range fun p : Σ n : ℕ, RudCode n × (Fin n → u) ↦ p.2.1.eval (Subtype.val ∘ p.2.2)

/-- Definitional unfolding of `ZFSet.rudClosure`. -/
theorem rudClosure_def (u : ZFSet.{u}) :
    rudClosure u =
      range fun p : Σ n : ℕ, RudCode n × (Fin n → u) ↦ p.2.1.eval (Subtype.val ∘ p.2.2) := rfl

/-- Syntactic membership characterization for `ZFSet.rudClosure` via `RudCode`. -/
theorem mem_rudClosure_iff_exists_rudCode {u z : ZFSet.{u}} :
    z ∈ rudClosure u ↔
      ∃ (n : ℕ) (c : RudCode n) (xs : Fin n → ZFSet.{u}),
        (∀ i, xs i ∈ u) ∧ c.eval xs = z := by
  rw [rudClosure_def, mem_range]
  exact ⟨fun ⟨⟨n, c, xs⟩, hz⟩ ↦ ⟨n, c, Subtype.val ∘ xs, fun i ↦ (xs i).property, hz⟩,
    fun ⟨n, c, xs, hxs, hz⟩ ↦ ⟨⟨n, c, fun i ↦ ⟨xs i, hxs i⟩⟩, hz⟩⟩

/-- Semantic membership characterization for `ZFSet.rudClosure` in terms of `IsRudimentary`. -/
@[simp, grind =] theorem mem_rudClosure_iff {u z : ZFSet.{u}} :
    z ∈ rudClosure u ↔
      ∃ (n : ℕ) (F : (Fin n → ZFSet.{u}) → ZFSet.{u}),
        IsRudimentary F ∧ ∃ xs : Fin n → ZFSet.{u}, (∀ i, xs i ∈ u) ∧ F xs = z := by
  rw [mem_rudClosure_iff_exists_rudCode]
  exact ⟨fun ⟨n, c, xs, hxs, hz⟩ ↦ ⟨n, c.eval, c.isRudimentary_eval, xs, hxs, hz⟩,
    fun ⟨n, _, ⟨c, hc⟩, xs, hxs, hz⟩ ↦ ⟨n, c, xs, hxs, (hc xs).trans hz⟩⟩

/-- Every set `u` is a subset of its rudimentary closure `rudClosure u`. -/
theorem subset_rudClosure (u : ZFSet.{u}) : u ⊆ rudClosure u := fun a ha ↦
  mem_rudClosure_iff_exists_rudCode.mpr ⟨1, .proj 0, ![a], Fin.forall_fin_one.mpr ha, rfl⟩

/-- The empty set belongs to `rudClosure u` for every set `u`. -/
theorem empty_mem_rudClosure (u : ZFSet.{u}) : (∅ : ZFSet.{u}) ∈ rudClosure u :=
  mem_rudClosure_iff_exists_rudCode.mpr ⟨0, .empty, finZeroElim, fun i ↦ Fin.elim0 i, rfl⟩

private lemma tuple_concat {k : ℕ} (ns : Fin k → ℕ) {α : Type*}
    (vs : ∀ j : Fin k, Fin (ns j) → α) :
    ∃ (N : ℕ) (bs : Fin N → α) (πs : ∀ j : Fin k, Fin (ns j) → Fin N),
      ∀ j i, bs (πs j i) = vs j i := by
  induction k with
  | zero => exact ⟨0, finZeroElim, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨N', bs', πs', h'⟩ := ih (ns ∘ Fin.succ) (fun j ↦ vs j.succ)
    refine ⟨ns 0 + N', Fin.append (vs 0) bs',
      Fin.cases (Fin.castAdd N') (fun j i ↦ Fin.natAdd (ns 0) (πs' j i)), fun j ↦ ?_⟩
    exact Fin.cases (fun i ↦ by simp [Fin.append_left]) (fun _ i ↦ by simp [Fin.append_right, h']) j

/-- For every set `u`, `rudClosure u` is rudimentarily closed. -/
theorem isRudClosedSet_rudClosure (u : ZFSet.{u}) : (rudClosure u).IsRudClosedSet := by
  refine isRudClosedSet_iff.mpr fun k g ys hys ↦ ?_
  have hex : ∀ j : Fin k, ∃ (nj : ℕ) (cj : RudCode nj) (asj : Fin nj → u),
      cj.eval (Subtype.val ∘ asj) = ys j := fun j ↦
    let ⟨nj, cj, xsj, hxsj, heqj⟩ := mem_rudClosure_iff_exists_rudCode.mp (hys j)
    ⟨nj, cj, fun i ↦ ⟨xsj i, hxsj i⟩, heqj⟩
  choose ns cs ass hass using hex
  obtain ⟨N, bs, πs, hπs⟩ := tuple_concat ns ass
  refine mem_rudClosure_iff_exists_rudCode.mpr
    ⟨N, .comp g (fun j ↦ (cs j).reindex (πs j)), Subtype.val ∘ bs, fun i ↦ (bs i).property, ?_⟩
  simp only [RudCode.eval_comp, RudCode.eval_reindex]
  refine congrArg g.eval (funext fun j ↦ ?_)
  rw [show (Subtype.val ∘ bs) ∘ πs j = Subtype.val ∘ ass j from
    funext fun i ↦ congrArg Subtype.val (hπs j i), hass j]

/-- Minimality of `rudClosure`: if `m` is rudimentarily closed and `u ⊆ m`, then
`rudClosure u ⊆ m`. -/
theorem rudClosure_subset {u m : ZFSet.{u}} (hm : m.IsRudClosedSet) (hum : u ⊆ m) :
    rudClosure u ⊆ m := fun _ hz ↦
  let ⟨_, _, hF, xs, hxs, h⟩ := mem_rudClosure_iff.mp hz; h ▸ hm hF xs fun i ↦ hum (hxs i)

/-- Monotonicity of `rudClosure` with respect to subset inclusion. -/
@[gcongr] theorem rudClosure_mono {u v : ZFSet.{u}} (huv : u ⊆ v) :
    rudClosure u ⊆ rudClosure v :=
  rudClosure_subset (isRudClosedSet_rudClosure v) (huv.trans (subset_rudClosure v))

/-- Idempotence of `rudClosure`: $\mathrm{rud}(\mathrm{rud}(u)) = \mathrm{rud}(u)$. -/
@[simp] theorem rudClosure_idem (u : ZFSet.{u}) : rudClosure (rudClosure u) = rudClosure u :=
  subset_antisymm (rudClosure_subset (isRudClosedSet_rudClosure u) subset_rfl) (subset_rudClosure _)

/-- A set `m` is rudimentarily closed if and only if `rudClosure m = m`. -/
theorem rudClosure_eq_self_iff {m : ZFSet.{u}} : rudClosure m = m ↔ m.IsRudClosedSet :=
  ⟨fun h ↦ h ▸ isRudClosedSet_rudClosure m,
    fun hm ↦ subset_antisymm (rudClosure_subset hm subset_rfl) (subset_rudClosure m)⟩

private lemma transitiveClosure_eval_subset_of_isRudClosedSet {m : ZFSet.{u}}
    (hm : m.IsRudClosedSet) {n : ℕ} (c : RudCode n) :
    ∀ {xs : Fin n → ZFSet.{u}}, (∀ i, xs i ∈ m) → (∀ i, (xs i).transitiveClosure ⊆ m) →
      (c.eval xs).transitiveClosure ⊆ m := by
  induction c with
  | empty => intro _ _ _; simp
  | proj i => intro _ _ htc; exact htc i
  | sdiff _ _ ih₁ _ =>
    exact fun hxs htc ↦ (transitiveClosure_mono fun _ hz ↦ (mem_sdiff.mp hz).1).trans (ih₁ hxs htc)
  | upair c₁ c₂ ih₁ ih₂ =>
    intro xs hxs htc
    rw [RudCode.eval_upair, show ({c₁.eval xs, c₂.eval xs} : ZFSet.{u}) =
      {c₁.eval xs} ∪ {c₂.eval xs} from insert_eq _ _, transitiveClosure_union,
      transitiveClosure_singleton, transitiveClosure_singleton]
    intro w hw; rcases mem_union.mp hw with hw₁ | hw₂
    · exact (mem_insert_iff.mp hw₁).elim
        (fun h ↦ h ▸ isRudClosedSet_iff.mp hm c₁ xs hxs) (fun h ↦ ih₁ hxs htc h)
    · exact (mem_insert_iff.mp hw₂).elim
        (fun h ↦ h ▸ isRudClosedSet_iff.mp hm c₂ xs hxs) (fun h ↦ ih₂ hxs htc h)
  | comp _ hs ihg ihs =>
    exact fun hxs htc ↦ ihg (fun j ↦ isRudClosedSet_iff.mp hm (hs j) _ hxs)
      (fun j ↦ ihs j hxs htc)
  | biUnion g ihg =>
    intro xs hxs htc
    let T : ZFSet.{u} := ⋃ z : xs 0, (g.eval (Fin.cons z.val (xs ∘ Fin.succ))).transitiveClosure
    have hT : T.IsTransitive := IsTransitive.iUnion fun _ ↦ isTransitive_transitiveClosure _
    have hsub : (RudCode.biUnion g).eval xs ⊆ T := fun w hw ↦
      let ⟨z, hwz⟩ := mem_iUnion.mp hw; mem_iUnion.mpr ⟨z, subset_transitiveClosure _ hwz⟩
    refine (transitiveClosure_subset hT hsub).trans fun w hw ↦ ?_
    obtain ⟨z, hwz⟩ := mem_iUnion.mp hw
    have hztc : z.val ∈ (xs 0).transitiveClosure := subset_transitiveClosure (xs 0) z.property
    exact ihg (Fin.cases (htc 0 hztc) fun j ↦ hxs j.succ)
      (Fin.cases ((transitiveClosure_subset (isTransitive_transitiveClosure (xs 0))
        ((isTransitive_transitiveClosure (xs 0)).subset_of_mem hztc)).trans (htc 0))
        fun j ↦ htc j.succ) hwz

/-- **Preservation of Transitivity under Rudimentary Closure**: if `u` is transitive, then
`rudClosure u` is transitive. -/
theorem IsTransitive.isTransitive_rudClosure {u : ZFSet.{u}} (hu : u.IsTransitive) :
    (rudClosure u).IsTransitive := fun _ hy _ hwy ↦ by
  obtain ⟨_, c, xs, hxs, rfl⟩ := mem_rudClosure_iff_exists_rudCode.mp hy
  exact transitiveClosure_eval_subset_of_isRudClosedSet (isRudClosedSet_rudClosure u) c
    (fun i ↦ subset_rudClosure u (hxs i))
    (fun i ↦ (transitiveClosure_subset hu (hu.subset_of_mem (hxs i))).trans (subset_rudClosure u))
    (subset_transitiveClosure _ hwy)

private lemma isTransitive_insert_self_local {u : ZFSet.{u}} (hu : u.IsTransitive) :
    (insert u u).IsTransitive := fun _ hy _ hzy ↦
  (mem_insert_iff.mp hy).elim (fun h ↦ mem_insert_of_mem _ (h ▸ hzy))
    fun hyu ↦ mem_insert_of_mem u (hu.mem_trans hzy hyu)

/-- If `u` is transitive, then `rudClosure (insert u u)` ($\mathrm{rud}(u \cup \{u\})$) is
transitive. -/
theorem IsTransitive.isTransitive_rudClosure_insert {u : ZFSet.{u}} (hu : u.IsTransitive) :
    (rudClosure (insert u u)).IsTransitive :=
  (isTransitive_insert_self_local hu).isTransitive_rudClosure

private def boundAllQuantifiers {α : Type*} {n : ℕ} :
    Language.set.BoundedFormula α n → Language.set.BoundedFormula (Unit ⊕ α) n
  | .falsum => .falsum
  | .equal t₁ t₂ => (t₁.relabel (Sum.map Sum.inr id)).bdEqual (t₂.relabel (Sum.map Sum.inr id))
  | .rel .mem ts =>
      (ts 0 |>.relabel (Sum.map Sum.inr id)).bdMem (ts 1 |>.relabel (Sum.map Sum.inr id))
  | .imp φ₁ φ₂ => (boundAllQuantifiers φ₁).imp (boundAllQuantifiers φ₂)
  | .all ψ => BoundedFormula.bdAll (Term.var (Sum.inl (Sum.inl ()))) (boundAllQuantifiers ψ)

private lemma isDelta0_boundAllQuantifiers {α : Type*} :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula α n), (boundAllQuantifiers φ).IsDelta0
  | _, .falsum => .falsum
  | _, .equal _ _ => .equal _ _
  | _, .rel .mem _ => .mem _ _
  | _, .imp φ₁ φ₂ => (isDelta0_boundAllQuantifiers φ₁).imp (isDelta0_boundAllQuantifiers φ₂)
  | _, .all ψ => .bdAll _ (isDelta0_boundAllQuantifiers ψ)

private lemma realize_term_relabel_inr {u : ZFSet.{u}} {k n : ℕ}
    (t : Language.set.Term (Fin k ⊕ Fin n))
    (ps : Fin k → (u : ZFClass.{u})) (xs : Fin n → (u : ZFClass.{u})) :
    (t.relabel (Sum.map Sum.inr id)).realize
      (Sum.elim (Sum.elim (fun _ : Unit ↦ u) (Subtype.val ∘ ps)) (Subtype.val ∘ xs)) =
    (t.realize (Sum.elim ps xs)).val := by
  cases t with
  | var x => rcases x with _ | _ <;> simp
  | func f _ => exact isEmptyElim f

private lemma realize_boundAllQuantifiers {u : ZFSet.{u}} {k : ℕ}
    (ps : Fin k → (u : ZFClass.{u})) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula (Fin k) n) (xs : Fin n → (u : ZFClass.{u})),
      (boundAllQuantifiers φ).Realize (Sum.elim (fun _ : Unit ↦ u) (Subtype.val ∘ ps))
        (Subtype.val ∘ xs) ↔ φ.Realize ps xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
      change (t₁.relabel (Sum.map Sum.inr id)).realize _ =
          (t₂.relabel (Sum.map Sum.inr id)).realize _ ↔
        t₁.realize (Sum.elim ps xs) = t₂.realize (Sum.elim ps xs)
      rw [realize_term_relabel_inr, realize_term_relabel_inr, Subtype.ext_iff]
  | _, .rel .mem ts, xs => by
      change ((ts 0).relabel (Sum.map Sum.inr id)).realize _ ∈
          ((ts 1).relabel (Sum.map Sum.inr id)).realize _ ↔
        ((ts 0).realize (Sum.elim ps xs)).val ∈ ((ts 1).realize (Sum.elim ps xs)).val
      rw [realize_term_relabel_inr, realize_term_relabel_inr]
  | _, .imp φ₁ φ₂, xs => by
      simp only [boundAllQuantifiers, BoundedFormula.realize_imp,
        realize_boundAllQuantifiers ps φ₁ xs, realize_boundAllQuantifiers ps φ₂ xs]
  | _, .all ψ, xs => by
      simp only [boundAllQuantifiers, BoundedFormula.realize_bdAll, BoundedFormula.realize_all,
        ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
        Sum.elim_inl]
      refine ⟨fun h a ↦ ?_, fun h a ha ↦ ?_⟩
      · have h' := h a.val a.property
        rwa [← Fin.comp_snoc, realize_boundAllQuantifiers ps ψ (Fin.snoc xs a)] at h'
      · let a_sub : (u : ZFClass.{u}) := ⟨a, ha⟩
        have h' := (realize_boundAllQuantifiers ps ψ (Fin.snoc xs a_sub)).mpr (h a_sub)
        rwa [Fin.comp_snoc] at h'

/-- **Definable Powerset Inclusion in Rudimentary Closure**: for every ZFC set `u`,
`u.definablePowerset ⊆ rudClosure (insert u u)`
($\mathrm{Def}(u) \subseteq \mathrm{rud}(u \cup \{u\})$).
-/
theorem definablePowerset_subset_rudClosure_insert (u : ZFSet.{u}) :
    u.definablePowerset ⊆ rudClosure (insert u u) := by
  classical
  intro y hy; obtain ⟨hyu, φ, hφ⟩ := mem_definablePowerset_iff.mp hy
  let P : Finset (u : ZFClass.{u}) := φ.freeVarFinset.biUnion (Sum.elim singleton fun _ ↦ ∅)
  let e : Fin P.card ≃ P := P.equivFin.symm
  let ps : Fin P.card → (u : ZFClass.{u}) := fun i ↦ (e i).val
  let f : φ.freeVarFinset → Fin P.card ⊕ Fin 1 := fun z ↦ match hz : z.val with
    | Sum.inl p => Sum.inl (e.symm ⟨p, Finset.mem_biUnion.mpr ⟨z.val, z.property, by simp [hz]⟩⟩)
    | Sum.inr j => Sum.inr j
  let ψ₀ : Language.set.BoundedFormula (Fin P.card) 1 :=
    BoundedFormula.relabel id (φ.restrictFreeVar f)
  have hψ₀ : ∀ z : (u : ZFClass.{u}), z.val ∈ y ↔ ψ₀.Realize ps ![z] := fun z ↦ by
    rw [hφ z]
    have hrest : Formula.Realize (φ.restrictFreeVar f) (Sum.elim ps ![z]) ↔
        Formula.Realize φ (Sum.elim id ![z]) := by
      rw [Formula.Realize, Formula.Realize]
      refine BoundedFormula.realize_restrictFreeVar (Sum.elim id ![z]) fun w ↦ ?_
      rcases w with ⟨p | _, _⟩
      · simp only [f, Sum.elim_inl, id_eq, ps]; exact congrArg Subtype.val (e.apply_symm_apply _)
      · rfl
    rw [← hrest, Formula.Realize]; dsimp only [ψ₀]; rw [BoundedFormula.realize_relabel]
    have hcast : ((![z] : Fin 1 → (u : ZFClass.{u})) ∘ Fin.castAdd 0) = ![z] :=
      funext fun _ ↦ congrArg ![z] (Fin.ext rfl)
    exact iff_of_eq (congr (congrArg (BoundedFormula.Realize (φ.restrictFreeVar f))
      (congrArg (· ∘ id) (congrArg (Sum.elim ps) hcast))) (Subsingleton.elim _ default)).symm
  let gRel : Unit ⊕ Fin P.card → Empty ⊕ Fin (P.card + 1) :=
    Sum.elim (fun _ ↦ Sum.inr 0) (fun i ↦ Sum.inr i.succ)
  let θ : Language.set.BoundedFormula Empty (P.card + 1 + 1) :=
    (boundAllQuantifiers ψ₀).relabel gRel
  have hθ_d0 : θ.IsDelta0 := (isDelta0_boundAllQuantifiers ψ₀).relabel gRel
  let params : Fin (P.card + 1) → ZFSet.{u} := Fin.cons u (Subtype.val ∘ ps)
  have hparams_mem : ∀ i, params i ∈ rudClosure (insert u u) :=
    Fin.cases (subset_rudClosure _ (mem_insert u u)) fun i ↦
      subset_rudClosure _ (mem_insert_of_mem u (ps i).property)
  have hInd : IsRudimentary (fun ws : Fin (P.card + 1 + 1) → ZFSet.{u} ↦
      delta0Indicator θ (Fin.snoc (ws ∘ Fin.succ) (ws 0))) := by
    refine ((isRudimentary_delta0Indicator hθ_d0).reindex (snocPerm (P.card + 1))).congr fun ws ↦ ?_
    rw [fin_snoc_eq_cons_comp, show Fin.cons (ws 0) (ws ∘ Fin.succ) = ws from
      funext (Fin.cases rfl fun _ ↦ rfl)]
  have hSep : IsRudimentary (fun ws : Fin (P.card + 1 + 1) → ZFSet.{u} ↦
      ⋃ z : ws 0, rudGuard (delta0Indicator θ (Fin.snoc (ws ∘ Fin.succ) z.val)) z.val) :=
    ((isRudimentary_rudGuard.comp
      (Hs := ![fun ws ↦ delta0Indicator θ (Fin.snoc (ws ∘ Fin.succ) (ws 0)), fun ws ↦ ws 0])
      (Fin.forall_fin_two.mpr ⟨hInd, IsRudimentary.proj 0⟩)).congr fun _ ↦ rfl).biUnion
  have hmem_rud : (⋃ z : u, rudGuard (delta0Indicator θ (Fin.snoc params z.val)) z.val) ∈
      rudClosure (insert u u) :=
    (isRudClosedSet_rudClosure (insert u u)) hSep (Fin.cons u params)
      (Fin.cases (subset_rudClosure _ (mem_insert u u)) hparams_mem)
  suffices hy_eq : y = ⋃ z : u, rudGuard (delta0Indicator θ (Fin.snoc params z.val)) z.val by
    rwa [hy_eq]
  have hθ_rel : ∀ z : (u : ZFClass.{u}),
      θ.Realize Empty.elim (Fin.snoc params z.val) ↔ z.val ∈ y := fun z ↦ by
    rw [hψ₀ z, ← (realize_boundAllQuantifiers ps ψ₀ ![z])]
    dsimp only [θ]; rw [BoundedFormula.realize_relabel]
    have hleft : Sum.elim Empty.elim (Fin.snoc params z.val ∘ Fin.castAdd 1) ∘ gRel =
        Sum.elim (fun _ : Unit ↦ u) (Subtype.val ∘ ps) := funext fun x ↦ by
      rcases x with _ | i
      · change Fin.snoc (α := fun _ ↦ ZFSet.{u}) params z.val (0 : Fin (P.card + 1)).castSucc = u
        rw [Fin.snoc_castSucc]; rfl
      · change Fin.snoc (α := fun _ ↦ ZFSet.{u}) params z.val i.succ.castSucc = (ps i).val
        rw [Fin.snoc_castSucc]; rfl
    have hright : Fin.snoc params z.val ∘ Fin.natAdd (P.card + 1) = Subtype.val ∘ ![z] :=
      funext fun ⟨0, _⟩ ↦ by
        change Fin.snoc (α := fun _ ↦ ZFSet.{u}) params z.val (Fin.last (P.card + 1)) = z.val
        rw [Fin.snoc_last]
    rw [hleft, hright]
  ext w; rw [mem_iUnion]; refine ⟨fun hwy ↦ ?_, ?_⟩
  · refine ⟨⟨w, hyu hwy⟩, ?_⟩
    rw [delta0Indicator_of_realize ((hθ_rel ⟨w, hyu hwy⟩).mpr hwy), rudGuard_singleton_empty,
      mem_singleton]
  · rintro ⟨z, hwz⟩; by_cases hz : θ.Realize Empty.elim (Fin.snoc params z.val)
    · rw [delta0Indicator_of_realize hz, rudGuard_singleton_empty, mem_singleton] at hwz
      exact hwz ▸ (hθ_rel z).mp hz
    · rw [delta0Indicator_of_not_realize hz, rudGuard_empty] at hwz; exact (notMem_empty _ hwz).elim

/-- **Cardinal Bound for Rudimentary Closure**: `(rudClosure u).card ≤ max ℵ₀ u.card`. -/
theorem card_rudClosure_le (u : ZFSet.{u}) :
    (rudClosure u).card ≤ max Cardinal.aleph0 u.card := by
  let S := Shrink.{u} u
  let D : Type u := Σ n : ℕ, ULift.{u} (RudCode n) × (Fin n → S)
  let g : D → ZFSet.{u} := fun ⟨_, ⟨c⟩, xs⟩ ↦ c.eval (fun i ↦ ((equivShrink.{u} u).symm (xs i)).val)
  have hrange : rudClosure u = range g := by
    ext z; simp only [rudClosure_def, g, mem_range]
    exact ⟨fun ⟨⟨n, c, xs⟩, hz⟩ ↦
      ⟨⟨n, ⟨c⟩, fun i ↦ equivShrink.{u} u (xs i)⟩, by simpa [Function.comp_def] using hz⟩,
      fun ⟨⟨n, ⟨c⟩, xs⟩, hz⟩ ↦ ⟨⟨n, c, fun i ↦ (equivShrink.{u} u).symm (xs i)⟩, hz⟩⟩
  rw [hrange]
  refine (by simpa using lift_card_range_le.{u, u} (f := g) : (range g).card ≤ #D).trans ?_
  let κ : Cardinal.{u} := max ℵ₀ u.card
  have hκ_inf : ℵ₀ ≤ κ := le_max_left _ _
  have hS_le : #S ≤ κ := le_max_right _ _
  have hpi_aux : ∀ n : ℕ, #(Fin n → S) ≤ κ := fun n ↦ by
    induction n with
    | zero =>
      have : Unique (Fin 0 → S) := inferInstance
      simpa [Cardinal.mk_eq_one] using one_le_aleph0.trans hκ_inf
    | succ n ihn =>
      rw [Cardinal.mk_congr (Fin.consEquiv (fun _ ↦ S)).symm, Cardinal.mk_prod, Cardinal.lift_id,
        Cardinal.lift_id]
      exact (mul_le_mul' hS_le ihn).trans (Cardinal.mul_eq_self hκ_inf).le
  have hfiber : ∀ n : ℕ, #(ULift.{u} (RudCode n) × (Fin n → S)) ≤ κ := fun n ↦ by
    have hC_le : #(ULift.{u} (RudCode n)) ≤ ℵ₀ := by
      rw [Cardinal.mk_uLift, ← Cardinal.lift_aleph0.{u, 0}]
      exact Cardinal.lift_le.mpr Cardinal.mk_le_aleph0
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (hC_le.trans hκ_inf) (hpi_aux n)).trans (Cardinal.mul_eq_self hκ_inf).le
  have hsum : #D ≤ #(ULift.{u} ℕ) * κ := by
    dsimp only [D]; rw [Cardinal.mk_sigma]
    simpa [Cardinal.sum_const, Cardinal.mk_uLift] using Cardinal.sum_le_sum
      (fun n : ℕ ↦ #(ULift.{u} (RudCode n) × (Fin n → S))) (fun _ : ℕ ↦ κ) hfiber
  refine hsum.trans ?_
  rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact (mul_le_mul' hκ_inf le_rfl).trans (Cardinal.mul_eq_self hκ_inf).le

/-- **Foundation-Rank Bound for Rudimentary Closure**:
`(rudClosure u).rank ≤ u.rank + Ordinal.omega0`. -/
theorem rank_rudClosure_le (u : ZFSet.{u}) :
    (rudClosure u).rank ≤ u.rank + Ordinal.omega0 :=
  rank_le_iff.mpr fun _ hz ↦
    let ⟨_, c, _, hxs, h⟩ := mem_rudClosure_iff_exists_rudCode.mp hz
    h ▸ (c.eval_rank_le fun i ↦ (rank_lt_of_mem (hxs i)).le).trans_lt
      ((add_lt_add_iff_left u.rank).mpr (Ordinal.natCast_lt_omega0 c.rankBound))

/-- Stage `vonNeumann Ordinal.omega0` ($V_\omega$) is rudimentarily closed as a ZFC set. -/
theorem isRudClosedSet_vonNeumann_omega0 :
    (vonNeumann (Ordinal.omega0 : Ordinal.{u})).IsRudClosedSet := by
  refine isRudClosedSet_iff.mpr fun n c xs hxs ↦ ?_
  have hfin : ∀ i : Fin n, ∃ k : ℕ, (xs i).rank ≤ (k : Ordinal.{u}) := fun i ↦
    let ⟨m, hm⟩ := Ordinal.lt_omega0.mp (mem_vonNeumann.mp (hxs i)); ⟨m, hm.le⟩
  choose ks hks using hfin
  let K : ℕ := Finset.univ.sup ks
  have hK : ∀ i, (xs i).rank ≤ (K : Ordinal.{u}) := fun i ↦
    (hks i).trans (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i)))
  refine mem_vonNeumann.mpr ((c.eval_rank_le hK).trans_lt ?_)
  rw [← Nat.cast_add]; exact Ordinal.natCast_lt_omega0 (K + c.rankBound)

/-- **Hereditarily Finite Evaluation of Rudimentary Closure**: $\mathrm{rud}(\emptyset) = V_\omega$.
-/
@[simp] theorem rudClosure_empty :
    rudClosure (∅ : ZFSet.{u}) = vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  refine subset_antisymm (rudClosure_subset isRudClosedSet_vonNeumann_omega0 (empty_subset _)) ?_
  rw [← hereditarilyLT_aleph0]
  have hrec : ∀ y : ZFSet.{u}, IsHereditarilyLT ℵ₀ y → y ∈ rudClosure (∅ : ZFSet.{u}) := fun y ↦ by
    induction y using ZFSet.inductionOn with
    | h y ih =>
      intro hy
      have hfin_shrink : Finite (Shrink.{u} y) := mk_lt_aleph0_iff.mp hy.card_lt
      have hfin : Finite y := (equivShrink.{u} y).finite_iff.mpr hfin_shrink
      have hset : ∀ (s : Set y), s.Finite → ∃ w ∈ rudClosure (∅ : ZFSet.{u}),
          ∀ z : ZFSet.{u}, z ∈ w ↔ ∃ hz : z ∈ y, (⟨z, hz⟩ : y) ∈ s := fun s hs ↦ by
        induction s, hs using Set.Finite.induction_on with
        | empty => exact ⟨∅, empty_mem_rudClosure ∅, fun _ ↦ by simp⟩
        | @insert a s _ _ ihs =>
          obtain ⟨w, hwM, hw⟩ := ihs
          refine ⟨insert a.val w, (isRudClosedSet_rudClosure ∅).insert_mem
            (ih a.val a.property (hy.of_mem a.property)) hwM, fun z ↦ ?_⟩
          simp only [mem_insert_iff, hw, Set.mem_insert_iff]
          exact ⟨fun h ↦ h.elim (fun hza ↦ ⟨hza ▸ a.property, Or.inl (Subtype.ext hza)⟩)
              fun ⟨hz, hzs⟩ ↦ ⟨hz, Or.inr hzs⟩,
            fun ⟨hz, h⟩ ↦ h.elim (fun hza ↦ Or.inl (congrArg Subtype.val hza))
              fun hzs ↦ Or.inr ⟨hz, hzs⟩⟩
      obtain ⟨w, hwM, hw⟩ := hset Set.univ (Set.toFinite _)
      exact (show y = w by ext z; simp [hw]) ▸ hwM
  exact fun y hy ↦ hrec y (mem_hereditarilyLT_iff.mp hy).2

/-- The rudimentary closure of `∅` also coincides with Gödel's constructible stage $L_\omega$. -/
theorem rudClosure_empty_eq_constructible_omega0 :
    rudClosure (∅ : ZFSet.{u}) = constructible (Ordinal.omega0 : Ordinal.{u}) := by
  rw [rudClosure_empty, constructible_omega0]

end ZFSet
