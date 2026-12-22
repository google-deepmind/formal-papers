module

public import PaperLib.SetTheory.IteratedProperForcing.ModelFactor

/-!
# Relativization of Uniform Formulas, Transitive-Closure Bounds, and Rank Closure in `j(V_κ)`

This module provides three foundational tools for Laver's theorem and reflected forcing arguments
inside a transitive ZFC model `M`:

1. **Syntactic relativization of uniform first-order definitions** (`relativizeBounded`,
   `relativizeBounded_realize`, `UniformDef.relativize`): any `UniformDef IsTransitiveClass n P`
   relativizes to a `UniformDef IsTransitiveClass (n + 1)` asserting `P` inside `setClass K` for
   a transitive set parameter `K`.
2. **Transitive-closure cardinality and rank bounds** (`modelCard_rankSlice_kappa_le`,
   `rank_lt_innerModelOrdSucc_of_modelCard_trcl_le`, `modelCard_trcl_insert_le`,
   `modelCard_trcl_subset_prod_le`, `modelCard_trcl_subset_powersetM_le`,
   `modelCard_trcl_func_kappa_le`): uniform bounds on `M.modelCard (ZFSet.trcl {x})` for products,
   powersets, and functions on `κ`, and rank bounds `x.rank < M.innerModelOrdSucc lam`.
3. **First-order rank characterization and closure of `j(V_κ)`** (`HasRankLt`, `uDef_hasRankLt`,
   `hasRankLt_iff_mem_rankSlice`, `UltCollapse.mem_jApp_rankSlice_kappa_of_trcl_card_le`): every
   set `y ∈ M` with `M.modelCard (ZFSet.trcl {y}) ≤ μ₂` belongs to `ucU.jApp (rankSlice M κ)` when
   `U` is a supercompact measure on `P_κ(M.innerModelOrdSucc μ₂)^M`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

open PaperLib.SetTheory

/-! ### 1. Syntactic Relativization of `UniformDef` -/

section Relativize

/-- Syntactically relativizes a `Language.set` bounded formula in `k` free and `m` bound variables
to a new free variable `0 : Fin (k + 1)` representing a bounding set `K`, shifting original free
variables by `Fin.succ`. -/
def relativizeBounded {k : ℕ} :
    ∀ {m : ℕ}, Language.set.BoundedFormula (Fin k) m →
      Language.set.BoundedFormula (Fin (k + 1)) m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      .equal (t₁.relabel (Sum.map Fin.succ id)) (t₂.relabel (Sum.map Fin.succ id))
  | _, .rel r ts => .rel r (fun j ↦ (ts j).relabel (Sum.map Fin.succ id))
  | _, .imp φ ψ => .imp (relativizeBounded φ) (relativizeBounded ψ)
  | m, .all φ =>
      .all (.imp ((Term.var (Sum.inr (Fin.last m))).bdMem (Term.var (Sum.inl 0)))
        (relativizeBounded φ))

private lemma realize_relabel_succ {M : ZFClass.{u}} {K : M} {k m : ℕ}
    {xs : Fin k → M} {ys : Fin m → M}
    (hxs : ∀ i, (xs i).val ∈ K.val) (hys : ∀ j, (ys j).val ∈ K.val)
    (t : Language.set.Term (Fin k ⊕ Fin m)) :
    ((t.relabel (Sum.map Fin.succ id)).realize (Sum.elim (Matrix.vecCons K xs) ys)).val =
      (t.realize (M := setClass K.val)
        (Sum.elim (fun i ↦ ⟨(xs i).val, hxs i⟩) (fun j ↦ ⟨(ys j).val, hys j⟩))).val := by
  cases t with
  | func f _ => exact Empty.elim f
  | var v => cases v <;> simp

/-- Semantics of `relativizeBounded`: over any transitive class `M`, a bounding set `K : M`, and
parameters `xs`, `ys` taking values in `K.1`, `relativizeBounded φ` holds in `M` iff `φ` holds in
`setClass K.1`. -/
theorem relativizeBounded_realize {M : ZFClass.{u}} (hM : M.IsTransitiveClass) (K : M) {k m : ℕ}
    (φ : Language.set.BoundedFormula (Fin k) m) :
    ∀ (xs : Fin k → M) (ys : Fin m → M)
      (hxs : ∀ i, (xs i).val ∈ K.val) (hys : ∀ j, (ys j).val ∈ K.val),
      (relativizeBounded φ).Realize (Matrix.vecCons K xs) ys ↔
        φ.Realize (M := setClass K.val)
          (fun i ↦ ⟨(xs i).val, hxs i⟩) (fun j ↦ ⟨(ys j).val, hys j⟩) := by
  induction φ with
  | falsum => intro _ _ _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs ys hxs hys
    simp only [relativizeBounded, BoundedFormula.Realize, Subtype.ext_iff,
      realize_relabel_succ hxs hys]
  | rel r ts =>
    cases r
    intro xs ys hxs hys
    simp only [relativizeBounded, BoundedFormula.Realize]
    change ((Term.relabel (Sum.map Fin.succ id) (ts 0)).realize (M := M) _).val ∈
        ((Term.relabel (Sum.map Fin.succ id) (ts 1)).realize (M := M) _).val ↔
      ((ts 0).realize (M := setClass K.val) _).val ∈ ((ts 1).realize (M := setClass K.val) _).val
    rw [realize_relabel_succ hxs hys, realize_relabel_succ hxs hys]
  | imp φ ψ ihφ ihψ =>
    intro xs ys hxs hys
    simp only [relativizeBounded, BoundedFormula.Realize]
    exact imp_congr (ihφ xs ys hxs hys) (ihψ xs ys hxs hys)
  | all φ ih =>
    intro xs ys hxs hys
    simp only [relativizeBounded, BoundedFormula.Realize, Term.realize_bdMem, Term.realize_var,
      Sum.elim_inr, Sum.elim_inl, Fin.snoc_last, Matrix.cons_val_zero]
    constructor
    · intro h z
      have hzM : z.val ∈ M := hM.mem_of_mem K.property z.property
      have hsnoc : ∀ j, (Fin.snoc (α := fun _ ↦ M) ys ⟨z.val, hzM⟩ j).val ∈ K.val := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last]; exact z.property
        · simpa using hys i
      have h1 := (ih xs (Fin.snoc (α :=
          fun _ ↦ M) ys ⟨z.val, hzM⟩) hxs hsnoc).mp (h ⟨z.val, hzM⟩ z.property)
      have heq : (fun j ↦ (⟨(Fin.snoc (α := fun _ ↦ M) ys ⟨z.val, hzM⟩ j).val, hsnoc j⟩ :
          setClass K.val)) = Fin.snoc (α :=
              fun _ ↦ setClass K.val) (fun j ↦ ⟨(ys j).val, hys j⟩) z :=
        funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
      exact heq ▸ h1
    · intro h z hzK
      have hsnoc : ∀ j, (Fin.snoc (α := fun _ ↦ M) ys z j).val ∈ K.val := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using hzK
        · simpa using hys i
      have heq : (fun j ↦ (⟨(Fin.snoc (α := fun _ ↦ M) ys z j).val, hsnoc j⟩ : setClass K.val)) =
          Fin.snoc (α := fun _ ↦ setClass K.val) (fun j ↦ ⟨(ys j).val, hys j⟩) ⟨z.val, hzK⟩ :=
        funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
      exact (ih xs (Fin.snoc (α := fun _ ↦ M) ys z) hxs hsnoc).mpr (heq ▸ h ⟨z.val, hzK⟩)

private theorem uDef_all_mem_head (n : ℕ) :
    UniformDef IsTransitiveClass.{u} (n + 1) fun _ xs ↦
      ∀ i : Fin n, (xs i.succ).val ∈ (xs 0).val := by
  induction n with
  | zero =>
    exact UniformDef.congr (fun _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ i ↦ Fin.elim0 i⟩) UniformDef.of_true
  | succ k ih =>
    refine UniformDef.congr (fun _ _ xs ↦ ?_)
      ((UniformDef.of_mem (1 : Fin (k + 2)) 0).and
        (ih.relabel (Fin.cases (0 : Fin (k + 2)) fun i ↦ i.succ.succ)))
    simp only [Function.comp_apply, Fin.cases_zero, Fin.cases_succ]
    constructor
    · intro h
      exact ⟨h 0, fun i ↦ h i.succ⟩
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 hs i

/-- Any `UniformDef IsTransitiveClass n P` relativizes to a `UniformDef IsTransitiveClass (n + 1)`
evaluating `P` inside `setClass (xs 0).1` when `(xs 0).1` is transitive and contains all
parameters `(xs i.succ).1`. -/
theorem UniformDef.relativize {n : ℕ} {P : ∀ M : ZFClass.{u}, (Fin n → M) → Prop}
    (hP : UniformDef IsTransitiveClass.{u} n P) :
    UniformDef IsTransitiveClass.{u} (n + 1) (fun _ xs ↦
      (xs 0).val.IsTransitive ∧
      ∃ h : ∀ i : Fin n, (xs i.succ).val ∈ (xs 0).val,
        P (setClass (xs 0).val) (fun i ↦ ⟨(xs i.succ).val, h i⟩)) := by
  obtain ⟨φ, hφ⟩ := hP
  have hrel : UniformDef IsTransitiveClass.{u} (n + 1) (fun _ xs ↦
      (relativizeBounded φ).Realize xs Fin.elim0) :=
    ⟨relativizeBounded φ, fun _ _ _ ↦ Iff.rfl⟩
  refine UniformDef.congr (fun M hM xs ↦ ?_)
    ((uDef_isTransitive.relabel ![0]).and ((uDef_all_mem_head n).and hrel))
  simp only [Function.comp_apply, Matrix.cons_val_zero]
  constructor
  · rintro ⟨hKtr, hall, hPK⟩
    refine ⟨hKtr, hall, ?_⟩
    have hcons : Matrix.vecCons (xs 0) (fun i : Fin n ↦ xs i.succ) = xs :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    rw [← hcons]
    refine (relativizeBounded_realize hM (xs 0) φ (fun i ↦ xs i.succ) Fin.elim0 hall
      (fun j ↦ Fin.elim0 j)).mpr ?_
    have h0 : (fun j : Fin 0 ↦ (⟨(Fin.elim0 j : M).val, Fin.elim0 j⟩ : setClass (xs 0).val)) =
        default := Subsingleton.elim _ _
    rw [h0]
    exact (hφ (setClass (xs 0).val) (setClass_isTransitiveClass hKtr) _).mp hPK
  · rintro ⟨hKtr, hall, hreal⟩
    refine ⟨hKtr, hall, ?_⟩
    have hcons : Matrix.vecCons (xs 0) (fun i : Fin n ↦ xs i.succ) = xs :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    rw [← hcons] at hreal
    have h1 := (relativizeBounded_realize hM (xs 0) φ (fun i ↦ xs i.succ) Fin.elim0 hall
      (fun j ↦ Fin.elim0 j)).mp hreal
    have h0 : (fun j : Fin 0 ↦ (⟨(Fin.elim0 j : M).val, Fin.elim0 j⟩ : setClass (xs 0).val)) =
        default := Subsingleton.elim _ _
    rw [h0] at h1
    exact (hφ (setClass (xs 0).val) (setClass_isTransitiveClass hKtr) _).mpr h1

end Relativize

/-! ### 2. Cardinality and Rank Bounds for `rankSlice` and `trcl` -/

section TrclBounds

/-- Any infinite `M`-cardinal is closed under `+ 1`. -/
theorem IsZFCModel.add_one_lt_of_isInnerModelCardinal {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ α : Ordinal.{u}} (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ)
    (hακ : α < κ) : α + 1 < κ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  by_contra! hge
  have hEq : α + 1 = κ := le_antisymm (Order.succ_le_of_lt hακ) hge
  have hαinf : Ordinal.omega0 ≤ α := by
    by_contra! hfin
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hfin
    have hlt' : (n : Ordinal.{u}) + 1 < Ordinal.omega0 := by
      rw [show (n : Ordinal.{u}) + 1 = ((n + 1 : ℕ) : Ordinal.{u}) by simp]
      exact Ordinal.natCast_lt_omega0 (n + 1)
    exact not_lt_of_ge hge (hlt'.trans_le hω)
  have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hακ hκ.1
  have hEqU : (α + 1).toZFSet = α.toZFSet ∪ {α.toZFSet} := by
    rw [Ordinal.toZFSet_add_one]; ext z; simp [ZFSet.mem_insert_iff, or_comm]
  have h1M : ({α.toZFSet} : ZFSet.{u}) ∈ M := hrud.singleton_mem hαM
  let μ := M.modelCard α.toZFSet
  have hωμ : Ordinal.omega0 ≤ μ := by
    rw [← hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0]
    exact hM.modelCard_le_of_subset hzf.pfa_omega0_mem hαM
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr hαinf)
  have hsub : M.modelCard ({α.toZFSet} : ZFSet.{u}) ≤ μ :=
    (hM.modelCard_le_iff_exists_injection h1M hαM).mpr
      ⟨{ZFSet.pair α.toZFSet ∅}, hrud.singleton_mem (hrud.pair_mem hαM hrud.1),
        ⟨⟨fun p hp ↦ by
            rw [ZFSet.mem_singleton.mp hp]
            exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl,
              Ordinal.toZFSet_zero ▸
                Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hαinf)⟩,
          fun a ha ↦ ⟨∅, ZFSet.mem_singleton.mp ha ▸ ZFSet.mem_singleton.mpr rfl,
            fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩,
         fun a₁ ha₁ a₂ ha₂ _ _ _ ↦
           (ZFSet.mem_singleton.mp ha₁).trans (ZFSet.mem_singleton.mp ha₂).symm⟩⟩
  have hule := hM.modelCard_union_le hαM h1M hωμ (hM.isInnerModelCardinal_modelCard hαM) le_rfl hsub
  rw [← hEqU, hEq, hM.modelCard_toZFSet_of_isInnerModelCardinal hκ] at hule
  exact not_lt_of_ge (hule.trans (hM.modelCard_toZFSet_le hαM)) hακ

/-- For an `M`-supercompact cardinal `κ`, `M.modelCard (rankSlice M κ) = κ`. -/
theorem IsZFCModel.modelCard_rankSlice_kappa_eq {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    M.modelCard (rankSlice M κ) = κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  obtain ⟨F, hFM, hFpf, hFdom, hFapp⟩ := hzf.exists_rankSlice_func hκ.2.1.1
  let S := ZFSet.pfaRn F
  have hSM : S ∈ M := hzf.zfRan_mem hFM
  have hFFunc : ZFSet.IsFunc κ.toZFSet S F :=
    ZFSet.isFunc_iff_partialFunc.mpr ⟨hFpf, hFdom, fun _ h ↦ h⟩
  have hScard : M.modelCard S ≤ κ :=
    (hM.modelCard_le_of_surjection hκ.2.1.1 hSM hFM hFFunc (fun y hy ↦ by
      obtain ⟨a, hay⟩ := ZFSet.pfa_mem_ran_i.mp hy
      exact ⟨a, (ZFSet.pair_mem_prod.mp (hFFunc.1 hay)).1, hay⟩)).trans
      (hM.modelCard_toZFSet_le hκ.2.1.1)
  have hElem : ∀ A ∈ S, M.modelCard A ≤ κ := fun A hAS ↦ by
    obtain ⟨a, haA⟩ := ZFSet.pfa_mem_ran_i.mp hAS
    have haκ : a ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hFFunc.1 haA)).1
    obtain ⟨β, hβκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haκ
    have hAEq : A = rankSlice M β :=
      (ZFSet.zfApp_eq_of_pair_mem hFpf haA).symm.trans (hFapp β hβκ)
    exact hAEq ▸ (hM.modelCard_rankSlice_lt_of_isModelSupercompact hκ hβκ).le
  have hsUEq : S.sUnion = rankSlice M κ := ZFSet.ext fun z ↦ by
    rw [ZFSet.mem_sUnion, mem_rankSlice_iff, ZFSet.mem_vonNeumann]
    constructor
    · rintro ⟨A, hAS, hzA⟩
      obtain ⟨a, haA⟩ := ZFSet.pfa_mem_ran_i.mp hAS
      obtain ⟨β, hβκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 haA)).1
      have hAEq : A = rankSlice M β :=
        (ZFSet.zfApp_eq_of_pair_mem hFpf haA).symm.trans (hFapp β hβκ)
      obtain ⟨hzr, hzM⟩ := mem_rankSlice_iff.mp (hAEq ▸ hzA)
      exact ⟨(ZFSet.mem_vonNeumann.mp hzr).trans hβκ, hzM⟩
    · rintro ⟨hzr, hzM⟩
      have h1lt : z.rank + 1 < κ := hM.add_one_lt_of_isInnerModelCardinal hκ.1.le hκ.2.1 hzr
      have hmem : (z.rank + 1).toZFSet ∈ ZFSet.pfaDm F :=
        hFdom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h1lt
      refine ⟨rankSlice M (z.rank + 1), ZFSet.pfa_mem_ran_i.mpr ⟨(z.rank + 1).toZFSet,
        hFapp (z.rank + 1) h1lt ▸ ZFSet.pair_zfApp_mem hmem⟩,
        mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ z.rank), hzM⟩⟩
  have hle : M.modelCard (rankSlice M κ) ≤ κ :=
    hsUEq ▸ hM.modelCard_sUnion_le hSM hκ.1.le hκ.2.1 hScard hElem
  have hge : κ ≤ M.modelCard (rankSlice M κ) := calc
    κ = M.modelCard κ.toZFSet := (hM.modelCard_toZFSet_of_isInnerModelCardinal hκ.2.1).symm
    _ ≤ M.modelCard (rankSlice M κ) :=
      hM.modelCard_le_of_subset hκ.2.1.1 (hzf.pfa_rSlice_mem hκ.2.1.1)
        (fun z hz ↦ by
          obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
          exact ord_mem_rankSlice (htr.mem_of_mem hκ.2.1.1 hz) hακ)
  exact le_antisymm hle hge

/-- Every ordinal `β ≤ x.rank` is realized as the rank of some element of `ZFSet.trcl {x}`. -/
theorem exists_mem_trcl_rank_eq (x : ZFSet.{u}) :
    ∀ β ≤ x.rank, ∃ z ∈ ZFSet.trcl {x}, z.rank = β := by
  induction x using wellFounded_mem.induction with
  | h x ih =>
    intro β hβ
    rcases eq_or_lt_of_le hβ with rfl | hlt
    · exact ⟨x, ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl), rfl⟩
    · have hex : ∃ w ∈ x, β ≤ w.rank := by
        by_contra! hall
        have hsub : x ⊆ ZFSet.vonNeumann β := fun w hw ↦ ZFSet.mem_vonNeumann.mpr (hall w hw)
        exact not_le_of_gt hlt (ZFSet.subset_vonNeumann.mp hsub)
      obtain ⟨w, hwx, hβw⟩ := hex
      obtain ⟨z, hzw, hzr⟩ := ih w hwx β hβw
      have hsubT : ZFSet.trcl {w} ⊆ ZFSet.trcl {x} :=
        ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl {x})
          (fun t ht ↦ ZFSet.mem_singleton.mp ht ▸
            (ZFSet.isTransitive_trcl {x}) x (ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl))
              hwx)
      exact ⟨z, hsubT hzw, hzr⟩

/-- If `M.modelCard (ZFSet.trcl {x}) ≤ lam` for an `M`-cardinal `lam`, then `x.rank` lies strictly
below the cardinal successor `M.innerModelOrdSucc lam`. -/
theorem IsZFCModel.rank_lt_innerModelOrdSucc_of_modelCard_trcl_le {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {lam : Ordinal.{u}} (hlam : M.IsInnerModelCardinal lam)
    {x : ZFSet.{u}} (hxM : x ∈ M) (hcard : M.modelCard (ZFSet.trcl {x}) ≤ lam) :
    x.rank < M.innerModelOrdSucc lam := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  let T := ZFSet.trcl {x}
  have hTM : T ∈ M := hzf.trcl_mem (hrud.singleton_mem hxM)
  obtain ⟨r, hrM, hrpf, hrdom, hrapp⟩ := hzf.exists_rank_func hTM
  let R := ZFSet.pfaRn r
  have hRM : R ∈ M := hzf.zfRan_mem hrM
  have hrFunc : ZFSet.IsFunc T R r := ZFSet.isFunc_iff_partialFunc.mpr ⟨hrpf, hrdom, fun _ h ↦ h⟩
  have hRcard : M.modelCard R ≤ lam :=
    (hM.modelCard_le_of_surjection hTM hRM hrM hrFunc (fun y hy ↦ by
      obtain ⟨a, hay⟩ := ZFSet.pfa_mem_ran_i.mp hy
      exact ⟨a, (ZFSet.pair_mem_prod.mp (hrFunc.1 hay)).1, hay⟩)).trans hcard
  have hsubR : x.rank.toZFSet ⊆ R := fun w hw ↦ by
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
    obtain ⟨z, hzT, hzr⟩ := exists_mem_trcl_rank_eq x β hβ.le
    exact ZFSet.pfa_mem_ran_i.mpr ⟨z, hzr ▸ hrapp z hzT⟩
  have hsp := hzf.pfa_ordSucc_spec hlam.1
  by_contra! hge
  have hle : M.innerModelOrdSucc lam ≤ lam := by
    rw [← hM.modelCard_toZFSet_of_isInnerModelCardinal hsp.2.1]
    exact ((hM.modelCard_le_of_subset hsp.2.1.1 (hzf.pfa_rank_mem hxM)
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr hge)).trans
      (hM.modelCard_le_of_subset (hzf.pfa_rank_mem hxM) hRM hsubR)).trans hRcard
  exact not_lt_of_ge hle hsp.1

/-- `ZFSet.trcl (a ∪ b) = ZFSet.trcl a ∪ ZFSet.trcl b`. -/
theorem trcl_union_eq (a b : ZFSet.{u}) :
    ZFSet.trcl (a ∪ b) = ZFSet.trcl a ∪ ZFSet.trcl b := by
  refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have htrU : (ZFSet.trcl a ∪ ZFSet.trcl b).IsTransitive := fun y hy w hwy ↦ by
      rcases ZFSet.mem_union.mp hy with hya | hyb
      · exact ZFSet.mem_union.mpr (.inl (ZFSet.isTransitive_trcl a y hya hwy))
      · exact ZFSet.mem_union.mpr (.inr (ZFSet.isTransitive_trcl b y hyb hwy))
    have hsub : a ∪ b ⊆ ZFSet.trcl a ∪ ZFSet.trcl b := fun w hw ↦ by
      rcases ZFSet.mem_union.mp hw with hwa | hwb
      · exact ZFSet.mem_union.mpr (.inl (ZFSet.subset_trcl a hwa))
      · exact ZFSet.mem_union.mpr (.inr (ZFSet.subset_trcl b hwb))
    exact ZFSet.trcl_subset_of_isTransitive htrU hsub hz
  · rcases ZFSet.mem_union.mp hz with hza | hzb
    · exact ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl (a ∪ b))
        (fun w hw ↦ ZFSet.subset_trcl (a ∪ b) (ZFSet.mem_union.mpr (.inl hw))) hza
    · exact ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl (a ∪ b))
        (fun w hw ↦ ZFSet.subset_trcl (a ∪ b) (ZFSet.mem_union.mpr (.inr hw))) hzb

/-- `ZFSet.trcl (insert a s) = ZFSet.trcl {a} ∪ ZFSet.trcl s`. -/
theorem trcl_insert_eq (a s : ZFSet.{u}) :
    ZFSet.trcl (insert a s) = ZFSet.trcl {a} ∪ ZFSet.trcl s := by
  have hEq : insert a s = {a} ∪ s := ZFSet.ext fun z ↦ by
    simp [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
  rw [hEq, trcl_union_eq]

/-- Singleton `modelCard` is at most any infinite `M`-cardinal `μ`. -/
theorem IsZFCModel.modelCard_singleton_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {a : ZFSet.{u}} (haM : a ∈ M) {μ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ μ)
    (hμ : M.IsInnerModelCardinal μ) : M.modelCard ({a} : ZFSet.{u}) ≤ μ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hle : M.modelCard ({a} : ZFSet.{u}) ≤ M.modelCard μ.toZFSet :=
    (hM.modelCard_le_iff_exists_injection (hrud.singleton_mem haM) hμ.1).mpr
      ⟨{ZFSet.pair a ∅}, hrud.singleton_mem (hrud.pair_mem haM hrud.1),
        ⟨⟨fun p hp ↦ by
            rw [ZFSet.mem_singleton.mp hp]
            exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl,
              Ordinal.toZFSet_zero ▸
                Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hω)⟩,
          fun x hx ↦ ⟨∅, ZFSet.mem_singleton.mp hx ▸ ZFSet.mem_singleton.mpr rfl,
            fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩,
         fun x₁ hx₁ x₂ hx₂ _ _ _ ↦
           (ZFSet.mem_singleton.mp hx₁).trans (ZFSet.mem_singleton.mp hx₂).symm⟩⟩
  exact hle.trans (hM.modelCard_toZFSet_le hμ.1)

/-- For any transitive set `T`, `ZFSet.trcl {T} = {T} ∪ T`. -/
theorem trcl_singleton_of_isTransitive {T : ZFSet.{u}} (hT : T.IsTransitive) :
    ZFSet.trcl {T} = {T} ∪ T := ZFSet.ext fun z ↦ ⟨fun hz ↦ by
  refine ZFSet.trcl_subset_of_isTransitive (fun a ha b hb ↦ ?_)
    (fun w hw ↦ ZFSet.mem_union.mpr (.inl hw)) hz
  rcases ZFSet.mem_union.mp ha with ha1 | ha2
  · exact ZFSet.mem_union.mpr (.inr (ZFSet.mem_singleton.mp ha1 ▸ hb))
  · exact ZFSet.mem_union.mpr (.inr (hT a ha2 hb)),
  fun hz ↦ by
    rcases ZFSet.mem_union.mp hz with h1 | h2
    · exact ZFSet.subset_trcl {T} h1
    · exact ZFSet.isTransitive_trcl {T} T
        (ZFSet.subset_trcl {T} (ZFSet.mem_singleton.mpr rfl)) h2⟩

/-- For any transitive set `T ∈ M` with `M.modelCard T ≤ μ` (infinite `M`-cardinal `μ`),
`M.modelCard (ZFSet.trcl {T}) ≤ μ`. -/
theorem IsZFCModel.modelCard_trcl_singleton_of_isTransitive_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {T : ZFSet.{u}} (hTM : T ∈ M) (hT : T.IsTransitive) {μ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ μ) (hμ : M.IsInnerModelCardinal μ) (hTcard : M.modelCard T ≤ μ) :
    M.modelCard (ZFSet.trcl {T}) ≤ μ := by
  rw [trcl_singleton_of_isTransitive hT]
  exact hM.modelCard_union_le (hM.isZFModel.isRudimentaryClosed.singleton_mem hTM) hTM hω hμ
    (hM.modelCard_singleton_le hTM hω hμ) hTcard

/-- `M.modelCard (ZFSet.trcl (insert a s)) ≤ μ` when both pieces have `modelCard ≤ μ`. -/
theorem IsZFCModel.modelCard_trcl_insert_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {a s : ZFSet.{u}} (haM : a ∈ M) (hsM : s ∈ M) {μ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ μ) (hμ : M.IsInnerModelCardinal μ)
    (ha : M.modelCard (ZFSet.trcl {a}) ≤ μ) (hs : M.modelCard (ZFSet.trcl s) ≤ μ) :
    M.modelCard (ZFSet.trcl (insert a s)) ≤ μ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  rw [trcl_insert_eq]
  exact hM.modelCard_union_le (hzf.trcl_mem (hrud.singleton_mem haM)) (hzf.trcl_mem hsM) hω hμ ha hs

/-- For any `S ∈ M` with `S ⊆ A.prod B` where `trcl {A}` and `trcl {B}` have `modelCard ≤ μ`
(for an infinite `M`-cardinal `μ`), we also have `M.modelCard (ZFSet.trcl {S}) ≤ μ`. -/
theorem IsZFCModel.modelCard_trcl_subset_prod_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B S : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hSM : S ∈ M) (hSsub : S ⊆ A.prod B)
    {μ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ μ) (hμ : M.IsInnerModelCardinal μ)
    (hA : M.modelCard (ZFSet.trcl {A}) ≤ μ) (hB : M.modelCard (ZFSet.trcl {B}) ≤ μ) :
    M.modelCard (ZFSet.trcl {S}) ≤ μ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have htrAM : ZFSet.trcl {A} ∈ M := hzf.trcl_mem (hrud.singleton_mem hAM)
  have htrBM : ZFSet.trcl {B} ∈ M := hzf.trcl_mem (hrud.singleton_mem hBM)
  have hAcard : M.modelCard A ≤ μ :=
    (hM.modelCard_le_of_subset hAM htrAM fun a ha ↦
      ZFSet.isTransitive_trcl {A} A (ZFSet.subset_trcl {A} (ZFSet.mem_singleton.mpr rfl)) ha).trans
      hA
  have hBcard : M.modelCard B ≤ μ :=
    (hM.modelCard_le_of_subset hBM htrBM fun b hb ↦
      ZFSet.isTransitive_trcl {B} B (ZFSet.subset_trcl {B} (ZFSet.mem_singleton.mpr rfl)) hb).trans
      hB
  have hPcard : M.modelCard (A.prod B) ≤ μ := hM.modelCard_prod_le hAM hBM hω hμ hAcard hBcard
  have hScard : M.modelCard S ≤ μ :=
    (hM.modelCard_le_of_subset hSM (hrud.prod_mem hAM hBM) hSsub).trans hPcard
  -- Surject `A` onto `S1 = {{a} | a ∈ A}` and `A × B` onto `S2 = {{a, b} | a ∈ A, b ∈ B}`.
  let S1 := (powersetM M A).sep fun u ↦ ∃ a ∈ A, u = {a}
  have hS1M : S1 ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val, Subtype.ext_iff]
      exact ⟨fun ⟨a, haA, hu⟩ ↦ ⟨⟨a, htr.mem_of_mem hAM haA⟩, haA,
        fun z ↦ by simp [hu, ZFSet.mem_singleton]⟩,
        fun ⟨a, haA, hu⟩ ↦ ⟨a.val, haA, ZFSet.ext fun z ↦ by
          rw [ZFSet.mem_singleton]
          exact ⟨fun hz ↦ (hu ⟨z, htr.mem_of_mem (xs 0).property hz⟩).mp hz,
            fun hz ↦ (hu ⟨z, hz.symm ▸ a.property⟩).mpr hz⟩⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
        ModelDef.all ((ModelDef.of_mem 0 2).iff (ModelDef.of_eq 0 1))).sep_mem
      htr hzf.satisfiesComprehension (hzf.powersetM_mem hAM)
  let f1 := (A.prod S1).sep fun p ↦ ∃ a ∈ A, p = ZFSet.pair a {a}
  have hf1M : f1 ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val, Subtype.ext_iff]
      constructor
      · rintro ⟨a, haA, hp⟩
        have haM : a ∈ M := htr.mem_of_mem hAM haA
        exact ⟨⟨a, haM⟩, ⟨{a}, hrud.singleton_mem haM⟩, haA, hp,
          fun z ↦ ZFSet.mem_singleton⟩
      · rintro ⟨a, u, haA, hp, hu⟩
        have huEq : u.val = {a.val} := ZFSet.ext fun z ↦ by
          rw [ZFSet.mem_singleton]
          exact ⟨fun hz ↦ (hu ⟨z, htr.mem_of_mem u.property hz⟩).mp hz,
            fun hz ↦ (hu ⟨z, hz.symm ▸ a.property⟩).mpr hz⟩
        exact ⟨a.val, haA, huEq ▸ hp⟩) <|
      ModelDef.ex <| ModelDef.ex <| (ModelDef.of_mem_const 1 ⟨A, hAM⟩).and <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.all ((ModelDef.of_mem 0 1).iff (ModelDef.of_eq 0 2))).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hAM hS1M)
  have hf1Func : ZFSet.IsFunc A S1 f1 :=
    ⟨fun _ h ↦ (ZFSet.mem_sep.mp h).1, fun a ha ↦ by
      have haM : a ∈ M := htr.mem_of_mem hAM ha
      have hsing : ({a} : ZFSet.{u}) ∈ S1 := ZFSet.mem_sep.mpr
        ⟨mem_powersetM_iff.mpr ⟨fun _ hz ↦ ZFSet.mem_singleton.mp hz ▸ ha, hrud.singleton_mem haM⟩,
          a, ha, rfl⟩
      refine ⟨{a}, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hsing⟩, a, ha, rfl⟩,
        fun y hy ↦ ?_⟩
      obtain ⟨_, a', _, hEq⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rfl⟩
  have hS1card : M.modelCard S1 ≤ μ :=
    (hM.modelCard_le_of_surjection hAM hS1M hf1M hf1Func fun u hu ↦ by
      obtain ⟨_, a, haA, rfl⟩ := ZFSet.mem_sep.mp hu
      exact ⟨a, haA, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨haA, hu⟩, a, haA, rfl⟩⟩).trans
      hAcard
  let S2 := (powersetM M (A ∪ B)).sep fun u ↦ ∃ a ∈ A, ∃ b ∈ B, u = {a, b}
  have hS2M : S2 ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val]
      constructor
      · rintro ⟨a, haA, b, hbB, hu⟩
        exact ⟨⟨a, htr.mem_of_mem hAM haA⟩, ⟨b, htr.mem_of_mem hBM hbB⟩, haA, hbB, hu⟩
      · rintro ⟨a, b, haA, hbB, hu⟩; exact ⟨a.val, haA, b.val, hbB, hu⟩) <|
      ModelDef.ex <| ModelDef.ex <| (ModelDef.of_mem_const 1 ⟨A, hAM⟩).and <|
        (ModelDef.of_mem_const 0 ⟨B, hBM⟩).and
        ((uDef_isUpair.toModelDef htr).relabel ![1, 0, 2])).sep_mem
      htr hzf.satisfiesComprehension (hzf.powersetM_mem (hrud.union_mem hAM hBM))
  let f2 := ((A.prod B).prod S2).sep fun p ↦
    ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair (ZFSet.pair a b) {a, b}
  have hf2M : f2 ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val]
      constructor
      · rintro ⟨a, haA, b, hbB, hp⟩
        have haM := htr.mem_of_mem hAM haA; have hbM := htr.mem_of_mem hBM hbB
        exact ⟨⟨a, haM⟩, ⟨b, hbM⟩, ⟨ZFSet.pair a b, hrud.pair_mem haM hbM⟩,
          ⟨{a, b}, hrud.upair_mem haM hbM⟩, haA, hbB, rfl, rfl, hp⟩
      · rintro ⟨a, b, ab, u, haA, hbB, hab, hu, hp⟩
        exact ⟨a.val, haA, b.val, hbB, hab ▸ hu ▸ hp⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        (ModelDef.of_mem_const 3 ⟨A, hAM⟩).and <| (ModelDef.of_mem_const 2 ⟨B, hBM⟩).and <|
        ((uDef_isPair.toModelDef htr).relabel ![3, 2, 1]).and <|
        ((uDef_isUpair.toModelDef htr).relabel ![3, 2, 0]).and
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 4])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem (hrud.prod_mem hAM hBM) hS2M)
  have hf2Func : ZFSet.IsFunc (A.prod B) S2 f2 :=
    ⟨fun _ h ↦ (ZFSet.mem_sep.mp h).1, fun ab hab ↦ by
      obtain ⟨a, haA, b, hbB, rfl⟩ := ZFSet.mem_prod.mp hab
      have haM := htr.mem_of_mem hAM haA; have hbM := htr.mem_of_mem hBM hbB
      have hu : ({a, b} : ZFSet.{u}) ∈ S2 := ZFSet.mem_sep.mpr
        ⟨mem_powersetM_iff.mpr ⟨fun z hz ↦ by
          rcases ZFSet.mem_pair.mp hz with rfl | rfl
          · exact ZFSet.mem_union.mpr (.inl haA)
          · exact ZFSet.mem_union.mpr (.inr hbB), hrud.upair_mem haM hbM⟩,
          a, haA, b, hbB, rfl⟩
      refine ⟨{a, b}, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hab, hu⟩, a, haA, b, hbB, rfl⟩,
        fun y hy ↦ ?_⟩
      obtain ⟨_, a', _, b', _, hEq⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨h1, rfl⟩ := ZFSet.pair_injective hEq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
      rfl⟩
  have hS2card : M.modelCard S2 ≤ μ :=
    (hM.modelCard_le_of_surjection (hrud.prod_mem hAM hBM) hS2M hf2M hf2Func fun u hu ↦ by
      obtain ⟨_, a, haA, b, hbB, rfl⟩ := ZFSet.mem_sep.mp hu
      exact ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨haA, hbB⟩,
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨haA, hbB⟩, hu⟩,
          a, haA, b, hbB, rfl⟩⟩).trans hPcard
  -- Build transitive superset `U` of `{S}` with `M.modelCard U ≤ μ`.
  let U := (({S} ∪ S) ∪ (S1 ∪ S2)) ∪ (ZFSet.trcl {A} ∪ ZFSet.trcl {B})
  have hUM : U ∈ M :=
    hrud.union_mem
      (hrud.union_mem (hrud.union_mem (hrud.singleton_mem hSM) hSM) (hrud.union_mem hS1M hS2M))
      (hrud.union_mem htrAM htrBM)
  have hUtr : U.IsTransitive := by
    intro y hy z hzy
    simp only [U, ZFSet.mem_union, ZFSet.mem_singleton] at hy ⊢
    rcases hy with (((rfl | hyS) | (hy1 | hy2)) | (hyA | hyB))
    · exact .inl (.inl (.inr hzy))
    · obtain ⟨a, haA, b, hbB, rfl⟩ := ZFSet.mem_prod.mp (hSsub hyS)
      have haM := htr.mem_of_mem hAM haA; have hbM := htr.mem_of_mem hBM hbB
      rcases ZFSet.mem_pair.mp hzy with rfl | rfl
      · exact .inl (.inr (.inl (ZFSet.mem_sep.mpr
          ⟨mem_powersetM_iff.mpr
            ⟨fun _ hw ↦ ZFSet.mem_singleton.mp hw ▸ haA, hrud.singleton_mem haM⟩,
            a, haA, rfl⟩)))
      · exact .inl (.inr (.inr (ZFSet.mem_sep.mpr
          ⟨mem_powersetM_iff.mpr ⟨fun w hw ↦ by
            rcases ZFSet.mem_pair.mp hw with rfl | rfl
            · exact ZFSet.mem_union.mpr (.inl haA)
            · exact ZFSet.mem_union.mpr (.inr hbB), hrud.upair_mem haM hbM⟩,
            a, haA, b, hbB, rfl⟩)))
    · obtain ⟨_, a, haA, rfl⟩ := ZFSet.mem_sep.mp hy1
      rw [ZFSet.mem_singleton.mp hzy]
      exact .inr (.inl (ZFSet.isTransitive_trcl {A} A
        (ZFSet.subset_trcl {A} (ZFSet.mem_singleton.mpr rfl)) haA))
    · obtain ⟨_, a, haA, b, hbB, rfl⟩ := ZFSet.mem_sep.mp hy2
      rcases ZFSet.mem_pair.mp hzy with rfl | rfl
      · exact .inr (.inl (ZFSet.isTransitive_trcl {A} A
          (ZFSet.subset_trcl {A} (ZFSet.mem_singleton.mpr rfl)) haA))
      · exact .inr (.inr (ZFSet.isTransitive_trcl {B} B
          (ZFSet.subset_trcl {B} (ZFSet.mem_singleton.mpr rfl)) hbB))
    · exact .inr (.inl (ZFSet.isTransitive_trcl {A} y hyA hzy))
    · exact .inr (.inr (ZFSet.isTransitive_trcl {B} y hyB hzy))
  have hsubU : ZFSet.trcl {S} ⊆ U :=
    ZFSet.trcl_subset_of_isTransitive hUtr (fun w hw ↦ by
      rw [ZFSet.mem_singleton.mp hw]; simp [U, ZFSet.mem_union])
  have hUcard : M.modelCard U ≤ μ :=
    hM.modelCard_union_le
      (hrud.union_mem (hrud.union_mem (hrud.singleton_mem hSM) hSM) (hrud.union_mem hS1M hS2M))
      (hrud.union_mem htrAM htrBM) hω hμ
      (hM.modelCard_union_le (hrud.union_mem (hrud.singleton_mem hSM) hSM)
        (hrud.union_mem hS1M hS2M) hω hμ
        (hM.modelCard_union_le (hrud.singleton_mem hSM) hSM hω hμ
          (hM.modelCard_singleton_le hSM hω hμ) hScard)
        (hM.modelCard_union_le hS1M hS2M hω hμ hS1card hS2card))
      (hM.modelCard_union_le htrAM htrBM hω hμ hA hB)
  exact (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hSM)) hUM hsubU).trans hUcard

/-- For any `S ∈ M` with `S ⊆ powersetM M A`, if `M.modelCard (trcl {A}) ≤ μ` and
`M.modelCard S ≤ μ` (for an infinite `M`-cardinal `μ`), then `M.modelCard (trcl {S}) ≤ μ`. -/
theorem IsZFCModel.modelCard_trcl_subset_powersetM_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A S : ZFSet.{u}} (hAM : A ∈ M) (hSM : S ∈ M) (hSsub : S ⊆ powersetM M A)
    {μ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ μ) (hμ : M.IsInnerModelCardinal μ)
    (hA : M.modelCard (ZFSet.trcl {A}) ≤ μ) (hS : M.modelCard S ≤ μ) :
    M.modelCard (ZFSet.trcl {S}) ≤ μ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have htrAM : ZFSet.trcl {A} ∈ M := hzf.trcl_mem (hrud.singleton_mem hAM)
  let U := ({S} ∪ S) ∪ ZFSet.trcl {A}
  have hUM : U ∈ M := hrud.union_mem (hrud.union_mem (hrud.singleton_mem hSM) hSM) htrAM
  have hUtr : U.IsTransitive := by
    intro y hy z hzy
    simp only [U, ZFSet.mem_union, ZFSet.mem_singleton] at hy ⊢
    rcases hy with ((rfl | hyS) | hyA)
    · exact .inl (.inr hzy)
    · exact .inr (ZFSet.isTransitive_trcl {A} A
        (ZFSet.subset_trcl {A} (ZFSet.mem_singleton.mpr rfl))
        ((mem_powersetM_iff.mp (hSsub hyS)).1 hzy))
    · exact .inr (ZFSet.isTransitive_trcl {A} y hyA hzy)
  have hsubU : ZFSet.trcl {S} ⊆ U :=
    ZFSet.trcl_subset_of_isTransitive hUtr (fun w hw ↦ by
      rw [ZFSet.mem_singleton.mp hw]; simp [U, ZFSet.mem_union])
  have hUcard : M.modelCard U ≤ μ :=
    hM.modelCard_union_le (hrud.union_mem (hrud.singleton_mem hSM) hSM) htrAM hω hμ
      (hM.modelCard_union_le (hrud.singleton_mem hSM) hSM hω hμ
        (hM.modelCard_singleton_le hSM hω hμ) hS) hA
  exact (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hSM)) hUM hsubU).trans hUcard

/-- Any function `f ∈ M` from `κ.toZFSet` into `rankSlice M κ` (for `M`-supercompact `κ`) lies in
`rankSlice M (κ + 1)` and satisfies `M.modelCard (ZFSet.trcl {f}) ≤ κ`. -/
theorem IsZFCModel.modelCard_trcl_func_kappa_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {f : ZFSet.{u}} (hfM : f ∈ M)
    (hfFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) f) :
    f ⊆ rankSlice M κ ∧ f ∈ rankSlice M (κ + 1) ∧ M.modelCard (ZFSet.trcl {f}) ≤ κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hfSub : f ⊆ rankSlice M κ := fun p hp ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hp)
    obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨hbr, hbM⟩ := mem_rankSlice_iff.mp hb
    have hlt : max α b.rank < κ := max_lt hακ (ZFSet.mem_vonNeumann.mp hbr)
    have hlt3 : max α b.rank + 1 + 1 + 1 < κ :=
      hM.add_one_lt_of_isInnerModelCardinal hκ.1.le hκ.2.1
        (hM.add_one_lt_of_isInnerModelCardinal hκ.1.le hκ.2.1
          (hM.add_one_lt_of_isInnerModelCardinal hκ.1.le hκ.2.1 hlt))
    have haV : α.toZFSet ∈ rankSlice M (max α b.rank + 1) :=
      ord_mem_rankSlice (htr.mem_of_mem hκ.2.1.1 ha) (Order.lt_succ_of_le (le_max_left _ _))
    have hbV : b ∈ rankSlice M (max α b.rank + 1) :=
      mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_right _ _)), hbM⟩
    have hpV := pair_mem_rankSlice hzf haV hbV
    have hEq3 : max α b.rank + 1 + 2 = max α b.rank + 1 + 1 + 1 := by
      rw [← one_add_one_eq_two, ← add_assoc]
    exact rankSlice_subset_of_le (hEq3 ▸ hlt3.le) hpV
  have hfRk : f ∈ rankSlice M (κ + 1) :=
    mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le
      (ZFSet.subset_vonNeumann.mp fun p hp ↦ (mem_rankSlice_iff.mp (hfSub hp)).1)), hfM⟩
  have hVkM : rankSlice M κ ∈ M := hzf.pfa_rSlice_mem hκ.2.1.1
  let U := {f} ∪ rankSlice M κ
  have hUtr : U.IsTransitive := fun y hy z hzy ↦ by
    rcases ZFSet.mem_union.mp hy with hyf | hyV
    · exact ZFSet.mem_union.mpr (.inr (hfSub (ZFSet.mem_singleton.mp hyf ▸ hzy)))
    · exact ZFSet.mem_union.mpr (.inr (rankSlice_isTransitive htr κ y hyV hzy))
  have hsubU : ZFSet.trcl {f} ⊆ U :=
    ZFSet.trcl_subset_of_isTransitive hUtr (fun w hw ↦ ZFSet.mem_union.mpr (.inl hw))
  have hUcard : M.modelCard U ≤ κ :=
    hM.modelCard_union_le (hrud.singleton_mem hfM) hVkM hκ.1.le hκ.2.1
      (hM.modelCard_singleton_le hfM hκ.1.le hκ.2.1)
      (hM.modelCard_rankSlice_kappa_eq hκ).le
  exact ⟨hfSub, hfRk,
    (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hfM))
      (hrud.union_mem (hrud.singleton_mem hfM) hVkM) hsubU).trans hUcard⟩

end TrclBounds

/-! ### 3. First-Order Rank Characterization and Closure of `j(V_κ)` -/

section RankClosure

/-- Internal witness that `y.rank < α` inside a transitive class `C`: there exist a transitive
`T ∈ C` containing `y` and a strictly `∈`-monotone function `r : T → α` in `C`. -/
def HasRankLt (C : ZFClass.{u}) (α y : ZFSet.{u}) : Prop :=
  ∃ T ∈ C, ∃ r ∈ C, T.IsTransitive ∧ y ∈ T ∧ ZFSet.IsFunc T α r ∧
    ∀ a ∈ T, ∀ b ∈ a, ∀ ra rb, ZFSet.pair a ra ∈ r → ZFSet.pair b rb ∈ r → rb ∈ ra

/-- `HasRankLt` is uniformly definable across all transitive classes. -/
theorem uDef_hasRankLt :
    UniformDef IsTransitiveClass.{u} 2 (fun C xs ↦ HasRankLt C (xs 0).val (xs 1).val) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [HasRankLt, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨T, hTC, r, hrC, hTtr, hyT, hrF, hmono⟩
      refine ⟨⟨T, hTC⟩, ⟨r, hrC⟩, hTtr, hyT, hrF, fun a haT b hba ra rb ha hb ↦
        hmono a.val haT b.val hba ra.val rb.val ha hb⟩
    · rintro ⟨T, r, hTtr, hyT, hrF, hmono⟩
      refine ⟨T.val, T.property, r.val, r.property, hTtr, hyT, hrF, fun a haT b hba ra rb ha hb ↦
        hmono ⟨a, htr.mem_of_mem T.property haT⟩ haT ⟨b, htr.mem_of_mem
            (htr.mem_of_mem T.property haT) hba⟩ hba
          ⟨ra, pfa_pairR_mem htr (htr.mem_of_mem r.property ha)⟩
          ⟨rb, pfa_pairR_mem htr (htr.mem_of_mem r.property hb)⟩ ha hb⟩) <|
    UniformDef.ex <| UniformDef.ex <|
      (uDef_isTransitive.relabel ![1]).and <| (UniformDef.of_mem 3 1).and <|
      (uDef_isFunc.relabel ![1, 2, 0]).and <|
      UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
      UniformDef.all <| UniformDef.all <|
        ((uDef_pairMem.relabel ![3, 1, 4]).imp <|
          ((uDef_pairMem.relabel ![2, 0, 4]).imp (UniformDef.of_mem 0 1)))

/-- Inside `rankSlice M θ` with `α + 2 < θ`, `HasRankLt (setClass (rankSlice M θ)) α.toZFSet y`
holds iff `y ∈ rankSlice M α`. -/
theorem hasRankLt_iff_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {α θ : Ordinal.{u}} (hαM : α.toZFSet ∈ M) (hα2θ : α + 2 < θ)
    {y : ZFSet.{u}} (hyθ : y ∈ rankSlice M θ) :
    HasRankLt (setClass (rankSlice M θ)) α.toZFSet y ↔ y ∈ rankSlice M α := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hyM : y ∈ M := (mem_rankSlice_iff.mp hyθ).2
  constructor
  · rintro ⟨T, _, r, _, hTtr, hyT, hrF, hmono⟩
    have hrk : ∀ a, a ∈ T → a.rank ≤ (ZFSet.zfApp r a).rank := by
      intro a
      induction a using wellFounded_mem.induction with
      | h a ih =>
        intro haT
        have hraMem : ZFSet.zfApp r a ∈ α.toZFSet := zfApp_mem_of_isFunc hrF haT
        refine ZFSet.subset_vonNeumann.mp fun b hba ↦ ZFSet.mem_vonNeumann.mpr ?_
        have hbT : b ∈ T := hTtr a haT hba
        have hrbMem : ZFSet.zfApp r b ∈ ZFSet.zfApp r a :=
          hmono a haT b hba _ _ (pair_zfApp_mem_of_isFunc hrF haT)
            (pair_zfApp_mem_of_isFunc hrF hbT)
        exact (ih b hba hbT).trans_lt (ZFSet.rank_lt_of_mem hrbMem)
    have hyrMem : ZFSet.zfApp r y ∈ α.toZFSet := zfApp_mem_of_isFunc hrF hyT
    obtain ⟨γ, hγα, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hyrMem
    have hylt : y.rank < α := (hrk y hyT).trans_lt (by rw [← hγEq, Ordinal.rank_toZFSet]; exact hγα)
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hylt, hyM⟩
  · intro hyα
    have hyrk : y.rank < α := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hyα).1
    let T := ZFSet.trcl {y}
    have hTM : T ∈ M := hzf.trcl_mem (hrud.singleton_mem hyM)
    have hTsub : T ⊆ rankSlice M α :=
      ZFSet.trcl_subset_of_isTransitive (rankSlice_isTransitive htr α)
        (fun w hw ↦ ZFSet.mem_singleton.mp hw ▸ hyα)
    have hTθ : T ∈ rankSlice M θ := by
      have hTrk : T.rank ≤ α :=
        ZFSet.subset_vonNeumann.mp fun w hw ↦ (mem_rankSlice_iff.mp (hTsub hw)).1
      have hα1θ : α + 1 < θ :=
        ((add_lt_add_iff_left α).mpr (by simp)).trans hα2θ
      exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr ((Order.lt_succ_of_le hTrk).trans hα1θ),
        hTM⟩
    obtain ⟨r, hrM, hrpf, hrdom, hrapp⟩ := hzf.exists_rank_func hTM
    have hrF : ZFSet.IsFunc T α.toZFSet r :=
      ZFSet.isFunc_iff_partialFunc.mpr ⟨hrpf, hrdom, fun b hb ↦ by
        obtain ⟨a, hab⟩ := ZFSet.pfa_mem_ran_i.mp hb
        have haT : a ∈ T := hrdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hab⟩
        have hbEq : b = a.rank.toZFSet := hrpf.2 a b a.rank.toZFSet hab (hrapp a haT)
        exact hbEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp (hTsub haT)).1)⟩
    have hrθ : r ∈ rankSlice M θ := by
      have hrrk : r.rank ≤ α + 2 := ZFSet.subset_vonNeumann.mp fun p hp ↦ by
        obtain ⟨a, haT, b, hbα, rfl⟩ := ZFSet.mem_prod.mp (hrF.1 hp)
        obtain ⟨γ, hγα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hbα
        exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hzf (hTsub haT)
          (ord_mem_rankSlice (htr.mem_of_mem hαM hbα) hγα))).1
      exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hrrk.trans_lt hα2θ), hrM⟩
    refine ⟨T, hTθ, r, hrθ, ZFSet.isTransitive_trcl {y},
      ZFSet.subset_trcl {y} (ZFSet.mem_singleton.mpr rfl), hrF, fun a haT b hba ra rb ha hb ↦ ?_⟩
    have hra : ra = a.rank.toZFSet := hrpf.2 a ra a.rank.toZFSet ha (hrapp a haT)
    have hrb : rb = b.rank.toZFSet :=
      hrpf.2 b rb b.rank.toZFSet hb (hrapp b (ZFSet.isTransitive_trcl {y} a haT hba))
    exact hra ▸ hrb ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem hba)

end RankClosure

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section RankClosure

/-- Closure of `K = ucU.jApp (rankSlice M κ)`: if `μ = M.innerModelOrdSucc μ₂` for an infinite
`M`-cardinal `μ₂ ≥ κ`, `θ ≥ μ + 4`, and `U` is a supercompact measure on `P_κ(μ)^M`, then every
`y ∈ M` with `M.modelCard (ZFSet.trcl {y}) ≤ μ₂` belongs to `ucU.jApp (rankSlice M κ)`. -/
theorem UltCollapse.mem_jApp_rankSlice_kappa_of_trcl_card_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ μ₂ θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hκ : M.IsModelSupercompact κ) (hκμ₂ : κ ≤ μ₂) (hμ₂ : M.IsInnerModelCardinal μ₂)
    (hU : M.IsSupercompactMeasure κ (M.innerModelOrdSucc μ₂) Psub U)
    (hθM : θ.toZFSet ∈ M) (hμθ : M.innerModelOrdSucc μ₂ + 4 ≤ θ)
    (ucU : UltCollapse M Psub U (rankSlice M θ))
    {y : ZFSet.{u}} (hyM : y ∈ M) (hyCard : M.modelCard (ZFSet.trcl {y}) ≤ μ₂) :
    y ∈ ucU.jApp (rankSlice M κ) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let μ := M.innerModelOrdSucc μ₂
  have hsp := hzf.pfa_ordSucc_spec hμ₂.1
  have hκμ : κ < μ := hκμ₂.trans_lt hsp.1
  have hωμ : Ordinal.omega0 ≤ μ := (hκ.1.le).trans hκμ.le
  have hμlt4 : μ < μ + 4 := by
    conv_lhs => rw [← add_zero μ]
    exact (add_lt_add_iff_left μ).mpr (by norm_num)
  have hθpos : 0 < θ := ((Ordinal.omega0_pos.trans_le hωμ).trans hμlt4).trans_le hμθ
  have hVθM : rankSlice M θ ∈ M := hzf.pfa_rSlice_mem hθM
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ := empty_mem_rankSlice hzf hθpos
  have hκ2θ : κ + 2 < θ := by
    have h2 : κ + 1 + 1 < μ :=
      hM.add_one_lt_of_isInnerModelCardinal hωμ hsp.2.1
        (hM.add_one_lt_of_isInnerModelCardinal hωμ hsp.2.1 hκμ)
    rw [add_assoc, one_add_one_eq_two] at h2
    exact (h2.trans hμlt4).trans_le hμθ
  have hκVθ : κ.toZFSet ∈ rankSlice M θ :=
    ord_mem_rankSlice hκ.2.1.1 ((hκμ.trans hμlt4).trans_le hμθ)
  have hVkVθ : rankSlice M κ ∈ rankSlice M θ := by
    have hrk : (rankSlice M κ).rank ≤ κ :=
      ZFSet.subset_vonNeumann.mp fun w hw ↦ (mem_rankSlice_iff.mp hw).1
    have h1θ : κ + 1 < θ := ((add_lt_add_iff_left κ).mpr (by norm_num)).trans hκ2θ
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr ((Order.lt_succ_of_le hrk).trans h1θ),
      hzf.pfa_rSlice_mem hκ.2.1.1⟩
  -- Transfer the characterization `∀ z, z ∈ V_κ ↔ HasRankLt _ κ z` to `ucU.N`.
  have hCharDef : UniformDef IsTransitiveClass.{u} 2 fun C xs ↦
      ∀ z : C, z.val ∈ (xs 1).val ↔ HasRankLt C (xs 0).val z.val :=
    UniformDef.all ((UniformDef.of_mem 0 2).iff (uDef_hasRankLt.relabel ![1, 0]))
  have hCharV : ∀ z : setClass (rankSlice M θ),
      z.val ∈ rankSlice M κ ↔ HasRankLt (setClass (rankSlice M θ)) κ.toZFSet z.val := fun z ↦
    (hasRankLt_iff_mem_rankSlice hM hκ.2.1.1 hκ2θ z.property).symm
  have hCharN : ∀ z : setClass ucU.N,
      z.val ∈ ucU.jApp (rankSlice M κ) ↔ HasRankLt (setClass ucU.N) (ucU.jApp κ.toZFSet) z.val :=
    (ucU.elementary_uniformDef hM hU hVθM hVθtr hempθ hCharDef
      ![⟨κ.toZFSet, hκVθ⟩, ⟨rankSlice M κ, hVkVθ⟩]).mp hCharV
  -- Witness `HasRankLt (setClass ucU.N) (ucU.jApp κ.toZFSet) y` using `T = trcl {y}` and rank map.
  have hyrk : y.rank < μ := hM.rank_lt_innerModelOrdSucc_of_modelCard_trcl_le hμ₂ hyM hyCard
  have hyθ : y ∈ rankSlice M θ :=
    mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr ((hyrk.trans hμlt4).trans_le hμθ), hyM⟩
  have hyN : y ∈ ucU.N := ucU.mem_N_of_trcl_card_le hM hU hθM hθpos hyθ (hyCard.trans hsp.1.le)
  let T := ZFSet.trcl {y}
  have hTM : T ∈ M := hzf.trcl_mem (hrud.singleton_mem hyM)
  have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl {y}
  have hTsub : T ⊆ rankSlice M μ :=
    ZFSet.trcl_subset_of_isTransitive (rankSlice_isTransitive htr μ)
      (fun w hw ↦ ZFSet.mem_singleton.mp hw ▸
        mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hyrk, hyM⟩)
  have hTθ : T ∈ rankSlice M θ := by
    have hTrk : T.rank ≤ μ :=
      ZFSet.subset_vonNeumann.mp fun w hw ↦ (mem_rankSlice_iff.mp (hTsub hw)).1
    have h1θ : μ + 1 < θ := ((add_lt_add_iff_left μ).mpr (by norm_num)).trans_le hμθ
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr ((Order.lt_succ_of_le hTrk).trans h1θ),
      hTM⟩
  have hTcard : M.modelCard (ZFSet.trcl {T}) ≤ μ :=
    hM.modelCard_trcl_singleton_of_isTransitive_le hTM hTtr hωμ hsp.2.1 (hyCard.trans hsp.1.le)
  have hTN : T ∈ ucU.N := ucU.mem_N_of_trcl_card_le hM hU hθM hθpos hTθ hTcard
  obtain ⟨r, hrM, hrpf, hrdom, hrapp⟩ := hzf.exists_rank_func hTM
  have hμMem : μ.toZFSet ∈ ucU.jApp κ.toZFSet := ucU.lam_mem_jApp_kappa hM hU hθM hμθ
  have hjκOrd : (ucU.jApp κ.toZFSet).IsOrdinal :=
    ucU.jApp_isOrdinal hM hU hVθM hVθtr hempθ hκVθ (ZFSet.isOrdinal_toZFSet κ)
  have hrFμ : ZFSet.IsFunc T μ.toZFSet r :=
    ZFSet.isFunc_iff_partialFunc.mpr ⟨hrpf, hrdom, fun b hb ↦ by
      obtain ⟨a, hab⟩ := ZFSet.pfa_mem_ran_i.mp hb
      have haT : a ∈ T := hrdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hab⟩
      have hbEq : b = a.rank.toZFSet := hrpf.2 a b a.rank.toZFSet hab (hrapp a haT)
      exact hbEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp (hTsub haT)).1)⟩
  have hrFjκ : ZFSet.IsFunc T (ucU.jApp κ.toZFSet) r :=
    ⟨fun p hp ↦ by
      obtain ⟨a, haT, b, hbμ, rfl⟩ := ZFSet.mem_prod.mp (hrFμ.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨haT, hjκOrd.isTransitive _ hμMem hbμ⟩, hrFμ.2⟩
  have hrθ : r ∈ rankSlice M θ := by
    have hrrk : r.rank ≤ μ + 2 := ZFSet.subset_vonNeumann.mp fun p hp ↦ by
      obtain ⟨a, haT, b, hbμ, rfl⟩ := ZFSet.mem_prod.mp (hrFμ.1 hp)
      obtain ⟨γ, hγμ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hbμ
      exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hzf (hTsub haT)
        (ord_mem_rankSlice (htr.mem_of_mem hsp.2.1.1 hbμ) hγμ))).1
    have h24 : μ + 2 < θ :=
      ((add_lt_add_iff_left μ).mpr
        (by exact_mod_cast (by decide : 2 < 4))).trans_le hμθ
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hrrk.trans_lt h24), hrM⟩
  have hμCard : M.modelCard (ZFSet.trcl {μ.toZFSet}) ≤ μ :=
    hM.modelCard_trcl_singleton_of_isTransitive_le hsp.2.1.1
      (ZFSet.isOrdinal_toZFSet μ).isTransitive hωμ hsp.2.1 (hM.modelCard_toZFSet_le hsp.2.1.1)
  have hrCard : M.modelCard (ZFSet.trcl {r}) ≤ μ :=
    hM.modelCard_trcl_subset_prod_le hTM hsp.2.1.1 hrM hrFμ.1 hωμ hsp.2.1 hTcard hμCard
  have hrN : r ∈ ucU.N := ucU.mem_N_of_trcl_card_le hM hU hθM hθpos hrθ hrCard
  refine (hCharN ⟨y, hyN⟩).mpr ⟨T, hTN, r, hrN, hTtr,
    ZFSet.subset_trcl {y} (ZFSet.mem_singleton.mpr rfl), hrFjκ, fun a haT b hba ra rb ha hb ↦ ?_⟩
  have hra : ra = a.rank.toZFSet := hrpf.2 a ra a.rank.toZFSet ha (hrapp a haT)
  have hrb : rb = b.rank.toZFSet := hrpf.2 b rb b.rank.toZFSet hb (hrapp b (hTtr a haT hba))
  exact hra ▸ hrb ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem hba)

end RankClosure

end PaperLib.SetTheory
