module

public import PaperLib.SetTheory.IteratedProperForcing.ModelClub
public import PaperLib.SetTheory.IteratedProperForcing.ChainCondition

/-!
# Internal Proper Forcing, Single-Base Transfer, and Poset Isomorphisms

This module develops the structural theory of internal proper forcing (`IsModelProper`) inside
any transitive $\mathrm{ZFC}$ model `M`:

1. **Generic conditions and single-base transfer** (`IsModelGenericCond`, `IsModelProperOn`,
   `properBase`, `IsZFCModel.isModelProperOn_transfer`,
   `IsZFCModel.isModelProper_iff_isModelProperOn_base`): properness on any transitive `H ∈ M`
   reduces via Kueker's continuous club closure operator to properness on the single canonical set
   `properBase M pSet = pSet ∪ powersetM M pSet`.
2. **Poset isomorphisms** (`IsModelPosetIso`, `IsZFCModel.exists_ordPoset_iso`,
   `IsZFCModel.isModelProper_of_iso`): every forcing poset in `M` is isomorphic in `M` to an
   ordinal-domain forcing poset `(γ.toZFSet, leOrd, ∅)` with `γ = M.modelCard pSet`, and
   properness transfers across poset isomorphisms in `M`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFClass

/-! ### 1. Generic Conditions, Single-Base Characterization, and Club Transfer -/

section ProperBase

/-- `(X, P)`-generic condition `q ∈ pSet`: every dense subset `D ∈ X` of `(pSet, leSet)` is
predense below `q` inside `X`. -/
def IsModelGenericCond (pSet leSet X q : ZFSet.{u}) : Prop :=
  ∀ D ∈ X, IsModelDenseSubset pSet leSet D →
    ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
      ∃ d ∈ D, d ∈ X ∧ ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s d ∈ leSet

@[simp]
theorem isModelGenericCond_iff {pSet leSet X q : ZFSet.{u}} :
    IsModelGenericCond pSet leSet X q ↔
      ∀ D ∈ X, IsModelDenseSubset pSet leSet D →
        ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
          ∃ d ∈ D, d ∈ X ∧ ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s d ∈ leSet :=
  Iff.rfl

/-- `(X, P)`-genericity is downward closed in the forcing order. -/
theorem IsModelGenericCond.mono {pSet leSet one X q q' : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hq : q ∈ pSet) (hq' : q' ∈ pSet)
    (hle : ZFSet.pair q' q ∈ leSet) (hgen : IsModelGenericCond pSet leSet X q) :
    IsModelGenericCond pSet leSet X q' := fun D hDX hD r hr hrq' ↦
  hgen D hDX hD r hr (hP.2.2.2.1 r hr q' hq' q hq hrq' hle)

/-- Properness of `(pSet, leSet)` witnessed by an internal club `C ∈ M` on a base set `H`. -/
def IsModelProperOn (M : ZFClass.{u}) (pSet leSet H : ZFSet.{u}) : Prop :=
  ∃ C ∈ M, M.IsModelClub H C ∧
    ∀ X ∈ C, ∀ p ∈ X, p ∈ pSet →
      ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧ IsModelGenericCond pSet leSet X q

@[simp]
theorem isModelProperOn_iff {M : ZFClass.{u}} {pSet leSet H : ZFSet.{u}} :
    M.IsModelProperOn pSet leSet H ↔
      ∃ C ∈ M, M.IsModelClub H C ∧
        ∀ X ∈ C, ∀ p ∈ X, p ∈ pSet →
          ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧ IsModelGenericCond pSet leSet X q :=
  Iff.rfl

/-- Reformulation of `IsModelProper` in terms of `IsModelProperOn`. -/
theorem isModelProper_iff_forall_isModelProperOn {M : ZFClass.{u}}
    {pSet leSet one : ZFSet.{u}} :
    M.IsModelProper pSet leSet one ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        ∀ H ∈ M, H.IsTransitive → pSet ∈ H → leSet ∈ H → one ∈ H →
          M.IsModelProperOn pSet leSet H := by
  simp only [isModelProper_iff, isModelProperOn_iff, isModelClub_iff, isModelGenericCond_iff,
    and_assoc]

/-- Canonical minimal base set `pSet ∪ powersetM M pSet` for internal properness. -/
noncomputable def properBase (M : ZFClass.{u}) (pSet : ZFSet.{u}) : ZFSet.{u} :=
  pSet ∪ M.powersetM pSet

@[simp]
theorem mem_properBase_iff {M : ZFClass.{u}} {pSet z : ZFSet.{u}} :
    z ∈ properBase M pSet ↔ z ∈ pSet ∨ (z ⊆ pSet ∧ z ∈ M) := by
  simp only [properBase, ZFSet.mem_union, mem_powersetM_iff]

theorem IsZFModel.properBase_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {pSet : ZFSet.{u}}
    (hpM : pSet ∈ M) : properBase M pSet ∈ M :=
  hM.isRudimentaryClosed.union_mem hpM (hM.powersetM_mem hpM)

theorem subset_properBase (M : ZFClass.{u}) (pSet : ZFSet.{u}) :
    pSet ⊆ properBase M pSet := fun _ hz ↦ ZFSet.mem_union.mpr (.inl hz)

theorem powersetM_subset_properBase (M : ZFClass.{u}) (pSet : ZFSet.{u}) :
    M.powersetM pSet ⊆ properBase M pSet := fun _ hz ↦ ZFSet.mem_union.mpr (.inr hz)

/-- Subsets in `M` of an `M`-countable set are `M`-countable. -/
theorem IsZFCModel.isModelCountable_subset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B : ZFSet.{u}} (hAM : A ∈ M) (hB : M.IsModelCountable B) (hsub : A ⊆ B) :
    M.IsModelCountable A := by
  rw [hM.isModelCountable_iff_modelCard_le_omega0 hAM]
  exact (hM.modelCard_le_of_subset hAM hB.1 hsub).trans
    ((hM.isModelCountable_iff_modelCard_le_omega0 hB.1).mp hB)

/-- Binary unions of `M`-countable sets are `M`-countable. -/
theorem IsZFCModel.pfa_countable_union {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B : ZFSet.{u}} (hA : M.IsModelCountable A) (hB : M.IsModelCountable B) :
    M.IsModelCountable (A ∪ B) := by
  let hrud := hM.isZFModel.isRudimentaryClosed
  have hUM : A ∪ B ∈ M := hrud.union_mem hA.1 hB.1
  rw [hM.isModelCountable_iff_modelCard_le_omega0 hUM]
  exact hM.modelCard_union_le hA.1 hB.1 le_rfl hM.isInnerModelCardinal_omega0
    ((hM.isModelCountable_iff_modelCard_le_omega0 hA.1).mp hA)
    ((hM.isModelCountable_iff_modelCard_le_omega0 hB.1).mp hB)

/-- The image of an `M`-countable set under a function in `M` is `M`-countable. -/
theorem IsZFCModel.isModelCountable_zfRan_of_isFunc {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B f : ZFSet.{u}} (hA : M.IsModelCountable A) (hfM : f ∈ M)
    (hfFunc : ZFSet.IsFunc A B f) : M.IsModelCountable (ZFSet.pfaRn f) := by
  have hRM : ZFSet.pfaRn f ∈ M := hM.isZFModel.zfRan_mem hfM
  rw [hM.isModelCountable_iff_modelCard_le_omega0 hRM]
  have hfunc : ZFSet.IsFunc A (ZFSet.pfaRn f) f :=
    ⟨fun w hw ↦ by
      obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hw)
      exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.pfa_mem_ran_i.mpr ⟨a, hw⟩⟩, hfFunc.2⟩
  have hsurj : ∀ b ∈ ZFSet.pfaRn f, ∃ a ∈ A, ZFSet.pair a b ∈ f := fun b hb ↦ by
    obtain ⟨a, hab⟩ := ZFSet.pfa_mem_ran_i.mp hb
    exact ⟨a, (ZFSet.pair_mem_prod.mp (hfFunc.1 hab)).1, hab⟩
  exact (hM.modelCard_le_of_surjection hA.1 hRM hfM hfunc hsurj).trans
    ((hM.isModelCountable_iff_modelCard_le_omega0 hA.1).mp hA)

/-- Any set in `M` that injects in `M` into an `M`-countable set is `M`-countable. -/
theorem IsZFCModel.isModelCountable_of_isZFInjection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A B f : ZFSet.{u}} (hAM : A ∈ M) (hB : M.IsModelCountable B) (hfM : f ∈ M)
    (hfInj : ZFSet.IsZFInjection A B f) : M.IsModelCountable A := by
  rw [hM.isModelCountable_iff_modelCard_le_omega0 hAM]
  exact ((hM.modelCard_le_iff_exists_injection hAM hB.1).mpr ⟨f, hfM, hfInj⟩).trans
    ((hM.isModelCountable_iff_modelCard_le_omega0 hB.1).mp hB)

/-- Equality of variable `i` with a constant `c : M` is `ModelDef`. -/
theorem mDef_eq_const {M : ZFClass.{u}} {n : ℕ} (i : Fin n) (c : M) :
    ModelDef M n (fun xs ↦ (xs i).val = c.val) :=
  ModelDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Subtype.ext_iff,
      eq_comm]) <|
    ((ModelDef.of_eq (0 : Fin 2) 1).fix c).relabel (fun _ ↦ i)

private theorem IsZFCModel.sUnion_zfRan_omega_countable {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {B f : ZFSet.{u}} (hfM : f ∈ M) (hfFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet B f)
    (hcnt : ∀ X ∈ B, M.IsModelCountable X) :
    M.IsModelCountable (ZFSet.sUnion (ZFSet.pfaRn f)) := by
  have hωcnt : M.IsModelCountable Ordinal.omega0.toZFSet :=
    ⟨hM.isZFModel.pfa_omega0_mem, ZFSet.zfId Ordinal.omega0.toZFSet,
      hM.isZFModel.pfaId_mem hM.isZFModel.pfa_omega0_mem,
      (ZFSet.zfId_isZFBijection _).isZFInjection⟩
  refine hM.pfa_countable_sUnion
    (hM.isModelCountable_zfRan_of_isFunc hωcnt hfM hfFunc) (fun X hX ↦ ?_)
  obtain ⟨n, hnX⟩ := ZFSet.pfa_mem_ran_i.mp hX
  exact hcnt X (ZFSet.pair_mem_prod.mp (hfFunc.1 hnX)).2

/-- Internal helper: given a monotone `ω`-sequence `f : ω → powersetM M H₂` in `M` and a definable
monotone operation `φ : powersetM M H₂ → powersetM M H₁` in `M`, builds the mapped sequence
`f₁ : ω → powersetM M H₁` in `M` with `f₁(n) = φ(f(n))`. -/
private theorem IsZFCModel.exists_mapped_omega_seq {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H₁ H₂ f : ZFSet.{u}} (hH₁M : H₁ ∈ M) (hfM : f ∈ M)
    (hfFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetM H₂) f)
    (hfMono : ∀ m n : ℕ, m ≤ n → ∀ X₁ X₂,
      ZFSet.pair (m : Ordinal.{u}).toZFSet X₁ ∈ f →
      ZFSet.pair (n : Ordinal.{u}).toZFSet X₂ ∈ f → X₁ ⊆ X₂)
    {φ : ZFSet.{u} → ZFSet.{u}}
    (hφMem : ∀ X ∈ M, X ⊆ H₂ → φ X ∈ M ∧ φ X ⊆ H₁)
    (hφMono : ∀ X₁ ∈ M, ∀ X₂ ∈ M, X₁ ⊆ H₂ → X₂ ⊆ H₂ → X₁ ⊆ X₂ → φ X₁ ⊆ φ X₂)
    (hφDef : ModelDef M 2 (fun xs ↦ (xs 0).val ⊆ H₂ ∧ (xs 1).val = φ (xs 0).val)) :
    ∃ f₁ ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetM H₁) f₁ ∧
      (∀ m n : ℕ, m ≤ n → ∀ A₁ A₂,
        ZFSet.pair (m : Ordinal.{u}).toZFSet A₁ ∈ f₁ →
        ZFSet.pair (n : Ordinal.{u}).toZFSet A₂ ∈ f₁ → A₁ ⊆ A₂) ∧
      ∀ n : ℕ, ∀ X A, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f →
        (ZFSet.pair (n : Ordinal.{u}).toZFSet A ∈ f₁ ↔ A = φ X) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let om := Ordinal.omega0.toZFSet
  let PH₁ := M.powersetM H₁
  have homM : om ∈ M := hzf.pfa_omega0_mem
  have hPH₁M : PH₁ ∈ M := hzf.powersetM_mem hH₁M
  let f₁ := (om.prod PH₁).sep fun w ↦
    ∃ k ∈ om, ∃ A ∈ PH₁, w = ZFSet.pair k A ∧
      ∃ X, ZFSet.pair k X ∈ f ∧ X ⊆ H₂ ∧ A = φ X
  have hf₁M : f₁ ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨k, hk, A, hA, hw, X, hkX, hXH₂, hAφ⟩
        exact ⟨⟨k, htr.mem_of_mem homM hk⟩, hk, ⟨A, htr.mem_of_mem hPH₁M hA⟩, hA, hw,
          ⟨X, pfa_pairR_mem htr (htr.mem_of_mem hfM hkX)⟩, hkX, hXH₂, hAφ⟩
      · rintro ⟨k, hk, A, hA, hw, X, hkX, hXH₂, hAφ⟩
        exact ⟨k.val, hk, A.val, hA, hw, X.val, hkX, hXH₂, hAφ⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨om, homM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨PH₁, hPH₁M⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨f, hfM⟩ 2 0).and (hφDef.relabel ![0, 1])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem homM hPH₁M)
  have hf₁Pair : ∀ k A, ZFSet.pair k A ∈ f₁ ↔
      k ∈ om ∧ ∃ X, ZFSet.pair k X ∈ f ∧ A = φ X := fun k A ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hk, _⟩, k', _, A', _, hEq, X, hkX, _, hAφ⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨hk, X, hkX, hAφ⟩
    · rintro ⟨hk, X, hkX, rfl⟩
      have hXPH₂ := (ZFSet.pair_mem_prod.mp (hfFunc.1 hkX)).2
      obtain ⟨hXH₂, hXM⟩ := mem_powersetM_iff.mp hXPH₂
      obtain ⟨hφM, hφSub⟩ := hφMem X hXM hXH₂
      have hφPH₁ : φ X ∈ PH₁ := mem_powersetM_iff.mpr ⟨hφSub, hφM⟩
      exact ⟨⟨hk, hφPH₁⟩, k, hk, φ X, hφPH₁, rfl, X, hkX, hXH₂, rfl⟩
  have hf₁Func : ZFSet.IsFunc om PH₁ f₁ :=
    ⟨ZFSet.sep_subset, fun k hk ↦ by
      obtain ⟨X, hkX, hXuniq⟩ := hfFunc.2 k hk
      refine ⟨φ X, (hf₁Pair k (φ X)).mpr ⟨hk, X, hkX, rfl⟩, fun A hA ↦ ?_⟩
      obtain ⟨_, X', hkX', rfl⟩ := (hf₁Pair k A).mp hA
      rw [hXuniq X' hkX']⟩
  refine ⟨f₁, hf₁M, hf₁Func, fun m n hmn A₁ A₂ h1 h2 ↦ ?_, fun n X A hnX ↦ ?_⟩
  · obtain ⟨_, X₁, hmX₁, rfl⟩ := (hf₁Pair _ A₁).mp h1
    obtain ⟨_, X₂, hnX₂, rfl⟩ := (hf₁Pair _ A₂).mp h2
    obtain ⟨hX₁H₂, hX₁M⟩ := mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hmX₁)).2
    obtain ⟨hX₂H₂, hX₂M⟩ := mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hnX₂)).2
    exact hφMono X₁ hX₁M X₂ hX₂M hX₁H₂ hX₂H₂ (hfMono m n hmn X₁ X₂ hmX₁ hnX₂)
  · have hn : (n : Ordinal.{u}).toZFSet ∈ om :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    rw [hf₁Pair]
    constructor
    · rintro ⟨_, X', hnX', rfl⟩
      rw [hfFunc.isZFPartialFunc.2 _ X' X hnX' hnX]
    · rintro rfl
      exact ⟨hn, X, hnX, rfl⟩

/-- Builds a monotone `ω`-iteration of an inflationary countable-preserving definable step function
on `H₂`, returning the sequence `seq : ω → powersetM M H₂` and its countable union `U ⊆ H₂`. -/
theorem IsZFCModel.exists_omega_iter_union {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H₂ Y : ZFSet.{u}} (hYM : Y ∈ M) (hYH₂ : Y ⊆ H₂)
    (hYcnt : M.IsModelCountable Y) {step : ZFSet.{u} → ZFSet.{u}}
    (hstepMem : ∀ Z ∈ M, step Z ∈ M)
    (hstepDef : ModelDef M 2 (fun xs ↦ (xs 1).val = step (xs 0).val))
    (hstepSub : ∀ Z ∈ M, Z ⊆ step Z)
    (hstepKeep : ∀ Z ∈ M, Z ⊆ H₂ → M.IsModelCountable Z →
      step Z ⊆ H₂ ∧ M.IsModelCountable (step Z)) :
    ∃ seq U : ZFSet.{u}, seq ∈ M ∧ U ∈ M ∧
      ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetM H₂) seq ∧
      (∀ m n : ℕ, m ≤ n → ∀ X₁ X₂,
        ZFSet.pair (m : Ordinal.{u}).toZFSet X₁ ∈ seq →
        ZFSet.pair (n : Ordinal.{u}).toZFSet X₂ ∈ seq → X₁ ⊆ X₂) ∧
      U = H₂.sep (fun z ↦ ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ seq ∧ z ∈ X) ∧
      U ⊆ H₂ ∧ Y ⊆ U ∧ M.IsModelCountable U ∧
      ∀ n : ℕ, ∀ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ seq → step X ⊆ U := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨seq, hseqM, hseqPF, hseqDom, hseq0, hseqStep⟩ :=
    hzf.exists_nat_rec hYM (S := fun x y : M ↦ y.val = step x.val) hstepDef
      (fun x ↦ ⟨⟨step x.val, hstepMem x.val x.property⟩, rfl, fun y hy ↦ Subtype.ext hy⟩)
  let seqAt : ℕ → ZFSet.{u} := fun n ↦ ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet
  have hseqAtPair : ∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet (seqAt n) ∈ seq := fun n ↦
    ZFSet.pair_zfApp_mem
      (hseqDom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
  have hseqAt0 : seqAt 0 = Y := hseqPF.2 _ _ _ (hseqAtPair 0) hseq0
  have hseqAtSucc : ∀ n : ℕ, seqAt (n + 1) = step (seqAt n) := fun n ↦
    hseqStep n ⟨seqAt n, pfa_pairR_mem htr (htr.mem_of_mem hseqM (hseqAtPair n))⟩
      ⟨seqAt (n + 1), pfa_pairR_mem htr (htr.mem_of_mem hseqM (hseqAtPair (n + 1)))⟩
      (hseqAtPair n) (hseqAtPair (n + 1))
  have hseqProps : ∀ n : ℕ,
      seqAt n ∈ M ∧ seqAt n ⊆ H₂ ∧ M.IsModelCountable (seqAt n) := by
    intro n; induction n with
    | zero => rw [hseqAt0]; exact ⟨hYM, hYH₂, hYcnt⟩
    | succ k ih =>
      obtain ⟨hkM, hkH₂, hkcnt⟩ := ih
      rw [hseqAtSucc k]
      obtain ⟨hsub, hcnt⟩ := hstepKeep (seqAt k) hkM hkH₂ hkcnt
      exact ⟨hstepMem _ hkM, hsub, hcnt⟩
  have hseqMono : ∀ m n : ℕ, m ≤ n → seqAt m ⊆ seqAt n := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ h ↦ h
    | step _ ih =>
      intro z hz
      rw [hseqAtSucc]
      exact hstepSub _ (hseqProps _).1 (ih hz)
  let PH₂ := M.powersetM H₂
  have hseqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet PH₂ seq :=
    ⟨fun w hw ↦ by
      obtain ⟨k, Z, rfl⟩ := hseqPF.1 w hw
      have hk : k ∈ Ordinal.omega0.toZFSet :=
        hseqDom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨Z, hw⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      rw [hseqPF.2 _ _ _ hw (hseqAtPair n)]
      exact ZFSet.pair_mem_prod.mpr
        ⟨hk, mem_powersetM_iff.mpr ⟨(hseqProps n).2.1, (hseqProps n).1⟩⟩,
     fun k hk ↦ by
      obtain ⟨Z, hkZ⟩ := ZFSet.pfa_mem_dom_i.mp (hseqDom.symm ▸ hk)
      exact ⟨Z, hkZ, fun Z' hkZ' ↦ hseqPF.2 k Z' Z hkZ' hkZ⟩⟩
  have hseqMonoF : ∀ m n : ℕ, m ≤ n → ∀ X₁ X₂,
      ZFSet.pair (m : Ordinal.{u}).toZFSet X₁ ∈ seq →
      ZFSet.pair (n : Ordinal.{u}).toZFSet X₂ ∈ seq → X₁ ⊆ X₂ := by
    intro m n hmn X₁ X₂ h1 h2
    rw [hseqPF.2 _ _ _ h1 (hseqAtPair m), hseqPF.2 _ _ _ h2 (hseqAtPair n)]
    exact hseqMono m n hmn
  let U := H₂.sep fun z ↦
    ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ seq ∧ z ∈ X
  have hUeq : U = ZFSet.sUnion (ZFSet.pfaRn seq) := by
    ext z; rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨_, n, X, hnX, hzX⟩
      exact ⟨X, ZFSet.pfa_mem_ran_i.mpr ⟨_, hnX⟩, hzX⟩
    · rintro ⟨X, hXran, hzX⟩
      obtain ⟨k, hkX⟩ := ZFSet.pfa_mem_ran_i.mp hXran
      obtain ⟨α, hα, rfl⟩ :=
        Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hseqFunc.1 hkX)).1
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      exact ⟨(mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hseqFunc.1 hkX)).2).1 hzX,
        n, X, hkX, hzX⟩
  have hUM : U ∈ M := hUeq ▸ hrud.sUnion_mem (hzf.zfRan_mem hseqM)
  have hUcnt : M.IsModelCountable U := by
    rw [hUeq]
    have hωcnt : M.IsModelCountable Ordinal.omega0.toZFSet :=
      ⟨hzf.pfa_omega0_mem, ZFSet.zfId Ordinal.omega0.toZFSet,
        hzf.pfaId_mem hzf.pfa_omega0_mem, (ZFSet.zfId_isZFBijection _).isZFInjection⟩
    refine hM.pfa_countable_sUnion
      (hM.isModelCountable_zfRan_of_isFunc hωcnt hseqM hseqFunc) (fun X hX ↦ ?_)
    obtain ⟨k, hkX⟩ := ZFSet.pfa_mem_ran_i.mp hX
    obtain ⟨α, hα, rfl⟩ :=
      Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hseqFunc.1 hkX)).1
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    rw [hseqPF.2 _ _ _ hkX (hseqAtPair n)]
    exact (hseqProps n).2.2
  refine ⟨seq, U, hseqM, hUM, hseqFunc, hseqMonoF, rfl, ZFSet.sep_subset,
    fun z hzY ↦ ZFSet.mem_sep.mpr ⟨hYH₂ hzY, 0, Y, hseq0, hzY⟩, hUcnt, fun n X hnX z hz ↦ ?_⟩
  have hXEq : X = seqAt n := hseqPF.2 _ _ _ hnX (hseqAtPair n)
  have hzNext : z ∈ seqAt (n + 1) := by rw [hseqAtSucc n, ← hXEq]; exact hz
  exact ZFSet.mem_sep.mpr ⟨(hseqProps (n + 1)).2.1 hzNext, n + 1, seqAt (n + 1),
    hseqAtPair (n + 1), hzNext⟩

/-- Internal helper: `X ∩ H₁` is `ModelDef M 2` definable. -/
private theorem mDef_eq_inter_const {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {H₁ : ZFSet.{u}} (hH₁M : H₁ ∈ M) :
    ModelDef M 2 (fun xs ↦ (xs 1).val = (xs 0).val ∩ H₁) :=
  ModelDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hEq z
      rw [hEq, ZFSet.mem_inter]
    · intro hiff
      ext z
      rw [ZFSet.mem_inter]
      exact ⟨fun hz ↦ (hiff ⟨z, htr.mem_of_mem (xs 1).property hz⟩).mp hz,
        fun ⟨hz0, hz1⟩ ↦ (hiff ⟨z, htr.mem_of_mem (xs 0).property hz0⟩).mpr ⟨hz0, hz1⟩⟩) <|
    ModelDef.all <| (ModelDef.of_mem 0 2).iff
      ((ModelDef.of_mem 0 1).and (ModelDef.of_mem_const 0 ⟨H₁, hH₁M⟩))

/-- General club-transfer theorem for internal properness: `IsModelProperOn` transfers from any
base `H₁ ∈ M` containing `pSet` and `powersetM M pSet` to any base `H₂ ∈ M` containing `pSet`
(no transitivity needed on `H₁` or `H₂`). -/
theorem IsZFCModel.isModelProperOn_transfer {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet H₁ H₂ : ZFSet.{u}} (hpM : pSet ∈ M) (hH₁M : H₁ ∈ M) (hH₂M : H₂ ∈ M)
    (hpH₁ : pSet ⊆ H₁) (hpowH₁ : M.powersetM pSet ⊆ H₁) (hpH₂ : pSet ⊆ H₂)
    (hProp₁ : M.IsModelProperOn pSet leSet H₁) :
    M.IsModelProperOn pSet leSet H₂ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨C₁, hC₁M, hC₁, hgen₁⟩ := hProp₁
  obtain ⟨g₁, hg₁M, hg₁Func, hg₁Self, hg₁Mono⟩ :=
    hM.exists_monotone_club_selector hH₁M hC₁M hC₁
  obtain ⟨cl₁, hcl₁_mem, hcl₁_club, hcl₁_mono, hcl₁_cont, hcl₁_def⟩ :=
    hM.exists_clubClosure_op hH₁M hC₁M hg₁M hC₁ hg₁Func hg₁Self hg₁Mono
  let PH₂ := M.powersetM H₂
  have hPH₂M : PH₂ ∈ M := hzf.powersetM_mem hH₂M
  have hInterDef : ModelDef M 2 (fun xs ↦ (xs 1).val = (xs 0).val ∩ H₁) :=
    mDef_eq_inter_const htr hH₁M
  let C₂ := PH₂.sep fun X ↦ M.IsModelCountable X ∧ cl₁ (X ∩ H₁) ∩ pSet ⊆ X
  have hC₂M : C₂ ∈ M := by
    have hClosedDef : ModelDef M 1 (fun xs ↦ cl₁ ((xs 0).val ∩ H₁) ∩ pSet ⊆ (xs 0).val) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro hsub
          have hAM : (xs 0).val ∩ H₁ ∈ M := hrud.inter_mem (xs 0).property hH₁M
          have hAsub : (xs 0).val ∩ H₁ ⊆ H₁ := fun _ hz ↦ (ZFSet.mem_inter.mp hz).2
          have hBM : cl₁ ((xs 0).val ∩ H₁) ∈ M := (hcl₁_mem _ hAM hAsub).1
          exact ⟨⟨_, hAM⟩, rfl, ⟨_, hBM⟩, ⟨hAsub, rfl⟩,
            fun z hzB hzp ↦ hsub (ZFSet.mem_inter.mpr ⟨hzB, hzp⟩)⟩
        · rintro ⟨A, hAEq, B, ⟨_, hBEq⟩, hsub⟩ z hz
          obtain ⟨hzB, hzp⟩ := ZFSet.mem_inter.mp hz
          rw [← hAEq, ← hBEq] at hzB
          exact hsub ⟨z, htr.mem_of_mem B.property hzB⟩ hzB hzp) <|
        ModelDef.ex <| (hInterDef.relabel ![1, 0]).and <|
        ModelDef.ex <| (hcl₁_def.relabel ![1, 0]).and <|
        ModelDef.all ((ModelDef.of_mem 0 1).imp
          ((ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).imp (ModelDef.of_mem 0 3)))
    exact ((uDef_isModelCountable.toModelDef hzf).and hClosedDef).sep_mem
      htr hzf.satisfiesComprehension hPH₂M
  have hC₂_mem : ∀ X, X ∈ C₂ ↔
      X ⊆ H₂ ∧ X ∈ M ∧ M.IsModelCountable X ∧ cl₁ (X ∩ H₁) ∩ pSet ⊆ X := fun X ↦ by
    rw [ZFSet.mem_sep, mem_powersetM_iff]; tauto
  have hInterMapDef : ModelDef M 2 (fun xs ↦ (xs 0).val ⊆ H₂ ∧ (xs 1).val = (xs 0).val ∩ H₁) :=
    (((uDef_sub.toModelDef htr).relabel ![1, 0]).fix ⟨H₂, hH₂M⟩ |>.relabel ![0]).and hInterDef
  have hInterMapMem : ∀ X ∈ M, X ⊆ H₂ → X ∩ H₁ ∈ M ∧ X ∩ H₁ ⊆ H₁ := fun X hXM _ ↦
    ⟨hrud.inter_mem hXM hH₁M, fun _ hz ↦ (ZFSet.mem_inter.mp hz).2⟩
  have hInterMapMono : ∀ X₁ ∈ M, ∀ X₂ ∈ M, X₁ ⊆ H₂ → X₂ ⊆ H₂ → X₁ ⊆ X₂ →
      X₁ ∩ H₁ ⊆ X₂ ∩ H₁ := fun _ _ _ _ _ _ hsub _ hz ↦
    let ⟨h1, h2⟩ := ZFSet.mem_inter.mp hz
    ZFSet.mem_inter.mpr ⟨hsub h1, h2⟩
  have hcont_inter : ∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet PH₂ f →
      (∀ m n : ℕ, m ≤ n → ∀ X₁ X₂,
        ZFSet.pair (m : Ordinal.{u}).toZFSet X₁ ∈ f →
        ZFSet.pair (n : Ordinal.{u}).toZFSet X₂ ∈ f → X₁ ⊆ X₂) →
      let U := H₂.sep fun z ↦
        ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X
      ∀ z ∈ cl₁ (U ∩ H₁) ∩ pSet,
        ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧
          z ∈ cl₁ (X ∩ H₁) ∩ pSet := by
    intro f hfM hfFunc hfMono U z hz
    obtain ⟨f₁, hf₁M, hf₁Func, hf₁Mono, hf₁Spec⟩ :=
      hM.exists_mapped_omega_seq hH₁M hfM hfFunc hfMono hInterMapMem hInterMapMono hInterMapDef
    have hUinter : U ∩ H₁ = H₁.sep fun w ↦
        ∃ n : ℕ, ∃ A, ZFSet.pair (n : Ordinal.{u}).toZFSet A ∈ f₁ ∧ w ∈ A := by
      ext w
      simp only [U, ZFSet.mem_inter, ZFSet.mem_sep]
      constructor
      · rintro ⟨⟨_, n, X, hnX, hwX⟩, hwH₁⟩
        exact ⟨hwH₁, n, X ∩ H₁, (hf₁Spec n X (X ∩ H₁) hnX).mpr rfl,
          ZFSet.mem_inter.mpr ⟨hwX, hwH₁⟩⟩
      · rintro ⟨hwH₁, n, A, hnA, hwA⟩
        have hn : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
        obtain ⟨X, hnX, _⟩ := hfFunc.2 _ hn
        have hAEq : A = X ∩ H₁ := (hf₁Spec n X A hnX).mp hnA
        have hXH₂ : X ⊆ H₂ := (mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hnX)).2).1
        have hwX : w ∈ X := (ZFSet.mem_inter.mp (hAEq ▸ hwA)).1
        exact ⟨⟨hXH₂ hwX, n, X, hnX, hwX⟩, hwH₁⟩
    obtain ⟨hzcl, hzp⟩ := ZFSet.mem_inter.mp hz
    rw [hUinter, hcl₁_cont f₁ hf₁M hf₁Func hf₁Mono] at hzcl
    obtain ⟨_, n, A, hnA, hzclA⟩ := ZFSet.mem_sep.mp hzcl
    have hn : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    obtain ⟨X, hnX, _⟩ := hfFunc.2 _ hn
    have hAEq : A = X ∩ H₁ := (hf₁Spec n X A hnX).mp hnA
    exact ⟨n, X, hnX, ZFSet.mem_inter.mpr ⟨hAEq ▸ hzclA, hzp⟩⟩
  refine ⟨C₂, hC₂M, ⟨fun X hX ↦ ?_, fun Y hYM hYH₂ hYcnt ↦ ?_, fun f hfM hfFunc hfMono ↦ ?_⟩,
    fun X hX p hpX hpP ↦ ?_⟩
  · obtain ⟨hXH₂, _, hXcnt, _⟩ := (hC₂_mem X).mp hX
    exact ⟨hXH₂, hXcnt⟩
  · let step : ZFSet.{u} → ZFSet.{u} := fun Z ↦ Z ∪ (cl₁ (Z ∩ H₁) ∩ pSet)
    have hstepMem : ∀ Z ∈ M, step Z ∈ M := fun Z hZM ↦
      hrud.union_mem hZM (hrud.inter_mem
        (hcl₁_mem (Z ∩ H₁) (hrud.inter_mem hZM hH₁M) (fun _ h ↦ (ZFSet.mem_inter.mp h).2)).1 hpM)
    have hstepDef : ModelDef M 2 (fun xs ↦ (xs 1).val = step (xs 0).val) :=
      ModelDef.congr (fun xs ↦ by
        simp only [step, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        constructor
        · intro hEq
          have hAM : (xs 0).val ∩ H₁ ∈ M := hrud.inter_mem (xs 0).property hH₁M
          have hAsub : (xs 0).val ∩ H₁ ⊆ H₁ := fun _ h ↦ (ZFSet.mem_inter.mp h).2
          have hBM : cl₁ ((xs 0).val ∩ H₁) ∈ M := (hcl₁_mem _ hAM hAsub).1
          exact ⟨⟨_, hAM⟩, rfl, ⟨_, hBM⟩, ⟨hAsub, rfl⟩, fun z ↦ by
            rw [hEq, ZFSet.mem_union, ZFSet.mem_inter]⟩
        · rintro ⟨A, hAEq, B, ⟨_, hBEq⟩, hiff⟩
          ext z
          rw [ZFSet.mem_union, ZFSet.mem_inter, ← hAEq, ← hBEq]
          exact ⟨fun hz ↦ (hiff ⟨z, htr.mem_of_mem (xs 1).property hz⟩).mp hz,
            fun hz ↦ (hiff ⟨z, hz.elim (htr.mem_of_mem (xs 0).property)
              (fun h ↦ htr.mem_of_mem B.property h.1)⟩).mpr hz⟩) <|
        ModelDef.ex <| (hInterDef.relabel ![1, 0]).and <|
        ModelDef.ex <| (hcl₁_def.relabel ![1, 0]).and <|
        ModelDef.all <| (ModelDef.of_mem 0 4).iff <|
          (ModelDef.of_mem 0 3).or ((ModelDef.of_mem 0 1).and (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩))
    have hstepKeep : ∀ Z ∈ M, Z ⊆ H₂ → M.IsModelCountable Z →
        step Z ⊆ H₂ ∧ M.IsModelCountable (step Z) := fun Z hZM hZH₂ hZcnt ↦ by
      have hAiM : Z ∩ H₁ ∈ M := hrud.inter_mem hZM hH₁M
      have hAiSub : Z ∩ H₁ ⊆ H₁ := fun _ h ↦ (ZFSet.mem_inter.mp h).2
      have hAicnt : M.IsModelCountable (Z ∩ H₁) :=
        hM.isModelCountable_subset hAiM hZcnt (fun _ h ↦ (ZFSet.mem_inter.mp h).1)
      have hclCnt : M.IsModelCountable (cl₁ (Z ∩ H₁)) :=
        (hC₁.1 _ (hcl₁_club _ hAiM hAiSub hAicnt)).2
      have hpartCnt : M.IsModelCountable (cl₁ (Z ∩ H₁) ∩ pSet) :=
        hM.isModelCountable_subset (hrud.inter_mem hclCnt.1 hpM) hclCnt
          (fun _ h ↦ (ZFSet.mem_inter.mp h).1)
      exact ⟨fun z hz ↦ (ZFSet.mem_union.mp hz).elim (fun h ↦ hZH₂ h)
          (fun h ↦ hpH₂ (ZFSet.mem_inter.mp h).2),
        hM.pfa_countable_union hZcnt hpartCnt⟩
    obtain ⟨seq, U, hseqM, hUM, hseqFunc, hseqMonoF, hUdef, hUH₂, hYU, hUcnt, hStepSubU⟩ :=
      hM.exists_omega_iter_union hYM hYH₂ hYcnt hstepMem hstepDef
        (fun _ _ _ hz ↦ ZFSet.mem_union.mpr (.inl hz)) hstepKeep
    refine ⟨U, (hC₂_mem U).mpr ⟨hUH₂, hUM, hUcnt, fun z hz ↦ ?_⟩, hYU⟩
    rw [hUdef] at hz
    obtain ⟨n, X, hnX, hzcl⟩ := hcont_inter seq hseqM hseqFunc hseqMonoF z hz
    exact hStepSubU n X hnX (ZFSet.mem_union.mpr (.inr hzcl))
  · have hfFuncPH₂ : ZFSet.IsFunc Ordinal.omega0.toZFSet PH₂ f :=
      ⟨fun w hw ↦ by
        obtain ⟨k, hk, X, hXC₂, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨hk, (ZFSet.mem_sep.mp hXC₂).1⟩, hfFunc.2⟩
    let U := H₂.sep fun z ↦
      ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X
    have hUeq : U = ZFSet.sUnion (ZFSet.pfaRn f) := by
      ext z; rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
      constructor
      · rintro ⟨_, n, X, hnX, hzX⟩
        exact ⟨X, ZFSet.pfa_mem_ran_i.mpr ⟨_, hnX⟩, hzX⟩
      · rintro ⟨X, hXran, hzX⟩
        obtain ⟨k, hkX⟩ := ZFSet.pfa_mem_ran_i.mp hXran
        obtain ⟨α, hα, rfl⟩ :=
          Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hkX)).1
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact ⟨((hC₂_mem X).mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hkX)).2).1 hzX,
          n, X, hkX, hzX⟩
    have hUM : U ∈ M := hUeq ▸ hrud.sUnion_mem (hzf.zfRan_mem hfM)
    have hUcnt : M.IsModelCountable U := hUeq ▸
      hM.sUnion_zfRan_omega_countable hfM hfFunc (fun X hXC₂ ↦ ((hC₂_mem X).mp hXC₂).2.2.1)
    refine (hC₂_mem U).mpr ⟨ZFSet.sep_subset, hUM, hUcnt, fun z hz ↦ ?_⟩
    obtain ⟨n, X, hnX, hzcl⟩ := hcont_inter f hfM hfFuncPH₂ hfMono z hz
    have hXC₂ : X ∈ C₂ := (ZFSet.pair_mem_prod.mp (hfFunc.1 hnX)).2
    have hzX : z ∈ X := ((hC₂_mem X).mp hXC₂).2.2.2 hzcl
    exact ZFSet.mem_sep.mpr ⟨((hC₂_mem X).mp hXC₂).1 hzX, n, X, hnX, hzX⟩
  · obtain ⟨_, hXM, hXcnt, hXclosed⟩ := (hC₂_mem X).mp hX
    have hAiM : X ∩ H₁ ∈ M := hrud.inter_mem hXM hH₁M
    have hAiSub : X ∩ H₁ ⊆ H₁ := fun _ h ↦ (ZFSet.mem_inter.mp h).2
    have hAicnt : M.IsModelCountable (X ∩ H₁) :=
      hM.isModelCountable_subset hAiM hXcnt (fun _ h ↦ (ZFSet.mem_inter.mp h).1)
    let X₁ := cl₁ (X ∩ H₁)
    have hX₁C₁ : X₁ ∈ C₁ := hcl₁_club _ hAiM hAiSub hAicnt
    have hAiSubX₁ : X ∩ H₁ ⊆ X₁ := (hcl₁_mem _ hAiM hAiSub).2.1
    have hpX₁ : p ∈ X₁ := hAiSubX₁ (ZFSet.mem_inter.mpr ⟨hpX, hpH₁ hpP⟩)
    obtain ⟨q, hqP, hqp, hgenX₁⟩ := hgen₁ X₁ hX₁C₁ p hpX₁ hpP
    refine ⟨q, hqP, hqp, fun D hDX hD r hr hrq ↦ ?_⟩
    have hDM : D ∈ M := htr.mem_of_mem hXM hDX
    have hDH₁ : D ∈ H₁ := hpowH₁ (mem_powersetM_iff.mpr ⟨hD.1, hDM⟩)
    have hDX₁ : D ∈ X₁ := hAiSubX₁ (ZFSet.mem_inter.mpr ⟨hDX, hDH₁⟩)
    obtain ⟨d, hdD, hdX₁, s, hsP, hsr, hsd⟩ := hgenX₁ D hDX₁ hD r hr hrq
    exact ⟨d, hdD, hXclosed (ZFSet.mem_inter.mpr ⟨hdX₁, hD.1 hdD⟩), s, hsP, hsr, hsd⟩

/-- Single-base characterization of internal properness: `M.IsModelProper pSet leSet one` is
equivalent to `IsModelProperOn` on the single canonical set `properBase M pSet`. -/
theorem IsZFCModel.isModelProper_iff_isModelProperOn_base {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} :
    M.IsModelProper pSet leSet one ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        M.IsModelProperOn pSet leSet (properBase M pSet) := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  rw [isModelProper_iff_forall_isModelProperOn]
  constructor
  · rintro ⟨hP, hpM, hleM, honeM, hAll⟩
    refine ⟨hP, hpM, hleM, honeM, ?_⟩
    let S : ZFSet.{u} := insert pSet (insert leSet (insert one {M.powersetM pSet}))
    have hSM : S ∈ M :=
      hrud.insert_mem hpM (hrud.insert_mem hleM
        (hrud.insert_mem honeM (hrud.singleton_mem (hzf.powersetM_mem hpM))))
    let H := ZFSet.trcl S
    have hHM : H ∈ M := hzf.trcl_mem hSM
    have hHtr : H.IsTransitive := ZFSet.isTransitive_trcl S
    have hpH : pSet ∈ H := ZFSet.subset_trcl S (ZFSet.mem_insert_iff.mpr (.inl rfl))
    have hleH : leSet ∈ H :=
      ZFSet.subset_trcl S (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_insert_iff.mpr (.inl rfl))))
    have honeH : one ∈ H := ZFSet.subset_trcl S (ZFSet.mem_insert_iff.mpr
      (.inr (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_insert_iff.mpr (.inl rfl))))))
    have hpowH : M.powersetM pSet ∈ H := ZFSet.subset_trcl S (ZFSet.mem_insert_iff.mpr
      (.inr (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_insert_iff.mpr
        (.inr (ZFSet.mem_singleton.mpr rfl)))))))
    exact hM.isModelProperOn_transfer hpM hHM (hzf.properBase_mem hpM)
      (hHtr pSet hpH) (hHtr (M.powersetM pSet) hpowH)
      (subset_properBase M pSet) (hAll H hHM hHtr hpH hleH honeH)
  · rintro ⟨hP, hpM, hleM, honeM, hBase⟩
    refine ⟨hP, hpM, hleM, honeM, fun H hHM hHtr hpH _ _ ↦ ?_⟩
    exact hM.isModelProperOn_transfer hpM (hzf.properBase_mem hpM) hHM
      (subset_properBase M pSet) (powersetM_subset_properBase M pSet)
      (hHtr pSet hpH) hBase

end ProperBase

/-! ### 2. Poset Isomorphisms and Properness Transfer -/

section PosetIso

/-- Internal forcing-poset isomorphism `e : (p₁, le₁, one₁) ≃ (p₂, le₂, one₂)`. -/
def IsModelPosetIso (p₁ le₁ one₁ p₂ le₂ one₂ e : ZFSet.{u}) : Prop :=
  ZFSet.IsZFBijection p₁ p₂ e ∧
  ZFSet.pair one₁ one₂ ∈ e ∧
  ∀ a ∈ p₁, ∀ b ∈ p₁, ∀ a' b',
    ZFSet.pair a a' ∈ e → ZFSet.pair b b' ∈ e →
      (ZFSet.pair a b ∈ le₁ ↔ ZFSet.pair a' b' ∈ le₂)

@[simp]
theorem isModelPosetIso_iff {p₁ le₁ one₁ p₂ le₂ one₂ e : ZFSet.{u}} :
    IsModelPosetIso p₁ le₁ one₁ p₂ le₂ one₂ e ↔
      ZFSet.IsZFBijection p₁ p₂ e ∧
      ZFSet.pair one₁ one₂ ∈ e ∧
      ∀ a ∈ p₁, ∀ b ∈ p₁, ∀ a' b',
        ZFSet.pair a a' ∈ e → ZFSet.pair b b' ∈ e →
          (ZFSet.pair a b ∈ le₁ ↔ ZFSet.pair a' b' ∈ le₂) :=
  Iff.rfl

/-- Every forcing poset `(pSet, leSet, one)` in `M` is isomorphic in `M` to an ordinal-domain
forcing poset `(γ.toZFSet, leOrd, ∅)` with `γ = M.modelCard pSet`. -/
theorem IsZFCModel.exists_ordPoset_iso {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) :
    let γ := M.modelCard pSet
    ∃ leOrd e : ZFSet.{u}, leOrd ∈ M ∧ e ∈ M ∧
      ZFSet.IsZFForcingPoset γ.toZFSet leOrd ∅ ∧
      IsModelPosetIso pSet leSet one γ.toZFSet leOrd ∅ e := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let γ := M.modelCard pSet
  have hγM : γ.toZFSet ∈ M := (hM.isInnerModelCardinal_modelCard hpM).1
  obtain ⟨e₀, he₀M, he₀Bij⟩ := hM.exists_bijection_modelCard hpM
  have honeM : one ∈ M := htr.mem_of_mem hpM hP.1
  obtain ⟨α₀, hα₀γ, hα₀one⟩ := he₀Bij.2.2 one hP.1
  have h0γ : (∅ : ZFSet.{u}) ∈ γ.toZFSet := by
    obtain ⟨α, hαγ, _⟩ := Ordinal.mem_toZFSet_iff.mp hα₀γ
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
    exact lt_of_le_of_lt (zero_le (a := α)) hαγ
  obtain ⟨p₀, h0p₀, _⟩ := he₀Bij.1.2 ∅ h0γ
  have hα₀M : α₀ ∈ M := htr.mem_of_mem hγM hα₀γ
  have hp₀M : p₀ ∈ M := pfa_pairR_mem htr (htr.mem_of_mem he₀M h0p₀)
  have hp₀P : p₀ ∈ pSet := (ZFSet.pair_mem_prod.mp (he₀Bij.1.1 h0p₀)).2
  let eInv := ZFSet.pfaIv pSet γ.toZFSet e₀
  have heInvM : eInv ∈ M := hzf.pfaInv_mem hpM hγM he₀M
  have heInvBij : ZFSet.IsZFBijection pSet γ.toZFSet eInv := ZFSet.pfaIv_isZFBij he₀Bij
  let swapVal : ZFSet.{u} → ZFSet.{u} → Prop := fun p β ↦
    (p = one ∧ β = ∅) ∨
    (p ≠ one ∧ p = p₀ ∧ β = α₀) ∨
    (p ≠ one ∧ p ≠ p₀ ∧ ZFSet.pair p β ∈ eInv)
  let e := (pSet.prod γ.toZFSet).sep fun w ↦
    ∃ p ∈ pSet, ∃ β ∈ γ.toZFSet, w = ZFSet.pair p β ∧ swapVal p β
  have heM : e ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [swapVal, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨p, hp, β, hβ, hw, hsw⟩
        exact ⟨⟨p, htr.mem_of_mem hpM hp⟩, hp, ⟨β, htr.mem_of_mem hγM hβ⟩, hβ, hw, hsw⟩
      · rintro ⟨p, hp, β, hβ, hw, hsw⟩
        exact ⟨p.val, hp, β.val, hβ, hw, hsw⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨γ.toZFSet, hγM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      (((mDef_eq_const 1 ⟨one, honeM⟩).and (mDef_eq_const 0 ⟨∅, hrud.empty_mem⟩)).or <|
        (((mDef_eq_const 1 ⟨one, honeM⟩).not.and <|
          (mDef_eq_const 1 ⟨p₀, hp₀M⟩).and (mDef_eq_const 0 ⟨α₀, hα₀M⟩)).or <|
          ((mDef_eq_const 1 ⟨one, honeM⟩).not.and <|
            (mDef_eq_const 1 ⟨p₀, hp₀M⟩).not.and
              (mDef_pairMem_const htr ⟨eInv, heInvM⟩ 1 0))))).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hpM hγM)
  have hePair : ∀ p β, ZFSet.pair p β ∈ e ↔ p ∈ pSet ∧ β ∈ γ.toZFSet ∧ swapVal p β := fun p β ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hp, hβ⟩, p', _, β', _, hEq, hsw⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨hp, hβ, hsw⟩
    · rintro ⟨hp, hβ, hsw⟩
      exact ⟨⟨hp, hβ⟩, p, hp, β, hβ, rfl, hsw⟩
  have h1α₀ : ZFSet.pair one α₀ ∈ eInv := ZFSet.pair_mem_zfInv_iff.mpr ⟨hP.1, hα₀γ, hα₀one⟩
  have hp₀0 : ZFSet.pair p₀ ∅ ∈ eInv := ZFSet.pair_mem_zfInv_iff.mpr ⟨hp₀P, h0γ, h0p₀⟩
  have heBij : ZFSet.IsZFBijection pSet γ.toZFSet e := by
    refine ⟨⟨ZFSet.sep_subset, fun p hp ↦ ?_⟩, fun p₁ hp₁ p₂ hp₂ β h1 h2 ↦ ?_, fun β hβ ↦ ?_⟩
    · by_cases h1 : p = one
      · subst h1
        refine ⟨∅, (hePair _ _).mpr ⟨hp, h0γ, .inl ⟨rfl, rfl⟩⟩, fun β hβ ↦ ?_⟩
        rcases ((hePair _ _).mp hβ).2.2 with ⟨_, rfl⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
        · rfl
        · exact (hne rfl).elim
        · exact (hne rfl).elim
      · by_cases h2 : p = p₀
        · subst h2
          refine ⟨α₀, (hePair _ _).mpr ⟨hp, hα₀γ, .inr (.inl ⟨h1, rfl, rfl⟩)⟩, fun β hβ ↦ ?_⟩
          rcases ((hePair _ _).mp hβ).2.2 with ⟨heq, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hne, _⟩
          · exact (h1 heq).elim
          · rfl
          · exact (hne rfl).elim
        · obtain ⟨β, hpβ, huniq⟩ := heInvBij.1.2 p hp
          have hβγ := (ZFSet.pair_mem_prod.mp (heInvBij.1.1 hpβ)).2
          refine ⟨β, (hePair _ _).mpr ⟨hp, hβγ, .inr (.inr ⟨h1, h2, hpβ⟩)⟩, fun β' hβ' ↦ ?_⟩
          rcases ((hePair _ _).mp hβ').2.2 with ⟨heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, hpβ'⟩
          · exact (h1 heq).elim
          · exact (h2 heq).elim
          · exact huniq β' hpβ'
    · rcases ((hePair _ _).mp h1).2.2 with ⟨hp1, hβ1⟩ | ⟨h1ne, hp1, hβ1⟩ | ⟨h1ne, h1ne0, h1e⟩ <;>
      rcases ((hePair _ _).mp h2).2.2 with ⟨hp2, hβ2⟩ | ⟨h2ne, hp2, hβ2⟩ | ⟨h2ne, h2ne0, h2e⟩
      · exact hp1.trans hp2.symm
      · exact (h2ne (hp2.trans (he₀Bij.1.isZFPartialFunc.2 ∅ p₀ one h0p₀
          ((hβ1.symm.trans hβ2) ▸ hα₀one)))).elim
      · exact (h2ne0 (heInvBij.2.1 p₂ hp₂ p₀ hp₀P ∅ (hβ1 ▸ h2e) hp₀0)).elim
      · exact (h1ne (hp1.trans (he₀Bij.1.isZFPartialFunc.2 ∅ p₀ one h0p₀
          ((hβ2.symm.trans hβ1) ▸ hα₀one)))).elim
      · exact hp1.trans hp2.symm
      · exact (h2ne (heInvBij.2.1 p₂ hp₂ one hP.1 α₀ (hβ1 ▸ h2e) h1α₀)).elim
      · exact (h1ne0 (heInvBij.2.1 p₁ hp₁ p₀ hp₀P ∅ (hβ2 ▸ h1e) hp₀0)).elim
      · exact (h1ne (heInvBij.2.1 p₁ hp₁ one hP.1 α₀ (hβ2 ▸ h1e) h1α₀)).elim
      · exact heInvBij.2.1 p₁ hp₁ p₂ hp₂ β h1e h2e
    · by_cases hβ0 : β = ∅
      · exact ⟨one, hP.1, (hePair _ _).mpr ⟨hP.1, hβ, .inl ⟨rfl, hβ0⟩⟩⟩
      · by_cases hβα : β = α₀
        · have hne : p₀ ≠ one := fun heq ↦
            hβ0 (hβα.trans (heInvBij.1.isZFPartialFunc.2 one α₀ ∅ h1α₀ (heq ▸ hp₀0)))
          exact ⟨p₀, hp₀P, (hePair _ _).mpr ⟨hp₀P, hβ, .inr (.inl ⟨hne, rfl, hβα⟩)⟩⟩
        · obtain ⟨p, hpP, hpβ⟩ := heInvBij.2.2 β hβ
          have hpne1 : p ≠ one := fun heq ↦
            hβα (heInvBij.1.isZFPartialFunc.2 one β α₀ (heq ▸ hpβ) h1α₀)
          have hpne0 : p ≠ p₀ := fun heq ↦
            hβ0 (heInvBij.1.isZFPartialFunc.2 p₀ β ∅ (heq ▸ hpβ) hp₀0)
          exact ⟨p, hpP, (hePair _ _).mpr ⟨hpP, hβ, .inr (.inr ⟨hpne1, hpne0, hpβ⟩)⟩⟩
  let leOrd := (γ.toZFSet.prod γ.toZFSet).sep fun w ↦
    ∃ a' ∈ γ.toZFSet, ∃ b' ∈ γ.toZFSet, w = ZFSet.pair a' b' ∧
      ∃ a ∈ pSet, ∃ b ∈ pSet,
        ZFSet.pair a a' ∈ e ∧ ZFSet.pair b b' ∈ e ∧ ZFSet.pair a b ∈ leSet
  have hleOrdM : leOrd ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a', ha', b', hb', hw, a, ha, b, hb, haa', hbb', hab⟩
        exact ⟨⟨a', htr.mem_of_mem hγM ha'⟩, ha', ⟨b', htr.mem_of_mem hγM hb'⟩, hb', hw,
          ⟨a, htr.mem_of_mem hpM ha⟩, ha, ⟨b, htr.mem_of_mem hpM hb⟩, hb, haa', hbb', hab⟩
      · rintro ⟨a', ha', b', hb', hw, a, ha, b, hb, haa', hbb', hab⟩
        exact ⟨a'.val, ha', b'.val, hb', hw, a.val, ha, b.val, hb, haa', hbb', hab⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨γ.toZFSet, hγM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨γ.toZFSet, hγM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
      (mDef_pairMem_const htr ⟨e, heM⟩ 1 3).and <|
      (mDef_pairMem_const htr ⟨e, heM⟩ 0 2).and
        (mDef_pairMem_const htr ⟨leSet, hleM⟩ 1 0)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hγM hγM)
  have hleOrd_iff : ∀ a ∈ pSet, ∀ b ∈ pSet, ∀ a' b',
      ZFSet.pair a a' ∈ e → ZFSet.pair b b' ∈ e →
        (ZFSet.pair a b ∈ leSet ↔ ZFSet.pair a' b' ∈ leOrd) := by
    intro a ha b hb a' b' haa' hbb'
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    have ha'γ := (ZFSet.pair_mem_prod.mp (heBij.1.1 haa')).2
    have hb'γ := (ZFSet.pair_mem_prod.mp (heBij.1.1 hbb')).2
    constructor
    · intro hab
      exact ⟨⟨ha'γ, hb'γ⟩, a', ha'γ, b', hb'γ, rfl, a, ha, b, hb, haa', hbb', hab⟩
    · rintro ⟨_, a'', _, b'', _, hEq, a₁, ha₁, b₁, hb₁, ha₁a', hb₁b', hab₁⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have haEq : a₁ = a := heBij.2.1 a₁ ha₁ a ha a' ha₁a' haa'
      have hbEq : b₁ = b := heBij.2.1 b₁ hb₁ b hb b' hb₁b' hbb'
      exact haEq ▸ hbEq ▸ hab₁
  have hPord : ZFSet.IsZFForcingPoset γ.toZFSet leOrd ∅ := by
    refine ⟨h0γ, ZFSet.sep_subset, fun a' ha' ↦ ?_, fun a' ha' b' hb' c' hc' hab hbc ↦ ?_,
      fun a' ha' ↦ ?_⟩
    · obtain ⟨a, ha, haa'⟩ := heBij.2.2 a' ha'
      exact (hleOrd_iff a ha a ha a' a' haa' haa').mp (hP.2.2.1 a ha)
    · obtain ⟨a, ha, haa'⟩ := heBij.2.2 a' ha'
      obtain ⟨b, hb, hbb'⟩ := heBij.2.2 b' hb'
      obtain ⟨c, hc, hcc'⟩ := heBij.2.2 c' hc'
      exact (hleOrd_iff a ha c hc a' c' haa' hcc').mp
        (hP.2.2.2.1 a ha b hb c hc
          ((hleOrd_iff a ha b hb a' b' haa' hbb').mpr hab)
          ((hleOrd_iff b hb c hc b' c' hbb' hcc').mpr hbc))
    · obtain ⟨a, ha, haa'⟩ := heBij.2.2 a' ha'
      exact (hleOrd_iff a ha one hP.1 a' ∅ haa'
        ((hePair _ _).mpr ⟨hP.1, h0γ, .inl ⟨rfl, rfl⟩⟩)).mp (hP.2.2.2.2 a ha)
  exact ⟨leOrd, e, hleOrdM, heM, hPord, heBij,
    (hePair _ _).mpr ⟨hP.1, h0γ, .inl ⟨rfl, rfl⟩⟩, hleOrd_iff⟩

/-- Helper: `zfImage e` has a `ModelDef M 2` graph. -/
private theorem mDef_eq_zfImage {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {e : ZFSet.{u}} (heM : e ∈ M) :
    ModelDef M 2 (fun xs ↦ (xs 1).val = ZFSet.zfImage e (xs 0).val) :=
  ModelDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hEq y
      rw [hEq, ZFSet.mem_zfImage_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, htr.mem_of_mem (xs 0).property hx⟩, hx, hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x.val, hx, hxy⟩⟩
    · intro hiff
      ext y; rw [ZFSet.mem_zfImage_iff]
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := (hiff ⟨y, htr.mem_of_mem (xs 1).property hy⟩).mp hy
        exact ⟨x.val, hx, hxy⟩
      · rintro ⟨x, hx, hxy⟩
        exact (hiff ⟨y, pfa_pairR_mem htr (htr.mem_of_mem heM hxy)⟩).mpr
          ⟨⟨x, htr.mem_of_mem (xs 0).property hx⟩, hx, hxy⟩) <|
    ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
      ModelDef.ex ((ModelDef.of_mem 0 2).and (mDef_pairMem_const htr ⟨e, heM⟩ 0 1))

/-- Properness transfers across forcing-poset isomorphisms in `M`. -/
theorem IsZFCModel.isModelProper_of_iso {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {p₁ le₁ one₁ p₂ le₂ one₂ e : ZFSet.{u}}
    (hP₁ : M.IsModelProper p₁ le₁ one₁)
    (hP₂ : ZFSet.IsZFForcingPoset p₂ le₂ one₂)
    (hp₂M : p₂ ∈ M) (hle₂M : le₂ ∈ M) (hone₂M : one₂ ∈ M)
    (heM : e ∈ M) (heIso : IsModelPosetIso p₁ le₁ one₁ p₂ le₂ one₂ e) :
    M.IsModelProper p₂ le₂ one₂ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨_, hp₁M, _, _, hBase₁⟩ := (hM.isModelProper_iff_isModelProperOn_base).mp hP₁
  rw [hM.isModelProper_iff_isModelProperOn_base]
  refine ⟨hP₂, hp₂M, hle₂M, hone₂M, ?_⟩
  let H₁ := properBase M p₁
  let H₂ := properBase M p₂
  have hH₁M : H₁ ∈ M := hzf.properBase_mem hp₁M
  have hH₂M : H₂ ∈ M := hzf.properBase_mem hp₂M
  let Pp₁ := M.powersetM p₁
  have hPp₁M : Pp₁ ∈ M := hzf.powersetM_mem hp₁M
  obtain ⟨C₁, hC₁M, hC₁, hgen₁⟩ := hBase₁
  obtain ⟨g₁, hg₁M, hg₁Func, hg₁Self, hg₁Mono⟩ :=
    hM.exists_monotone_club_selector hH₁M hC₁M hC₁
  obtain ⟨cl₁, hcl₁_mem, hcl₁_club, hcl₁_mono, hcl₁_cont, hcl₁_def⟩ :=
    hM.exists_clubClosure_op hH₁M hC₁M hg₁M hC₁ hg₁Func hg₁Self hg₁Mono
  have heBij := heIso.1
  let eInv := ZFSet.pfaIv p₂ p₁ e
  have heInvM : eInv ∈ M := hzf.pfaInv_mem hp₂M hp₁M heM
  have heInvBij : ZFSet.IsZFBijection p₂ p₁ eInv := ZFSet.pfaIv_isZFBij heBij
  have himEq : ModelDef M 2 (fun xs ↦ (xs 1).val = ZFSet.zfImage e (xs 0).val) :=
    mDef_eq_zfImage htr heM
  let pb : ZFSet.{u} → ZFSet.{u} := fun X₂ ↦
    (p₁.sep fun p ↦ ∃ q ∈ X₂, ZFSet.pair p q ∈ e) ∪
    (Pp₁.sep fun D₁ ↦ ZFSet.zfImage e D₁ ∈ X₂)
  have hpb_mem_iff : ∀ X₂ z, z ∈ pb X₂ ↔
      (z ∈ p₁ ∧ ∃ q ∈ X₂, ZFSet.pair z q ∈ e) ∨
      (z ∈ Pp₁ ∧ ZFSet.zfImage e z ∈ X₂) := fun X₂ z ↦ by
    simp only [pb, ZFSet.mem_union, ZFSet.mem_sep]
  have hpb_sub : ∀ X₂, pb X₂ ⊆ H₁ := fun X₂ z hz ↦ by
    rcases (hpb_mem_iff X₂ z).mp hz with ⟨hz1, _⟩ | ⟨hz2, _⟩
    · exact subset_properBase M p₁ hz1
    · exact powersetM_subset_properBase M p₁ hz2
  have hpbDef : ModelDef M 2 (fun xs ↦ (xs 1).val = pb (xs 0).val) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro hEq z
        rw [hEq, hpb_mem_iff]
        refine or_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_)
        · exact ⟨fun ⟨q, hqX, hpq⟩ ↦ ⟨⟨q, htr.mem_of_mem (xs 0).property hqX⟩, hqX, hpq⟩,
            fun ⟨q, hqX, hpq⟩ ↦ ⟨q.val, hqX, hpq⟩⟩
        · exact ⟨fun h ↦ ⟨⟨_, hzf.zfImage_mem heM z.property⟩, rfl, h⟩,
            fun ⟨im, himEq, himX⟩ ↦ himEq ▸ himX⟩
      · intro hiff
        ext z; rw [hpb_mem_iff]
        constructor
        · intro hz
          rcases (hiff ⟨z, htr.mem_of_mem (xs 1).property hz⟩).mp hz with
            ⟨hz1, q, hqX, hzq⟩ | ⟨hz2, im, himEq, himX⟩
          · exact .inl ⟨hz1, q.val, hqX, hzq⟩
          · exact .inr ⟨hz2, himEq ▸ himX⟩
        · rintro (⟨hz1, q, hqX, hzq⟩ | ⟨hz2, himX⟩)
          · exact (hiff ⟨z, htr.mem_of_mem hp₁M hz1⟩).mpr
              (.inl ⟨hz1, ⟨q, htr.mem_of_mem (xs 0).property hqX⟩, hqX, hzq⟩)
          · have hzM : z ∈ M := htr.mem_of_mem hPp₁M hz2
            exact (hiff ⟨z, hzM⟩).mpr
              (.inr ⟨hz2, ⟨_, hzf.zfImage_mem heM hzM⟩, rfl, himX⟩)) <|
      ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
        ((ModelDef.of_mem_const 0 ⟨p₁, hp₁M⟩).and <|
          ModelDef.ex ((ModelDef.of_mem 0 2).and (mDef_pairMem_const htr ⟨e, heM⟩ 1 0))).or <|
        ((ModelDef.of_mem_const 0 ⟨Pp₁, hPp₁M⟩).and <|
          ModelDef.ex ((himEq.relabel ![1, 0]).and (ModelDef.of_mem 0 2)))
  have hA₁M_of : ∀ X₂ ∈ M, p₁.sep (fun p ↦ ∃ q ∈ X₂, ZFSet.pair p q ∈ e) ∈ M := fun X₂ hX₂M ↦
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨q, hqX, hpq⟩ ↦ ⟨⟨q, htr.mem_of_mem hX₂M hqX⟩, hqX, hpq⟩,
        fun ⟨q, hqX, hpq⟩ ↦ ⟨q.val, hqX, hpq⟩⟩) <|
      ModelDef.ex ((ModelDef.of_mem_const 0 ⟨X₂, hX₂M⟩).and
        (mDef_pairMem_const htr ⟨e, heM⟩ 1 0))).sep_mem htr hzf.satisfiesComprehension hp₁M
  have hA₂M_of : ∀ X₂ ∈ M, Pp₁.sep (fun D₁ ↦ ZFSet.zfImage e D₁ ∈ X₂) ∈ M := fun X₂ hX₂M ↦
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h ↦ ⟨⟨_, hzf.zfImage_mem heM (xs 0).property⟩, rfl, h⟩,
        fun ⟨im, himEq, himX⟩ ↦ himEq ▸ himX⟩) <|
      ModelDef.ex ((himEq.relabel ![1, 0]).and (ModelDef.of_mem_const 0 ⟨X₂, hX₂M⟩))).sep_mem
      htr hzf.satisfiesComprehension hPp₁M
  have hpbMem : ∀ X₂ ∈ M, pb X₂ ∈ M := fun X₂ hX₂M ↦
    hrud.union_mem (hA₁M_of X₂ hX₂M) (hA₂M_of X₂ hX₂M)
  have hpbCnt : ∀ X₂, M.IsModelCountable X₂ → M.IsModelCountable (pb X₂) := fun X₂ hX₂cnt ↦ by
    have hX₂M := hX₂cnt.1
    let A₁ := p₁.sep fun p ↦ ∃ q ∈ X₂, ZFSet.pair p q ∈ e
    let A₂ := Pp₁.sep fun D₁ ↦ ZFSet.zfImage e D₁ ∈ X₂
    have hA₁M : A₁ ∈ M := hA₁M_of X₂ hX₂M
    have hA₂M : A₂ ∈ M := hA₂M_of X₂ hX₂M
    have hA₁cnt : M.IsModelCountable A₁ := by
      let f₁ := (A₁.prod X₂) ∩ e
      have hf₁M : f₁ ∈ M := hrud.inter_mem (hrud.prod_mem hA₁M hX₂M) heM
      have hf₁Inj : ZFSet.IsZFInjection A₁ X₂ f₁ := by
        refine ⟨⟨fun w hw ↦ (ZFSet.mem_inter.mp hw).1, fun p hp ↦ ?_⟩,
          fun p₁' hp₁' p₂' hp₂' q h1 h2 ↦ ?_⟩
        · obtain ⟨_, q, hqX, hpq⟩ := ZFSet.mem_sep.mp hp
          refine ⟨q, ZFSet.mem_inter.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hqX⟩, hpq⟩, fun q' hq' ↦ ?_⟩
          exact heBij.1.isZFPartialFunc.2 p q' q (ZFSet.mem_inter.mp hq').2 hpq
        · exact heBij.2.1 p₁' (ZFSet.mem_sep.mp hp₁').1 p₂' (ZFSet.mem_sep.mp hp₂').1 q
            (ZFSet.mem_inter.mp h1).2 (ZFSet.mem_inter.mp h2).2
      exact hM.isModelCountable_of_isZFInjection hA₁M hX₂cnt hf₁M hf₁Inj
    have hA₂cnt : M.IsModelCountable A₂ := by
      let f₂ := (A₂.prod X₂).sep fun w ↦
        ∃ D₁ ∈ A₂, ∃ D₂ ∈ X₂, w = ZFSet.pair D₁ D₂ ∧ D₂ = ZFSet.zfImage e D₁
      have hf₂M : f₂ ∈ M :=
        (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          constructor
          · rintro ⟨D₁, hD₁, D₂, hD₂, hw, hEq⟩
            exact ⟨⟨D₁, htr.mem_of_mem hA₂M hD₁⟩, hD₁,
              ⟨D₂, htr.mem_of_mem hX₂M hD₂⟩, hD₂, hw, hEq⟩
          · rintro ⟨D₁, hD₁, D₂, hD₂, hw, hEq⟩
            exact ⟨D₁.val, hD₁, D₂.val, hD₂, hw, hEq⟩) <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A₂, hA₂M⟩).and <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨X₂, hX₂M⟩).and <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
            (himEq.relabel ![1, 0])).sep_mem
          htr hzf.satisfiesComprehension (hrud.prod_mem hA₂M hX₂M)
      have hf₂Pair : ∀ D₁ D₂, ZFSet.pair D₁ D₂ ∈ f₂ ↔
          D₁ ∈ A₂ ∧ D₂ = ZFSet.zfImage e D₁ := fun D₁ D₂ ↦ by
        rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
        constructor
        · rintro ⟨⟨hD₁, _⟩, D₁', _, D₂', _, hEq, him⟩
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact ⟨hD₁, him⟩
        · rintro ⟨hD₁, rfl⟩
          exact ⟨⟨hD₁, (ZFSet.mem_sep.mp hD₁).2⟩, D₁, hD₁, _, (ZFSet.mem_sep.mp hD₁).2, rfl, rfl⟩
      have hf₂Inj : ZFSet.IsZFInjection A₂ X₂ f₂ := by
        refine ⟨⟨ZFSet.sep_subset, fun D₁ hD₁ ↦
          ⟨ZFSet.zfImage e D₁, (hf₂Pair _ _).mpr ⟨hD₁, rfl⟩,
            fun D₂ hD₂ ↦ ((hf₂Pair _ _).mp hD₂).2⟩⟩, fun D₁ hD₁ D₁' hD₁' D₂ h1 h2 ↦ ?_⟩
        have hEq : ZFSet.zfImage e D₁ = ZFSet.zfImage e D₁' :=
          ((hf₂Pair _ _).mp h1).2.symm.trans ((hf₂Pair _ _).mp h2).2
        have hD₁sub : D₁ ⊆ p₁ := (mem_powersetM_iff.mp (ZFSet.mem_sep.mp hD₁).1).1
        have hD₁'sub : D₁' ⊆ p₁ := (mem_powersetM_iff.mp (ZFSet.mem_sep.mp hD₁').1).1
        ext x
        constructor
        · intro hx
          obtain ⟨y, hxy, _⟩ := heBij.1.2 x (hD₁sub hx)
          have hy : y ∈ ZFSet.zfImage e D₁' := hEq ▸ ZFSet.mem_zfImage_iff.mpr ⟨x, hx, hxy⟩
          obtain ⟨x', hx', hx'y⟩ := ZFSet.mem_zfImage_iff.mp hy
          exact heBij.2.1 x' (hD₁'sub hx') x (hD₁sub hx) y hx'y hxy ▸ hx'
        · intro hx
          obtain ⟨y, hxy, _⟩ := heBij.1.2 x (hD₁'sub hx)
          have hy : y ∈ ZFSet.zfImage e D₁ := hEq.symm ▸ ZFSet.mem_zfImage_iff.mpr ⟨x, hx, hxy⟩
          obtain ⟨x', hx', hx'y⟩ := ZFSet.mem_zfImage_iff.mp hy
          exact heBij.2.1 x' (hD₁sub hx') x (hD₁'sub hx) y hx'y hxy ▸ hx'
      exact hM.isModelCountable_of_isZFInjection hA₂M hX₂cnt hf₂M hf₂Inj
    exact hM.pfa_countable_union hA₁cnt hA₂cnt
  have hpbMono : ∀ X₂ Y₂, X₂ ⊆ Y₂ → pb X₂ ⊆ pb Y₂ := fun X₂ Y₂ hsub z hz ↦ by
    rcases (hpb_mem_iff X₂ z).mp hz with ⟨hz1, q, hqX, hzq⟩ | ⟨hz2, himX⟩
    · exact (hpb_mem_iff Y₂ z).mpr (.inl ⟨hz1, q, hsub hqX, hzq⟩)
    · exact (hpb_mem_iff Y₂ z).mpr (.inr ⟨hz2, hsub himX⟩)
  let PH₂ := M.powersetM H₂
  have hPH₂M : PH₂ ∈ M := hzf.powersetM_mem hH₂M
  let C₂ := PH₂.sep fun X₂ ↦
    M.IsModelCountable X₂ ∧
      ∀ p ∈ cl₁ (pb X₂), p ∈ p₁ → ∀ q, ZFSet.pair p q ∈ e → q ∈ X₂
  have hC₂M : C₂ ∈ M := by
    have hClDef : ModelDef M 1 (fun xs ↦
        ∀ p ∈ cl₁ (pb (xs 0).val), p ∈ p₁ → ∀ q, ZFSet.pair p q ∈ e → q ∈ (xs 0).val) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro h
          have hAM : pb (xs 0).val ∈ M := hpbMem _ (xs 0).property
          have hAsub : pb (xs 0).val ⊆ H₁ := hpb_sub _
          have hBM : cl₁ (pb (xs 0).val) ∈ M := (hcl₁_mem _ hAM hAsub).1
          exact ⟨⟨_, hAM⟩, rfl, ⟨_, hBM⟩, ⟨hAsub, rfl⟩,
            fun p hpB hp1 q hpq ↦ h p.val hpB hp1 q.val hpq⟩
        · rintro ⟨A, hAEq, B, ⟨_, hBEq⟩, h⟩ p hpB hp1 q hpq
          rw [← hAEq, ← hBEq] at hpB
          exact h ⟨p, htr.mem_of_mem B.property hpB⟩ hpB hp1
            ⟨q, pfa_pairR_mem htr (htr.mem_of_mem heM hpq)⟩ hpq) <|
        ModelDef.ex <| (hpbDef.relabel ![1, 0]).and <|
        ModelDef.ex <| (hcl₁_def.relabel ![1, 0]).and <|
        ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
          (ModelDef.of_mem_const 0 ⟨p₁, hp₁M⟩).imp <|
            ModelDef.all ((mDef_pairMem_const htr ⟨e, heM⟩ 1 0).imp (ModelDef.of_mem 0 4))
    exact ((uDef_isModelCountable.toModelDef hzf).and hClDef).sep_mem
      htr hzf.satisfiesComprehension hPH₂M
  have hC₂_mem : ∀ X₂, X₂ ∈ C₂ ↔
      X₂ ⊆ H₂ ∧ X₂ ∈ M ∧ M.IsModelCountable X₂ ∧
        ∀ p ∈ cl₁ (pb X₂), p ∈ p₁ → ∀ q, ZFSet.pair p q ∈ e → q ∈ X₂ := fun X₂ ↦ by
    rw [ZFSet.mem_sep, mem_powersetM_iff]; tauto
  have hpbMapDef : ModelDef M 2 (fun xs ↦ (xs 0).val ⊆ H₂ ∧ (xs 1).val = pb (xs 0).val) :=
    (((uDef_sub.toModelDef htr).relabel ![1, 0]).fix ⟨H₂, hH₂M⟩ |>.relabel ![0]).and hpbDef
  have hcont_pb : ∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet PH₂ f →
      (∀ m n : ℕ, m ≤ n → ∀ X₁ X₂,
        ZFSet.pair (m : Ordinal.{u}).toZFSet X₁ ∈ f →
        ZFSet.pair (n : Ordinal.{u}).toZFSet X₂ ∈ f → X₁ ⊆ X₂) →
      let U := H₂.sep fun z ↦
        ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X
      ∀ p ∈ cl₁ (pb U), p ∈ p₁ →
        ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ p ∈ cl₁ (pb X) := by
    intro f hfM hfFunc hfMono U p hpcl _
    obtain ⟨f₁, hf₁M, hf₁Func, hf₁Mono, hf₁Spec⟩ :=
      hM.exists_mapped_omega_seq hH₁M hfM hfFunc hfMono
        (fun X hXM _ ↦ ⟨hpbMem X hXM, hpb_sub X⟩)
        (fun X₁ _ X₂ _ _ _ hsub ↦ hpbMono X₁ X₂ hsub) hpbMapDef
    have hUpb : pb U = H₁.sep fun w ↦
        ∃ n : ℕ, ∃ A, ZFSet.pair (n : Ordinal.{u}).toZFSet A ∈ f₁ ∧ w ∈ A := by
      ext w
      rw [ZFSet.mem_sep]
      constructor
      · intro hw
        have hwH₁ : w ∈ H₁ := hpb_sub U hw
        rcases (hpb_mem_iff U w).mp hw with ⟨hw1, q, hqU, hwq⟩ | ⟨hw2, himU⟩
        · obtain ⟨_, n, X, hnX, hqX⟩ := ZFSet.mem_sep.mp hqU
          exact ⟨hwH₁, n, pb X, (hf₁Spec n X (pb X) hnX).mpr rfl,
            (hpb_mem_iff X w).mpr (.inl ⟨hw1, q, hqX, hwq⟩)⟩
        · obtain ⟨_, n, X, hnX, himX⟩ := ZFSet.mem_sep.mp himU
          exact ⟨hwH₁, n, pb X, (hf₁Spec n X (pb X) hnX).mpr rfl,
            (hpb_mem_iff X w).mpr (.inr ⟨hw2, himX⟩)⟩
      · rintro ⟨_, n, A, hnA, hwA⟩
        have hn : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
        obtain ⟨X, hnX, _⟩ := hfFunc.2 _ hn
        have hAEq : A = pb X := (hf₁Spec n X A hnX).mp hnA
        have hXH₂ : X ⊆ H₂ := (mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hnX)).2).1
        exact hpbMono X U (fun z hzX ↦ ZFSet.mem_sep.mpr ⟨hXH₂ hzX, n, X, hnX, hzX⟩)
          (hAEq ▸ hwA)
    rw [hUpb, hcl₁_cont f₁ hf₁M hf₁Func hf₁Mono] at hpcl
    obtain ⟨_, n, A, hnA, hpclA⟩ := ZFSet.mem_sep.mp hpcl
    have hn : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    obtain ⟨X, hnX, _⟩ := hfFunc.2 _ hn
    have hAEq : A = pb X := (hf₁Spec n X A hnX).mp hnA
    exact ⟨n, X, hnX, hAEq ▸ hpclA⟩
  refine ⟨C₂, hC₂M, ⟨fun X₂ hX₂ ↦ ?_, fun Y hYM hYH₂ hYcnt ↦ ?_, fun f hfM hfFunc hfMono ↦ ?_⟩,
    fun X₂ hX₂ q₂ hq₂X hq₂P ↦ ?_⟩
  · obtain ⟨hX₂H₂, _, hX₂cnt, _⟩ := (hC₂_mem X₂).mp hX₂
    exact ⟨hX₂H₂, hX₂cnt⟩
  · let step : ZFSet.{u} → ZFSet.{u} := fun Z ↦
      Z ∪ ZFSet.zfImage e (cl₁ (pb Z) ∩ p₁)
    have hstepMem : ∀ Z ∈ M, step Z ∈ M := fun Z hZM ↦
      hrud.union_mem hZM (hzf.zfImage_mem heM
        (hrud.inter_mem (hcl₁_mem (pb Z) (hpbMem Z hZM) (hpb_sub Z)).1 hp₁M))
    have hstepDef : ModelDef M 2 (fun xs ↦ (xs 1).val = step (xs 0).val) :=
      ModelDef.congr (fun xs ↦ by
        simp only [step, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        constructor
        · intro hEq
          have hAM : pb (xs 0).val ∈ M := hpbMem _ (xs 0).property
          have hAsub : pb (xs 0).val ⊆ H₁ := hpb_sub _
          have hBM : cl₁ (pb (xs 0).val) ∈ M := (hcl₁_mem _ hAM hAsub).1
          exact ⟨⟨_, hAM⟩, rfl, ⟨_, hBM⟩, ⟨hAsub, rfl⟩, fun z ↦ by
            rw [hEq, ZFSet.mem_union, ZFSet.mem_zfImage_iff]
            refine or_congr_right ⟨fun ⟨p, hp, hpz⟩ ↦ ?_, fun ⟨p, hpB, hp1, hpz⟩ ↦ ?_⟩
            · obtain ⟨hpB, hp1⟩ := ZFSet.mem_inter.mp hp
              exact ⟨⟨p, htr.mem_of_mem hBM hpB⟩, hpB, hp1, hpz⟩
            · exact ⟨p.val, ZFSet.mem_inter.mpr ⟨hpB, hp1⟩, hpz⟩⟩
        · rintro ⟨A, hAEq, B, ⟨_, hBEq⟩, hiff⟩
          ext z
          rw [ZFSet.mem_union, ZFSet.mem_zfImage_iff, ← hAEq, ← hBEq]
          constructor
          · intro hz
            rcases (hiff ⟨z, htr.mem_of_mem (xs 1).property hz⟩).mp hz with hz0 | ⟨p, hpB, hp1, hpz⟩
            · exact .inl hz0
            · exact .inr ⟨p.val, ZFSet.mem_inter.mpr ⟨hpB, hp1⟩, hpz⟩
          · rintro (hz0 | ⟨p, hp, hpz⟩)
            · exact (hiff ⟨z, htr.mem_of_mem (xs 0).property hz0⟩).mpr (.inl hz0)
            · obtain ⟨hpB, hp1⟩ := ZFSet.mem_inter.mp hp
              exact (hiff ⟨z, pfa_pairR_mem htr (htr.mem_of_mem heM hpz)⟩).mpr
                (.inr ⟨⟨p, htr.mem_of_mem B.property hpB⟩, hpB, hp1, hpz⟩)) <|
        ModelDef.ex <| (hpbDef.relabel ![1, 0]).and <|
        ModelDef.ex <| (hcl₁_def.relabel ![1, 0]).and <|
        ModelDef.all <| (ModelDef.of_mem 0 4).iff <|
          (ModelDef.of_mem 0 3).or <|
            ModelDef.ex ((ModelDef.of_mem 0 2).and <|
              (ModelDef.of_mem_const 0 ⟨p₁, hp₁M⟩).and (mDef_pairMem_const htr ⟨e, heM⟩ 0 1))
    have hstepKeep : ∀ Z ∈ M, Z ⊆ H₂ → M.IsModelCountable Z →
        step Z ⊆ H₂ ∧ M.IsModelCountable (step Z) := fun Z hZM hZH₂ hZcnt ↦ by
      have hclCnt : M.IsModelCountable (cl₁ (pb Z)) :=
        (hC₁.1 _ (hcl₁_club _ (hpbMem _ hZM) (hpb_sub _) (hpbCnt _ hZcnt))).2
      have hDomCnt : M.IsModelCountable (cl₁ (pb Z) ∩ p₁) :=
        hM.isModelCountable_subset (hrud.inter_mem hclCnt.1 hp₁M) hclCnt
          (fun _ h ↦ (ZFSet.mem_inter.mp h).1)
      let res := ZFSet.zfRestrict e (cl₁ (pb Z) ∩ p₁)
      have hresM : res ∈ M := hzf.zfRestrict_mem heM hDomCnt.1
      have hresFunc : ZFSet.IsFunc (cl₁ (pb Z) ∩ p₁) p₂ res :=
        ⟨fun w hw ↦ by
          obtain ⟨hwe, a, ha, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
          exact ZFSet.pair_mem_prod.mpr ⟨ha, (ZFSet.pair_mem_prod.mp (heBij.1.1 hwe)).2⟩,
         fun a ha ↦ by
          obtain ⟨b, hab, huniq⟩ := heBij.1.2 a (ZFSet.mem_inter.mp ha).2
          refine ⟨b, ZFSet.mem_zfRestrict_iff.mpr ⟨hab, a, ha, b, rfl⟩, fun b' hb' ↦
            huniq b' (ZFSet.mem_zfRestrict_iff.mp hb').1⟩⟩
      have hresRan : ZFSet.pfaRn res = ZFSet.zfImage e (cl₁ (pb Z) ∩ p₁) := by
        ext y; rw [ZFSet.pfa_mem_ran_i, ZFSet.mem_zfImage_iff]
        constructor
        · rintro ⟨x, hxy⟩
          obtain ⟨hxe, x', hx', y', hEq⟩ := ZFSet.mem_zfRestrict_iff.mp hxy
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact ⟨x, hx', hxe⟩
        · rintro ⟨x, hx, hxe⟩
          exact ⟨x, ZFSet.mem_zfRestrict_iff.mpr ⟨hxe, x, hx, y, rfl⟩⟩
      have himCnt : M.IsModelCountable (ZFSet.zfImage e (cl₁ (pb Z) ∩ p₁)) :=
        hresRan ▸ hM.isModelCountable_zfRan_of_isFunc hDomCnt hresM hresFunc
      refine ⟨fun z hz ↦ ?_, hM.pfa_countable_union hZcnt himCnt⟩
      rcases ZFSet.mem_union.mp hz with hz1 | hz2
      · exact hZH₂ hz1
      · obtain ⟨x, _, hxz⟩ := ZFSet.mem_zfImage_iff.mp hz2
        exact subset_properBase M p₂ (ZFSet.pair_mem_prod.mp (heBij.1.1 hxz)).2
    obtain ⟨seq, U, hseqM, hUM, hseqFunc, hseqMonoF, hUdef, hUH₂, hYU, hUcnt, hStepSubU⟩ :=
      hM.exists_omega_iter_union hYM hYH₂ hYcnt hstepMem hstepDef
        (fun _ _ _ hz ↦ ZFSet.mem_union.mpr (.inl hz)) hstepKeep
    refine ⟨U, (hC₂_mem U).mpr ⟨hUH₂, hUM, hUcnt, fun p hpcl hp1 q hpq ↦ ?_⟩, hYU⟩
    rw [hUdef] at hpcl
    obtain ⟨n, X, hnX, hpclX⟩ := hcont_pb seq hseqM hseqFunc hseqMonoF p hpcl hp1
    exact hStepSubU n X hnX (ZFSet.mem_union.mpr (.inr
      (ZFSet.mem_zfImage_iff.mpr ⟨p, ZFSet.mem_inter.mpr ⟨hpclX, hp1⟩, hpq⟩)))
  · have hfFuncPH₂ : ZFSet.IsFunc Ordinal.omega0.toZFSet PH₂ f :=
      ⟨fun w hw ↦ by
        obtain ⟨k, hk, X, hXC₂, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨hk, (ZFSet.mem_sep.mp hXC₂).1⟩, hfFunc.2⟩
    let U := H₂.sep fun z ↦
      ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X
    have hUeq : U = ZFSet.sUnion (ZFSet.pfaRn f) := by
      ext z; rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
      constructor
      · rintro ⟨_, n, X, hnX, hzX⟩
        exact ⟨X, ZFSet.pfa_mem_ran_i.mpr ⟨_, hnX⟩, hzX⟩
      · rintro ⟨X, hXran, hzX⟩
        obtain ⟨k, hkX⟩ := ZFSet.pfa_mem_ran_i.mp hXran
        obtain ⟨α, hα, rfl⟩ :=
          Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hkX)).1
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact ⟨((hC₂_mem X).mp (ZFSet.pair_mem_prod.mp (hfFunc.1 hkX)).2).1 hzX,
          n, X, hkX, hzX⟩
    have hUM : U ∈ M := hUeq ▸ hrud.sUnion_mem (hzf.zfRan_mem hfM)
    have hUcnt : M.IsModelCountable U := hUeq ▸
      hM.sUnion_zfRan_omega_countable hfM hfFunc (fun X hXC₂ ↦ ((hC₂_mem X).mp hXC₂).2.2.1)
    refine (hC₂_mem U).mpr ⟨ZFSet.sep_subset, hUM, hUcnt, fun p hpcl hp1 q hpq ↦ ?_⟩
    obtain ⟨n, X, hnX, hpclX⟩ := hcont_pb f hfM hfFuncPH₂ hfMono p hpcl hp1
    have hXC₂ : X ∈ C₂ := (ZFSet.pair_mem_prod.mp (hfFunc.1 hnX)).2
    have hqX : q ∈ X := ((hC₂_mem X).mp hXC₂).2.2.2 p hpclX hp1 q hpq
    exact ZFSet.mem_sep.mpr ⟨((hC₂_mem X).mp hXC₂).1 hqX, n, X, hnX, hqX⟩
  · obtain ⟨_, hX₂M, hX₂cnt, hX₂closed⟩ := (hC₂_mem X₂).mp hX₂
    let X₁ := cl₁ (pb X₂)
    have hX₁C₁ : X₁ ∈ C₁ := hcl₁_club _ (hpbMem _ hX₂M) (hpb_sub _) (hpbCnt _ hX₂cnt)
    have hpbSubX₁ : pb X₂ ⊆ X₁ := (hcl₁_mem _ (hpbMem _ hX₂M) (hpb_sub _)).2.1
    obtain ⟨p₁', hp₁'P, hp₁'q₂⟩ := heBij.2.2 q₂ hq₂P
    have hp₁'X₁ : p₁' ∈ X₁ := hpbSubX₁ ((hpb_mem_iff X₂ p₁').mpr (.inl ⟨hp₁'P, q₂, hq₂X, hp₁'q₂⟩))
    obtain ⟨r₁, hr₁P, hr₁p₁', hgenX₁⟩ := hgen₁ X₁ hX₁C₁ p₁' hp₁'X₁ hp₁'P
    obtain ⟨r₂, hr₁r₂, _⟩ := heBij.1.2 r₁ hr₁P
    have hr₂P : r₂ ∈ p₂ := (ZFSet.pair_mem_prod.mp (heBij.1.1 hr₁r₂)).2
    have hr₂q₂ : ZFSet.pair r₂ q₂ ∈ le₂ :=
      (heIso.2.2 r₁ hr₁P p₁' hp₁'P r₂ q₂ hr₁r₂ hp₁'q₂).mp hr₁p₁'
    refine ⟨r₂, hr₂P, hr₂q₂, fun D₂ hD₂X hD₂ s₂ hs₂P hs₂r₂ ↦ ?_⟩
    have hD₂M : D₂ ∈ M := htr.mem_of_mem hX₂M hD₂X
    let D₁ := ZFSet.zfImage eInv D₂
    have hD₁M : D₁ ∈ M := hzf.zfImage_mem heInvM hD₂M
    have hD₁sub : D₁ ⊆ p₁ := fun x hx ↦ by
      obtain ⟨y, _, hyx⟩ := ZFSet.mem_zfImage_iff.mp hx
      exact (ZFSet.pair_mem_prod.mp (heInvBij.1.1 hyx)).2
    have hD₁Pp₁ : D₁ ∈ Pp₁ := mem_powersetM_iff.mpr ⟨hD₁sub, hD₁M⟩
    have himD₁ : ZFSet.zfImage e D₁ = D₂ := by
      ext y; rw [ZFSet.mem_zfImage_iff]
      constructor
      · rintro ⟨x, hxD₁, hxy⟩
        obtain ⟨y', hy'D₂, hy'x⟩ := ZFSet.mem_zfImage_iff.mp hxD₁
        have hxy' : ZFSet.pair x y' ∈ e := (ZFSet.pair_mem_zfInv_iff.mp hy'x).2.2
        exact heBij.1.isZFPartialFunc.2 x y y' hxy hxy' ▸ hy'D₂
      · intro hyD₂
        obtain ⟨x, hxP₁, hxy⟩ := heBij.2.2 y (hD₂.1 hyD₂)
        exact ⟨x, ZFSet.mem_zfImage_iff.mpr
          ⟨y, hyD₂, ZFSet.pair_mem_zfInv_iff.mpr ⟨hD₂.1 hyD₂, hxP₁, hxy⟩⟩, hxy⟩
    have hD₁X₁ : D₁ ∈ X₁ :=
      hpbSubX₁ ((hpb_mem_iff X₂ D₁).mpr (.inr ⟨hD₁Pp₁, himD₁.symm ▸ hD₂X⟩))
    have hD₁Dense : IsModelDenseSubset p₁ le₁ D₁ :=
      ⟨hD₁sub, fun a ha ↦ by
        obtain ⟨a', haa', _⟩ := heBij.1.2 a ha
        have ha'P : a' ∈ p₂ := (ZFSet.pair_mem_prod.mp (heBij.1.1 haa')).2
        obtain ⟨b', hb'D₂, hb'a'⟩ := hD₂.2 a' ha'P
        obtain ⟨b, hbP₁, hbb'⟩ := heBij.2.2 b' (hD₂.1 hb'D₂)
        exact ⟨b, ZFSet.mem_zfImage_iff.mpr
          ⟨b', hb'D₂, ZFSet.pair_mem_zfInv_iff.mpr ⟨hD₂.1 hb'D₂, hbP₁, hbb'⟩⟩,
          (heIso.2.2 b hbP₁ a ha b' a' hbb' haa').mpr hb'a'⟩⟩
    obtain ⟨s₁, hs₁P, hs₁s₂⟩ := heBij.2.2 s₂ hs₂P
    have hs₁r₁ : ZFSet.pair s₁ r₁ ∈ le₁ :=
      (heIso.2.2 s₁ hs₁P r₁ hr₁P s₂ r₂ hs₁s₂ hr₁r₂).mpr hs₂r₂
    obtain ⟨d₁, hd₁D₁, hd₁X₁, t₁, ht₁P, ht₁s₁, ht₁d₁⟩ := hgenX₁ D₁ hD₁X₁ hD₁Dense s₁ hs₁P hs₁r₁
    obtain ⟨d₂, hd₁d₂, _⟩ := heBij.1.2 d₁ (hD₁sub hd₁D₁)
    obtain ⟨t₂, ht₁t₂, _⟩ := heBij.1.2 t₁ ht₁P
    have hd₂D₂ : d₂ ∈ D₂ := himD₁ ▸ ZFSet.mem_zfImage_iff.mpr ⟨d₁, hd₁D₁, hd₁d₂⟩
    have hd₂X₂ : d₂ ∈ X₂ := hX₂closed d₁ hd₁X₁ (hD₁sub hd₁D₁) d₂ hd₁d₂
    have ht₂P : t₂ ∈ p₂ := (ZFSet.pair_mem_prod.mp (heBij.1.1 ht₁t₂)).2
    exact ⟨d₂, hd₂D₂, hd₂X₂, t₂, ht₂P,
      (heIso.2.2 t₁ ht₁P s₁ hs₁P t₂ s₂ ht₁t₂ hs₁s₂).mp ht₁s₁,
      (heIso.2.2 t₁ ht₁P d₁ (hD₁sub hd₁D₁) t₂ d₂ ht₁t₂ hd₁d₂).mp ht₁d₁⟩

end PosetIso

end ZFClass
